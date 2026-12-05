module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals
of Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_05859.CodimTwoSubalgebra
public import Papers.arxiv_2405_05859.ModelsQProd

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Maximal Abelian Subalgebras of Codimension Two in Finite-Dimensional Poisson Algebras

Classification of finite-dimensional non-unital Poisson algebras over arbitrary fields admitting a
maximal subalgebra that is abelian of codimension two, proved under standard Lean axioms:
- When a codimension-two abelian maximal subalgebra `A` is not a Poisson ideal, `A` is
  self-normalizing, maximal among proper Lie subalgebras, contains the Lie center `lieCenter B`,
  and annihilates `P` associatively (`∀ a ∈ A, ∀ u : P, a * u = 0`), forcing
  `annihilator B = lieCenter B`.
- On the two-dimensional Fitting `1`-component `P₁ = fittingOne B A`, the adjoint action of `A`
  defines a commutative `2 × 2` matrix representation whose kernel maps onto `lieCenter B`; the
  bracket `h = B x y` of a basis `(x, y)` of `P₁` lies in `A \ {0}` whenever
  `beta F B + 3 ≤ Module.finrank F P`, forcing every matrix in the image to have trace `0`.
- Depending on whether `det λ = 0` (`λ = M(h)`) or `det λ ≠ 0` with representation rank `1` or `2`
  (the rank-`2` case occurring only in characteristic `2`), `hB.LieAlg` is either `3`-step
  solvable or isomorphic to `𝔮₃(λ) ⊕ F^(n-3)` (`Q3Prod`) or `𝔮₄(λ, μ) ⊕ F^(n-4)` (`Q4Prod`) with
  irreducible quadratic characteristic polynomial.

## Main declarations

- `PoissonAlgebra.codimTwo_of_isMaximalSubalgebra`
- `PoissonAlgebra.codimTwo_of_isMaximalSubalgebra_sub`

## Source correspondence

- Section 4.2, Theorem `\label{lPACODIM2b}`:
  `PoissonAlgebra.codimTwo_of_isMaximalSubalgebra`,
  `PoissonAlgebra.codimTwo_of_isMaximalSubalgebra_sub`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_05859

namespace PoissonAlgebra

section

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]

/-! ### Self-Normalizing Maximal Codimension-Two Setup and Associative Annihilation -/

private lemma no_lie_ext [IsScalarTower F P P] [FiniteDimensional F P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hmax : IsMaximalSubalgebra B A)
    (hA : IsAbelian B A) (hcodim : Module.finrank F A + 2 = Module.finrank F P)
    {v : P} (hv : v ∉ A) (hBv : ∀ a ∈ A, B a v ∈ A ⊔ Submodule.span F {v}) : False := by
  have hmaxL :=
    ((isMaximalSubalgebra_iff_isMaximalLieSubalgebra_of_codim_two hB hA hcodim).mp hmax).2
  let S : Submodule F P := A ⊔ Submodule.span F {v}
  have hLie : IsLieSubalgebra B S := fun x hx y hy ↦
    bilin_sup_span_mem B
      (fun a₁ ha₁ a₂ ha₂ ↦ (hA.isLieAbelian a₁ ha₁ a₂ ha₂) ▸ S.zero_mem)
      (fun a ha ↦ ⟨hBv a ha, by rw [hB.skew v a]; exact S.neg_mem (hBv a ha)⟩)
      ((hB.apply_self v) ▸ S.zero_mem) hx hy
  have hAS_lt : A < S := lt_of_le_of_ne le_sup_left fun heq ↦
    hv (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
  have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ A.zero_mem)
  have hdisj : Disjoint A (Submodule.span F {v}) := disjoint_span_of_notMem hv
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span F {v})
  rw [show A ⊔ Submodule.span F {v} = S from rfl, hdisj.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton hv_ne, hmaxL S hLie hAS_lt, finrank_top] at hgrass
  omega

private lemma lieCenter_le_of_isMaximalSubalgebra_codim_two [IsScalarTower F P P]
    [FiniteDimensional F P] {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {A : Submodule F P}
    (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P) :
    lieCenter B ≤ A := fun c hc ↦ by
  by_contra hcA
  refine no_lie_ext hB hmax hA hcodim hcA fun a _ ↦ ?_
  rw [hB.skew a c, mem_lieCenter_iff.mp hc a, neg_zero]
  exact Submodule.zero_mem _

private lemma isCompl_and_finrank_fittingOne [IsScalarTower F P P] [FiniteDimensional F P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P) (hnorm : normalizer B A = A) :
    IsCompl A (fittingOne B A) ∧ Module.finrank F (fittingOne B A) = 2 := by
  have hCompl : IsCompl A (fittingOne B A) := by
    have hc := isCompl_fittingZero_fittingOne hB hA
    rwa [fittingZero_eq_of_normalizer_eq_self hB hA hnorm] at hc
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A (fittingOne B A)
  rw [hCompl.sup_eq_top, finrank_top, hCompl.disjoint.eq_bot, finrank_bot, add_zero] at hgrass
  exact ⟨hCompl, by omega⟩

private lemma mul_eq_zero_and_annihilator_eq_lieCenter [IsScalarTower F P P]
    [FiniteDimensional F P] {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {A : Submodule F P}
    (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P) (hnorm : normalizer B A = A) :
    (∀ a ∈ A, ∀ u : P, a * u = 0) ∧ annihilator B = lieCenter B := by
  obtain ⟨hCompl, hdimP₁⟩ := isCompl_and_finrank_fittingOne hB hA hcodim hnorm
  let P₁ := fittingOne B A
  have hdimP₁' : Module.finrank F P₁ = 2 := hdimP₁
  have hAP₁ : ∀ a ∈ A, ∀ z ∈ P₁, a * z = 0 := fun a₀ ha₀ z₀ hz₀ ↦ by
    by_contra hv_ne
    let v := a₀ * z₀
    have hv : v ∈ P₁ := PMap_mem_fittingOne hB hA ha₀ hz₀
    have hv_notA : v ∉ A := fun hvA ↦ hv_ne (hCompl.disjoint.le_bot ⟨hvA, hv⟩)
    let π : Module.End F P₁ := (PMap F a₀).restrict fun _ hz ↦ PMap_mem_fittingOne hB hA ha₀ hz
    have hπ_sq : π ^ 2 = 0 := by
      ext ⟨w, _⟩; change a₀ * (a₀ * w) = 0
      have hsq := LinearMap.congr_fun (PMap_sq_eq_zero_of_isAssocAbelian hA.isAssocAbelian ha₀) w
      simpa only [sq, mul_apply_eq_comp, PMap_apply, LinearMap.zero_apply] using hsq
    have hrange_le_ker : LinearMap.range π ≤ LinearMap.ker π := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← sq, hπ_sq, LinearMap.zero_apply]
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    have hle_ker := Submodule.finrank_mono hrange_le_ker
    let v₁ : P₁ := ⟨v, hv⟩
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hv_ne (congrArg Subtype.val h0)
    have hspan_le : Submodule.span F {v₁} ≤ LinearMap.range π :=
      (Submodule.span_singleton_le_iff_mem v₁ _).mpr ⟨⟨z₀, hz₀⟩, rfl⟩
    have hspan_dim : Module.finrank F (Submodule.span F {v₁}) = 1 := finrank_span_singleton hv₁_ne
    have hspan_eq : Submodule.span F {v₁} = LinearMap.range π :=
      Submodule.eq_of_le_of_finrank_le hspan_le (by omega)
    refine no_lie_ext hB hmax hA hcodim hv_notA fun b hb ↦ ?_
    have hbz₀ : B b z₀ ∈ P₁ := QMap_mem_fittingOne hB hA hb hz₀
    have hπ_mem : π ⟨B b z₀, hbz₀⟩ ∈ Submodule.span F {v₁} :=
      hspan_eq.symm ▸ ⟨⟨B b z₀, hbz₀⟩, rfl⟩
    rcases Submodule.mem_span_singleton.mp hπ_mem with ⟨r, hr⟩
    have hmul_eq : a₀ * B b z₀ = r • v := (congrArg Subtype.val hr).symm
    have hBv : B b v = r • v := by
      change B b (a₀ * z₀) = r • v
      rw [hB.leibniz_right b a₀ z₀, hA.isLieAbelian b hb a₀ ha₀, zero_mul, zero_add, hmul_eq]
    rw [hBv]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
  have hA_mul : ∀ a ∈ A, ∀ u : P, a * u = 0 := fun a ha u ↦ by
    rcases Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top : u ∈ A ⊔ P₁) with
      ⟨a', ha', z, hz, rfl⟩
    rw [mul_add, hA.isAssocAbelian a ha a' ha', hAP₁ a ha z hz, add_zero]
  refine ⟨hA_mul, le_antisymm (annihilator_le_lieCenter B) fun c hc ↦ ?_⟩
  have hcA : c ∈ A := lieCenter_le_of_isMaximalSubalgebra_codim_two hB hmax hA hcodim hc
  exact mem_annihilator_iff.mpr fun y ↦ ⟨hA_mul c hcA y, mem_lieCenter_iff.mp hc y⟩

/-! ### Two-Dimensional Fitting-One Representation and Trace-Zero Reduction -/

private noncomputable def fittingOneRep [IsScalarTower F P P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsAbelian B A)
    (b₁ : Module.Basis (Fin 2) F (fittingOne B A)) :
    A →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun a := Matrix.of fun i j ↦
    b₁.equivFun ⟨B a.1 (b₁ i : P), QMap_mem_fittingOne hB hA a.2 (b₁ i).2⟩ j
  map_add' a₁ a₂ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Submodule.coe_add, map_add, LinearMap.add_apply]
    rw [show (⟨B a₁.1 (b₁ i : P) + B a₂.1 (b₁ i : P), _⟩ : fittingOne B A) =
        ⟨B a₁.1 (b₁ i : P), QMap_mem_fittingOne hB hA a₁.2 (b₁ i).2⟩ +
        ⟨B a₂.1 (b₁ i : P), QMap_mem_fittingOne hB hA a₂.2 (b₁ i).2⟩ from rfl,
      map_add, Pi.add_apply]
  map_smul' r a := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, SetLike.val_smul, map_smul,
      LinearMap.smul_apply]
    rw [show (⟨r • B a.1 (b₁ i : P), _⟩ : fittingOne B A) =
        r • ⟨B a.1 (b₁ i : P), QMap_mem_fittingOne hB hA a.2 (b₁ i).2⟩ from rfl,
      map_smul, Pi.smul_apply]

private lemma fittingOne_eq_linComb [IsScalarTower F P P] {B : P →ₗ[F] P →ₗ[F] P}
    {A : Submodule F P} (b₁ : Module.Basis (Fin 2) F (fittingOne B A)) {z : P}
    (hz : z ∈ fittingOne B A) :
    z = b₁.equivFun ⟨z, hz⟩ 0 • (b₁ 0 : P) + b₁.equivFun ⟨z, hz⟩ 1 • (b₁ 1 : P) := by
  have h := congrArg Subtype.val (b₁.sum_equivFun ⟨z, hz⟩).symm
  rwa [Submodule.coe_sum, Fin.sum_univ_two, SetLike.val_smul, SetLike.val_smul] at h

private lemma fittingOne_coord_eq [IsScalarTower F P P] {B : P →ₗ[F] P →ₗ[F] P}
    {A : Submodule F P} (b₁ : Module.Basis (Fin 2) F (fittingOne B A)) {c₀ c₁ d₀ d₁ : F}
    (heq : c₀ • (b₁ 0 : P) + c₁ • (b₁ 1 : P) = d₀ • (b₁ 0 : P) + d₁ • (b₁ 1 : P)) :
    c₀ = d₀ ∧ c₁ = d₁ := by
  have hfun : b₁.equivFun.symm ![c₀, c₁] = b₁.equivFun.symm ![d₀, d₁] := by
    simp only [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact Subtype.ext heq
  have hv := b₁.equivFun.symm.injective hfun
  exact ⟨congrFun hv 0, congrFun hv 1⟩

private lemma fittingOne_coord_eq_zero [IsScalarTower F P P] {B : P →ₗ[F] P →ₗ[F] P}
    {A : Submodule F P} (b₁ : Module.Basis (Fin 2) F (fittingOne B A)) {c₀ c₁ : F}
    (h0 : c₀ • (b₁ 0 : P) + c₁ • (b₁ 1 : P) = 0) : c₀ = 0 ∧ c₁ = 0 :=
  fittingOne_coord_eq b₁ (by rw [h0, zero_smul, zero_smul, add_zero])

private lemma fittingOneRep_bracket_basis [IsScalarTower F P P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsAbelian B A)
    (b₁ : Module.Basis (Fin 2) F (fittingOne B A)) (a : A) (i : Fin 2) :
    B a.1 (b₁ i : P) =
      fittingOneRep hB hA b₁ a i 0 • (b₁ 0 : P) + fittingOneRep hB hA b₁ a i 1 • (b₁ 1 : P) :=
  fittingOne_eq_linComb b₁ (QMap_mem_fittingOne hB hA a.2 (b₁ i).2)

private lemma fittingOneRep_bracket_linComb [IsScalarTower F P P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsAbelian B A)
    (b₁ : Module.Basis (Fin 2) F (fittingOne B A)) (a : A) (v : Fin 2 → F) :
    B a.1 (v 0 • (b₁ 0 : P) + v 1 • (b₁ 1 : P)) =
      ((fittingOneRep hB hA b₁ a).transpose.mulVec v 0) • (b₁ 0 : P) +
        ((fittingOneRep hB hA b₁ a).transpose.mulVec v 1) • (b₁ 1 : P) := by
  rw [map_add, map_smul, map_smul, fittingOneRep_bracket_basis hB hA b₁ a 0,
    fittingOneRep_bracket_basis hB hA b₁ a 1]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, smul_add,
    smul_smul]
  module

private lemma fittingOneRep_commute [IsScalarTower F P P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsAbelian B A)
    (b₁ : Module.Basis (Fin 2) F (fittingOne B A)) (a₁ a₂ : A) :
    fittingOneRep hB hA b₁ a₁ * fittingOneRep hB hA b₁ a₂ =
      fittingOneRep hB hA b₁ a₂ * fittingOneRep hB hA b₁ a₁ := by
  let M := fittingOneRep hB hA b₁
  have hrow : ∀ i : Fin 2,
      (M a₂ i 0 * M a₁ 0 0 + M a₂ i 1 * M a₁ 1 0) =
        (M a₁ i 0 * M a₂ 0 0 + M a₁ i 1 * M a₂ 1 0) ∧
      (M a₂ i 0 * M a₁ 0 1 + M a₂ i 1 * M a₁ 1 1) =
        (M a₁ i 0 * M a₂ 0 1 + M a₁ i 1 * M a₂ 1 1) := fun i ↦ by
    have hcomm : B a₁.1 (B a₂.1 (b₁ i : P)) = B a₂.1 (B a₁.1 (b₁ i : P)) := by
      rw [hB.leibniz_bracket a₁.1 a₂.1 (b₁ i : P), hA.isLieAbelian a₁.1 a₁.2 a₂.1 a₂.2,
        map_zero, LinearMap.zero_apply, zero_add]
    have hexp : ∀ c d : A,
        B c.1 (B d.1 (b₁ i : P)) =
          (M d i 0 * M c 0 0 + M d i 1 * M c 1 0) • (b₁ 0 : P) +
            (M d i 0 * M c 0 1 + M d i 1 * M c 1 1) • (b₁ 1 : P) := fun c d ↦ by
      rw [fittingOneRep_bracket_basis hB hA b₁ d i, map_add, map_smul, map_smul,
        fittingOneRep_bracket_basis hB hA b₁ c 0, fittingOneRep_bracket_basis hB hA b₁ c 1]
      module
    rw [hexp a₁ a₂, hexp a₂ a₁] at hcomm
    exact fittingOne_coord_eq b₁ hcomm
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply,
    Fin.sum_univ_two]
  · exact (hrow 0).1.symm
  · exact (hrow 0).2.symm
  · exact (hrow 1).1.symm
  · exact (hrow 1).2.symm

private lemma fittingOneRep_mem_ker_iff [IsScalarTower F P P] {B : P →ₗ[F] P →ₗ[F] P}
    {A : Submodule F P} (hA : IsAbelian B A) (hCompl : IsCompl A (fittingOne B A))
    (hB : IsPoissonBracket B) (b₁ : Module.Basis (Fin 2) F (fittingOne B A)) (a : A) :
    a ∈ LinearMap.ker (fittingOneRep hB hA b₁) ↔ a.1 ∈ lieCenter B := by
  rw [LinearMap.mem_ker, mem_lieCenter_iff]
  constructor
  · intro hM0 w
    have hb0 : B a.1 (b₁ 0 : P) = 0 := by
      rw [fittingOneRep_bracket_basis hB hA b₁ a 0, hM0]
      simp only [Matrix.zero_apply, zero_smul, add_zero]
    have hb1 : B a.1 (b₁ 1 : P) = 0 := by
      rw [fittingOneRep_bracket_basis hB hA b₁ a 1, hM0]
      simp only [Matrix.zero_apply, zero_smul, add_zero]
    rcases Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top :
      w ∈ A ⊔ fittingOne B A) with ⟨a', ha', z, hz, rfl⟩
    rw [map_add, hA.isLieAbelian a.1 a.2 a' ha', zero_add, fittingOne_eq_linComb b₁ hz, map_add,
      map_smul, map_smul, hb0, hb1, smul_zero, smul_zero, add_zero]
  · intro hc
    ext i j
    change b₁.equivFun ⟨B a.1 (b₁ i : P), QMap_mem_fittingOne hB hA a.2 (b₁ i).2⟩ j = 0
    have h0 : (⟨B a.1 (b₁ i : P), QMap_mem_fittingOne hB hA a.2 (b₁ i).2⟩ : fittingOne B A) = 0 :=
      Subtype.ext (hc _)
    rw [h0, map_zero]
    rfl

private lemma finrank_range_fittingOneRep_add_finrank_lieCenter [IsScalarTower F P P]
    [FiniteDimensional F P] {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {A : Submodule F P}
    (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P)
    (hCompl : IsCompl A (fittingOne B A)) (b₁ : Module.Basis (Fin 2) F (fittingOne B A)) :
    Module.finrank F (LinearMap.range (fittingOneRep hB hA b₁)) +
      Module.finrank F (lieCenter B) = Module.finrank F A := by
  set M := fittingOneRep hB hA b₁
  have hmap_ker : (LinearMap.ker M).map A.subtype = lieCenter B := by
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩; exact (fittingOneRep_mem_ker_iff hA hCompl hB b₁ a).mp ha
    · intro c hc
      have hcA : c ∈ A := lieCenter_le_of_isMaximalSubalgebra_codim_two hB hmax hA hcodim hc
      exact ⟨⟨c, hcA⟩, (fittingOneRep_mem_ker_iff hA hCompl hB b₁ ⟨c, hcA⟩).mpr hc, rfl⟩
  have hker_dim : Module.finrank F (LinearMap.ker M) = Module.finrank F (lieCenter B) := by
    rw [← hmap_ker]
    exact (Submodule.equivMapOfInjective A.subtype A.injective_subtype
      (LinearMap.ker M)).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker M
  omega

private lemma bracket_fittingOne_basis_pair [IsScalarTower F P P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsAbelian B A)
    (b₁ : Module.Basis (Fin 2) F (fittingOne B A)) (a : A) :
    B a.1 (B (b₁ 0 : P) (b₁ 1 : P)) =
      Matrix.trace (fittingOneRep hB hA b₁ a) • B (b₁ 0 : P) (b₁ 1 : P) := by
  rw [hB.leibniz_bracket a.1 (b₁ 0 : P) (b₁ 1 : P),
    fittingOneRep_bracket_basis hB hA b₁ a 0, fittingOneRep_bracket_basis hB hA b₁ a 1]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hB.apply_self (b₁ 0 : P), hB.apply_self (b₁ 1 : P), smul_zero, add_zero, zero_add]
  rw [← add_smul, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]

private lemma bracket_fittingOne_mem_and_ne_zero [IsScalarTower F P P] [FiniteDimensional F P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {A : Submodule F P}
    (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P) (hnorm : normalizer B A = A)
    (hβ3 : beta F B + 3 ≤ Module.finrank F P) (b₁ : Module.Basis (Fin 2) F (fittingOne B A)) :
    B (b₁ 0 : P) (b₁ 1 : P) ∈ A ∧ B (b₁ 0 : P) (b₁ 1 : P) ≠ 0 := by
  obtain ⟨hCompl, hdimP₁⟩ := isCompl_and_finrank_fittingOne hB hA hcodim hnorm
  obtain ⟨hA_mul, hann_eq⟩ := mul_eq_zero_and_annihilator_eq_lieCenter hB hmax hA hcodim hnorm
  let P₁ := fittingOne B A
  have hhA : B (b₁ 0 : P) (b₁ 1 : P) ∈ A := by
    by_contra hh_notA
    refine no_lie_ext hB hmax hA hcodim hh_notA fun a ha ↦ ?_
    rw [bracket_fittingOne_basis_pair hB hA b₁ ⟨a, ha⟩]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
  refine ⟨hhA, fun hxy0 ↦ ?_⟩
  have hBaw_mul : ∀ a ∈ A, ∀ w ∈ P₁, ∀ u ∈ P₁, B a w * u = 0 := fun a ha w _ u _ ↦ by
    have hleib := hB.leibniz_right w a u
    rw [hA_mul a ha u, map_zero, hA_mul a ha (B w u), add_zero, hB.skew w a, neg_mul,
       zero_eq_neg] at hleib
    exact hleib
  let W₁ : Submodule F P := Submodule.span F {z : P | ∃ a ∈ A, ∃ w ∈ P₁, z = B a w}
  have hW₁_le : W₁ ≤ P₁ := Submodule.span_le.mpr <| by
    rintro _ ⟨a, ha, w, hw, rfl⟩; exact QMap_mem_fittingOne hB hA ha hw
  have hW₁_eq : W₁ = P₁ := by
    have hle_dim : Module.finrank F W₁ ≤ 2 := hdimP₁ ▸ Submodule.finrank_mono hW₁_le
    rcases (show Module.finrank F W₁ = 0 ∨ Module.finrank F W₁ = 1 ∨ Module.finrank F W₁ = 2 by
      omega) with hd0 | hd1 | hd2
    · exfalso
      have hW₁_bot : W₁ = ⊥ := Submodule.finrank_eq_zero.mp hd0
      have hA_le_cent : A ≤ lieCenter B := fun a ha ↦ mem_lieCenter_iff.mpr fun u ↦ by
        rcases Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top : u ∈ A ⊔ P₁) with
          ⟨a', ha', z, hz, rfl⟩
        have hBz : B a z = 0 :=
          (Submodule.mem_bot F).mp (hW₁_bot ▸ Submodule.subset_span ⟨a, ha, z, hz, rfl⟩)
        rw [map_add, hA.isLieAbelian a ha a' ha', hBz, add_zero]
      have hA_eq_ann : A = annihilator B :=
        le_antisymm (hann_eq ▸ hA_le_cent) ((annihilator_le_lieCenter B).trans
          (lieCenter_le_of_isMaximalSubalgebra_codim_two hB hmax hA hcodim))
      have hle_β := finrank_le_beta F (hA_eq_ann ▸ isIdeal_annihilator hB) hA
      omega
    · exfalso
      have hW₁_ne_bot : W₁ ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hd1; omega
      obtain ⟨v, hvW₁, hv_ne⟩ := (Submodule.ne_bot_iff W₁).mp hW₁_ne_bot
      have hvP₁ : v ∈ P₁ := hW₁_le hvW₁
      have hv_notA : v ∉ A := fun hvA ↦ hv_ne (hCompl.disjoint.le_bot ⟨hvA, hvP₁⟩)
      have hspan_v : Submodule.span F {v} = W₁ :=
        Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v W₁).mpr hvW₁)
          (by rw [finrank_span_singleton hv_ne, hd1])
      refine no_lie_ext hB hmax hA hcodim hv_notA fun a ha ↦ ?_
      have hmem : B a v ∈ W₁ := Submodule.subset_span ⟨a, ha, v, hvP₁, rfl⟩
      rw [← hspan_v] at hmem
      exact Submodule.mem_sup_right hmem
    · exact Submodule.eq_of_le_of_finrank_eq hW₁_le (hd2.trans hdimP₁.symm)
  have hP₁_mul : ∀ z₁ ∈ P₁, ∀ z₂ ∈ P₁, z₁ * z₂ = 0 := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hz₁' : z₁ ∈ W₁ := hW₁_eq.symm ▸ hz₁
    exact Submodule.span_induction
      (fun _ hz ↦ by rcases hz with ⟨a, ha, w, hw, rfl⟩; exact hBaw_mul a ha w hw z₂ hz₂)
      (zero_mul z₂) (fun _ _ _ _ hu₁ hu₂ ↦ by rw [add_mul, hu₁, hu₂, add_zero])
      (fun _ _ _ hu₁ ↦ by rw [smul_mul_assoc, hu₁, smul_zero]) hz₁'
  have hP₁_lieAb : IsLieAbelian B P₁ := fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [fittingOne_eq_linComb b₁ hz₁, fittingOne_eq_linComb b₁ hz₂]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hB.apply_self (b₁ 0 : P), hB.apply_self (b₁ 1 : P), hxy0,
      hB.skew (b₁ 1 : P) (b₁ 0 : P), neg_zero, smul_zero, add_zero]
  let I : Submodule F P := annihilator B ⊔ P₁
  have hI_ab : IsAbelian B I := isAbelian_iff.mpr fun u₁ hu₁ u₂ hu₂ ↦ by
    rcases Submodule.mem_sup.mp hu₁ with ⟨c₁, hc₁, p₁, hp₁, rfl⟩
    rcases Submodule.mem_sup.mp hu₂ with ⟨c₂, hc₂, p₂, hp₂, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [add_mul, (mem_annihilator_iff.mp hc₁ _).1, zero_add, mul_add, mul_comm p₁ c₂,
        (mem_annihilator_iff.mp hc₂ p₁).1, zero_add, hP₁_mul p₁ hp₁ p₂ hp₂]
    · simp only [map_add, LinearMap.add_apply, (mem_annihilator_iff.mp hc₁ _).2,
        hB.skew p₁ c₂, (mem_annihilator_iff.mp hc₂ p₁).2, neg_zero,
        hP₁_lieAb p₁ hp₁ p₂ hp₂, add_zero]
  have hI_ideal : IsIdeal B I := (isIdeal_iff_of_isPoissonBracket hB).mpr fun u hu w ↦ by
    rcases Submodule.mem_sup.mp hu with ⟨c, hc, p, hp, rfl⟩
    rcases Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top : w ∈ A ⊔ P₁) with
      ⟨a, ha, q, hq, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [add_mul, (mem_annihilator_iff.mp hc _).1, zero_add, mul_add, mul_comm p a,
        hA_mul a ha p, zero_add, hP₁_mul p hp q hq]
      exact I.zero_mem
    · simp only [map_add, LinearMap.add_apply, (mem_annihilator_iff.mp hc _).2,
        hB.skew p a, hP₁_lieAb p hp q hq, zero_add, add_zero]
      exact I.neg_mem (Submodule.mem_sup_right (QMap_mem_fittingOne hB hA ha hp))
  have hdisj_I : Disjoint (annihilator B) P₁ :=
    hCompl.disjoint.mono_left
      (hann_eq ▸ lieCenter_le_of_isMaximalSubalgebra_codim_two hB hmax hA hcodim)
  have hgrass_I := Submodule.finrank_sup_add_finrank_inf_eq (annihilator B) P₁
  rw [show annihilator B ⊔ P₁ = I from rfl, hdisj_I.eq_bot, finrank_bot, add_zero, hdimP₁,
    hann_eq] at hgrass_I
  have hrk_le : Module.finrank F (LinearMap.range (fittingOneRep hB hA b₁)) ≤ 2 :=
    LieAlgebra.finrank_le_two_of_commute_matrix_two _
      (by rintro _ ⟨a₁, rfl⟩ _ ⟨a₂, rfl⟩; exact fittingOneRep_commute hB hA b₁ a₁ a₂)
  have hrn_M := finrank_range_fittingOneRep_add_finrank_lieCenter hB hmax hA hcodim hCompl b₁
  have hle_β := finrank_le_beta F hI_ideal hI_ab
  omega

/-! ### `Q3Lie`, `Q3Prod`, and `Q4Prod` Embeddings and Classification Branches -/

private def q3LieHom {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {h x y : P}
    {lam : Matrix (Fin 2) (Fin 2) F} (htr : Matrix.trace lam = 0)
    (hhx : B h x = lam 0 0 • x + lam 0 1 • y) (hhy : B h y = lam 1 0 • x + lam 1 1 • y)
    (hxy : B x y = h) :
    let _ := LieAlgebra.Q3Lie.instLieRing htr
    let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
    LieAlgebra.Q3Lie F lam →ₗ⁅F⁆ hB.LieAlg :=
  let _ := LieAlgebra.Q3Lie.instLieRing htr
  let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
  { toFun := fun u ↦ ⟨u.toQ3.coords 0 • h + u.toQ3.coords 1 • x + u.toQ3.coords 2 • y⟩
    map_add' := fun u v ↦ LiePart.ext <| by
      simp only [LieAlgebra.Q3Lie.add_toQ3, LieAlgebra.Q3.add_coords, Pi.add_apply,
        LiePart.add_val, add_smul]
      abel
    map_smul' := fun r u ↦ LiePart.ext <| by
      simp only [LieAlgebra.Q3Lie.smul_toQ3, LieAlgebra.Q3.smul_coords, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, LiePart.smul_val, mul_smul, smul_add]
    map_lie' := fun {u v} ↦ LiePart.ext <| by
      have hxh : B x h = -(lam 0 0 • x + lam 0 1 • y) := by rw [hB.skew x h, hhx]
      have hyh : B y h = -(lam 1 0 • x + lam 1 1 • y) := by rw [hB.skew y h, hhy]
      have hyx : B y x = -h := by rw [hB.skew y x, hxy]
      simp only [LieAlgebra.Q3Lie.bracket_toQ3, LieAlgebra.Q3Bracket_coords,
        LieAlgebra.Q3.bracketCoords_zero, LieAlgebra.Q3.bracketCoords_one,
        LieAlgebra.Q3.bracketCoords_two, LiePart.bracket_val, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, hB.apply_self h, hB.apply_self x,
        hB.apply_self y, hhx, hhy, hxy, hxh, hyh, hyx]
      module }

private lemma derivedSeries_three_eq_bot_of_det_eq_zero [IsScalarTower F P P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsAbelian B A)
    (hCompl : IsCompl A (fittingOne B A)) (b₁ : Module.Basis (Fin 2) F (fittingOne B A))
    (hhA : B (b₁ 0 : P) (b₁ 1 : P) ∈ A)
    (htr : Matrix.trace (fittingOneRep hB hA b₁ ⟨B (b₁ 0 : P) (b₁ 1 : P), hhA⟩) = 0)
    (hdet0 : Matrix.det (fittingOneRep hB hA b₁ ⟨B (b₁ 0 : P) (b₁ 1 : P), hhA⟩) = 0) :
    LieAlgebra.derivedSeries F hB.LieAlg 3 = ⊥ := by
  let x : P := (b₁ 0 : P)
  let y : P := (b₁ 1 : P)
  let h : P := B x y
  let lam := fittingOneRep hB hA b₁ ⟨h, hhA⟩
  let _ := LieAlgebra.Q3Lie.instLieRing htr
  let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
  let φ := q3LieHom hB htr (fittingOneRep_bracket_basis hB hA b₁ ⟨h, hhA⟩ 0)
    (fittingOneRep_bracket_basis hB hA b₁ ⟨h, hhA⟩ 1) rfl
  have hD1_le : (LieAlgebra.derivedSeries F hB.LieAlg 1).toSubmodule ≤
      (⊤ : Submodule F (LieAlgebra.Q3Lie F lam)).map φ.toLinearMap := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨w₁, _, w₂, _, rfl⟩
    rcases Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top :
      w₁.val ∈ A ⊔ fittingOne B A) with ⟨a₁, ha₁, z₁, hz₁, hw₁⟩
    rcases Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top :
      w₂.val ∈ A ⊔ fittingOne B A) with ⟨a₂, ha₂, z₂, hz₂, hw₂⟩
    let p_part : fittingOne B A :=
      ⟨B a₁ z₂, QMap_mem_fittingOne hB hA ha₁ hz₂⟩ - ⟨B a₂ z₁, QMap_mem_fittingOne hB hA ha₂ hz₁⟩
    let c₀ : F := b₁.equivFun ⟨z₁, hz₁⟩ 0 * b₁.equivFun ⟨z₂, hz₂⟩ 1 -
      b₁.equivFun ⟨z₁, hz₁⟩ 1 * b₁.equivFun ⟨z₂, hz₂⟩ 0
    let c₁ : F := b₁.equivFun p_part 0
    let c₂ : F := b₁.equivFun p_part 1
    refine ⟨⟨⟨![c₀, c₁, c₂]⟩⟩, Submodule.mem_top, LiePart.ext ?_⟩
    change c₀ • h + c₁ • x + c₂ • y = B w₁.val w₂.val
    have hp_eq : B a₁ z₂ - B a₂ z₁ = c₁ • x + c₂ • y := fittingOne_eq_linComb b₁ p_part.2
    have hzz_eq : B z₁ z₂ = c₀ • h := by
      rw [fittingOne_eq_linComb b₁ hz₁, fittingOne_eq_linComb b₁ hz₂]
      have hyx : B y x = -h := by rw [hB.skew y x]
      simp only [x, y, h, c₀, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hB.apply_self, hyx, smul_zero, add_zero, zero_add, smul_neg]
      module
    rw [← hw₁, ← hw₂]
    simp only [map_add, LinearMap.add_apply, hA.isLieAbelian a₁ ha₁ a₂ ha₂, zero_add,
      hB.skew z₁ a₂]
    rw [add_assoc, ← hp_eq, hzz_eq]
    abel
  let D₁Q := LieAlgebra.derivedSeries F (LieAlgebra.Q3Lie F lam) 1
  have hD2_le : (LieAlgebra.derivedSeries F hB.LieAlg 2).toSubmodule ≤
      D₁Q.toSubmodule.map φ.toLinearMap := by
    change (⁅LieAlgebra.derivedSeries F hB.LieAlg 1,
      LieAlgebra.derivedSeries F hB.LieAlg 1⁆ : LieIdeal F hB.LieAlg).toSubmodule ≤ _
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rcases Submodule.mem_map.mp (hD1_le hw₁) with ⟨u₁, _, rfl⟩
    rcases Submodule.mem_map.mp (hD1_le hw₂) with ⟨u₂, _, rfl⟩
    refine ⟨⁅u₁, u₂⁆, ?_, φ.map_lie u₁ u₂⟩
    change ⁅u₁, u₂⁆ ∈ ⁅(⊤ : LieIdeal F _), (⊤ : LieIdeal F _)⁆
    exact LieSubmodule.lie_mem_lie (hx := (trivial : u₁ ∈ (⊤ : LieIdeal F _)))
      (hm := (trivial : u₂ ∈ (⊤ : LieIdeal F _)))
  have hQ2_bot := LieAlgebra.Q3Lie.derivedSeries_two_eq_bot_of_det_eq_zero htr hdet0
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule, eq_bot_iff]
  change (⁅LieAlgebra.derivedSeries F hB.LieAlg 2,
    LieAlgebra.derivedSeries F hB.LieAlg 2⁆ : LieIdeal F hB.LieAlg).toSubmodule ≤ ⊥
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rcases Submodule.mem_map.mp (hD2_le hw₁) with ⟨u₁, hu₁, rfl⟩
  rcases Submodule.mem_map.mp (hD2_le hw₂) with ⟨u₂, hu₂, rfl⟩
  have hu12_bot : ⁅u₁, u₂⁆ ∈ LieAlgebra.derivedSeries F (LieAlgebra.Q3Lie F lam) 2 :=
    LieSubmodule.lie_mem_lie (hx := hu₁) (hm := hu₂)
  rw [hQ2_bot, LieSubmodule.mem_bot] at hu12_bot
  rw [SetLike.mem_coe, Submodule.mem_bot]
  change ⁅φ u₁, φ u₂⁆ = 0
  rw [← φ.map_lie, hu12_bot, map_zero]

private lemma not_exists_common_transpose_eigenvector [IsScalarTower F P P]
    [FiniteDimensional F P] {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {A : Submodule F P}
    (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P)
    (hCompl : IsCompl A (fittingOne B A)) (b₁ : Module.Basis (Fin 2) F (fittingOne B A))
    {v : Fin 2 → F} (hv_ne : v ≠ 0)
    (heig : ∀ a : A, ∃ r : F, (fittingOneRep hB hA b₁ a).transpose.mulVec v = r • v) :
    False := by
  let u : P := v 0 • (b₁ 0 : P) + v 1 • (b₁ 1 : P)
  have hu_P₁ : u ∈ fittingOne B A := (fittingOne B A).add_mem
    ((fittingOne B A).smul_mem _ (b₁ 0).2) ((fittingOne B A).smul_mem _ (b₁ 1).2)
  have hu_ne : u ≠ 0 := fun hu0 ↦ hv_ne <| by
    have h01 := fittingOne_coord_eq_zero b₁ hu0
    ext i; fin_cases i <;> [exact h01.1; exact h01.2]
  have hu_notA : u ∉ A := fun huA ↦ hu_ne (hCompl.disjoint.le_bot ⟨huA, hu_P₁⟩)
  refine no_lie_ext hB hmax hA hcodim hu_notA fun a ha ↦ ?_
  obtain ⟨r, hr⟩ := heig ⟨a, ha⟩
  rw [fittingOneRep_bracket_linComb hB hA b₁ ⟨a, ha⟩ v, hr, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ← smul_smul, ← smul_smul, ← smul_add]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)

private def prodAbelianLieHom {L : Type*} {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    [LieRing L] [LieAlgebra F L] {k : ℕ} (φ : L →ₗ⁅F⁆ hB.LieAlg)
    (ζ : LieAlgebra.AbelianLie F k →ₗ[F] P) (hζ : ∀ q, ζ q ∈ lieCenter B) :
    (L × LieAlgebra.AbelianLie F k) →ₗ⁅F⁆ hB.LieAlg where
  toFun p := φ p.1 + ⟨ζ p.2⟩
  map_add' p q := LiePart.ext <| by
    change (φ (p.1 + q.1)).val + ζ (p.2 + q.2) = ((φ p.1).val + ζ p.2) + ((φ q.1).val + ζ q.2)
    rw [map_add, map_add, LiePart.add_val]; abel
  map_smul' r p := LiePart.ext <| by
    change (φ (r • p.1)).val + ζ (r • p.2) = r • ((φ p.1).val + ζ p.2)
    rw [map_smul, map_smul, LiePart.smul_val, smul_add]
  map_lie' {p q} := LiePart.ext <| by
    have hp_c : ∀ w : P, B (ζ p.2) w = 0 := mem_lieCenter_iff.mp (hζ p.2)
    have hq_c : ∀ w : P, B w (ζ q.2) = 0 := fun w ↦ by
      rw [hB.skew w (ζ q.2), mem_lieCenter_iff.mp (hζ q.2) w, neg_zero]
    change (φ ⁅p.1, q.1⁆).val + ζ ⁅p.2, q.2⁆ = B ((φ p.1).val + ζ p.2) ((φ q.1).val + ζ q.2)
    rw [LieAlgebra.AbelianLie.bracket_eq_zero, ζ.map_zero, add_zero,
      congrArg LiePart.val (φ.map_lie p.1 q.1), LiePart.bracket_val]
    simp only [map_add, LinearMap.add_apply, hp_c, hq_c, add_zero]

private noncomputable def prodAbelianLieEquiv {L : Type*} [FiniteDimensional F P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] {k : ℕ} (hk : Module.finrank F (lieCenter B) = k)
    (hdim : Module.finrank F L + k = Module.finrank F P) (φ : L →ₗ⁅F⁆ hB.LieAlg)
    (hdisj : ∀ (u : L) (c : P), c ∈ lieCenter B → (φ u).val + c = 0 → u = 0 ∧ c = 0) :
    hB.LieAlg ≃ₗ⁅F⁆ L × LieAlgebra.AbelianLie F k := by
  let bc : Module.Basis (Fin k) F (lieCenter B) := Module.finBasisOfFinrankEq F (lieCenter B) hk
  let ζ : LieAlgebra.AbelianLie F k →ₗ[F] P := (lieCenter B).subtype.comp
    (bc.equivFun.symm.toLinearMap.comp (LieAlgebra.AbelianLie.toLinearEquiv F k).toLinearMap)
  have hζ_cent : ∀ q, ζ q ∈ lieCenter B := fun q ↦
    (bc.equivFun.symm (LieAlgebra.AbelianLie.toLinearEquiv F k q)).2
  have hζ_inj : Function.Injective ζ := (lieCenter B).injective_subtype.comp
    (bc.equivFun.symm.injective.comp (LieAlgebra.AbelianLie.toLinearEquiv F k).injective)
  let ψ := prodAbelianLieHom hB φ ζ hζ_cent
  have hψ_inj : Function.Injective ψ.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro p hp
    obtain ⟨hu0, hc0⟩ := hdisj p.1 (ζ p.2) (hζ_cent p.2)
      (congrArg LiePart.val (LinearMap.mem_ker.mp hp))
    exact Prod.ext hu0 (hζ_inj (hc0.trans ζ.map_zero.symm))
  have hdim_eq :
      Module.finrank F (L × LieAlgebra.AbelianLie F k) = Module.finrank F hB.LieAlg := by
    rw [Module.finrank_prod, LieAlgebra.finrank_abelianLie, LiePart.finrank_liePart, hdim]
  exact (LieEquiv.ofBijective ψ
    ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hψ_inj⟩).symm

private def q4LieHom {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {h a₀ x y : P}
    {lam mu : Matrix (Fin 2) (Fin 2) F} (htr₁ : Matrix.trace lam = 0)
    (htr₂ : Matrix.trace mu = 0) (hcomm : lam * mu = mu * lam) (hha : B h a₀ = 0)
    (hhx : B h x = lam 0 0 • x + lam 0 1 • y) (hhy : B h y = lam 1 0 • x + lam 1 1 • y)
    (hax : B a₀ x = mu 0 0 • x + mu 0 1 • y) (hay : B a₀ y = mu 1 0 • x + mu 1 1 • y)
    (hxy : B x y = h) :
    let _ := LieAlgebra.Q4Lie.instLieRing htr₁ htr₂ hcomm
    let _ := LieAlgebra.Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
    LieAlgebra.Q4Lie F lam mu →ₗ⁅F⁆ hB.LieAlg :=
  let _ := LieAlgebra.Q4Lie.instLieRing htr₁ htr₂ hcomm
  let _ := LieAlgebra.Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
  { toFun := fun u ↦
      ⟨u.toQ4.coords 0 • h + u.toQ4.coords 1 • a₀ + u.toQ4.coords 2 • x + u.toQ4.coords 3 • y⟩
    map_add' := fun u v ↦ LiePart.ext <| by
      simp only [LieAlgebra.Q4Lie.add_toQ4, LieAlgebra.Q4.add_coords, Pi.add_apply,
        LiePart.add_val, add_smul]
      abel
    map_smul' := fun r u ↦ LiePart.ext <| by
      simp only [LieAlgebra.Q4Lie.smul_toQ4, LieAlgebra.Q4.smul_coords, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, LiePart.smul_val, mul_smul, smul_add]
    map_lie' := fun {u v} ↦ LiePart.ext <| by
      have hah : B a₀ h = 0 := by rw [hB.skew a₀ h, hha, neg_zero]
      have hxh : B x h = -(lam 0 0 • x + lam 0 1 • y) := by rw [hB.skew x h, hhx]
      have hyh : B y h = -(lam 1 0 • x + lam 1 1 • y) := by rw [hB.skew y h, hhy]
      have hxa : B x a₀ = -(mu 0 0 • x + mu 0 1 • y) := by rw [hB.skew x a₀, hax]
      have hya : B y a₀ = -(mu 1 0 • x + mu 1 1 • y) := by rw [hB.skew y a₀, hay]
      have hyx : B y x = -h := by rw [hB.skew y x, hxy]
      simp only [LieAlgebra.Q4Lie.bracket_toQ4, LieAlgebra.Q4Bracket_coords,
        LieAlgebra.Q4.bracketCoords_zero, LieAlgebra.Q4.bracketCoords_one,
        LieAlgebra.Q4.bracketCoords_two, LieAlgebra.Q4.bracketCoords_three,
        LiePart.bracket_val, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hB.apply_self h, hB.apply_self a₀, hB.apply_self x, hB.apply_self y,
        hha, hah, hhx, hhy, hax, hay, hxy, hxh, hyh, hxa, hya, hyx]
      module }

end

/-! ### Main Classification for Maximal Codimension-Two Abelian Subalgebras -/

/-- Over an arbitrary field `F`, if a finite-dimensional Poisson algebra `P` with
`alpha F B + 2 = Module.finrank F P` admits a codimension-two abelian subalgebra `A` that is a
maximal Poisson subalgebra, then either `beta F B + 2 = Module.finrank F P`, or `hB.LieAlg` is
`3`-step solvable with `beta F B + 3 ≤ Module.finrank F P`, or `annihilator B = lieCenter B` has
codimension `3` with `hB.LieAlg ≃ₗ⁅F⁆ 𝔮₃(λ) ⊕ F^(n-3)` (`Irreducible λ.charpoly`), or
`(2 : F) = 0` and `annihilator B = lieCenter B` has codimension `4` with
`hB.LieAlg ≃ₗ⁅F⁆ 𝔮₄(λ, μ) ⊕ F^(n-4)` (`λ, μ ∈ span {1, m}`, `Irreducible m.charpoly`). -/
theorem codimTwo_of_isMaximalSubalgebra {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [FiniteDimensional F P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B + 2 = Module.finrank F P)
    {A : Submodule F P} (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P) :
    beta F B + 2 = Module.finrank F P ∨
      (LieAlgebra.derivedSeries F hB.LieAlg 3 = ⊥ ∧ beta F B + 3 ≤ Module.finrank F P) ∨
      (3 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧
        Module.finrank F (annihilator B) + 3 = Module.finrank F P ∧
        beta F B + 3 = Module.finrank F P ∧
        ∃ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
          Irreducible lam.charpoly ∧ Matrix.det lam ≠ 0 ∧
          (let _ := LieAlgebra.Q3Lie.instLieRing htr
           let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
           Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q3Prod F lam (Module.finrank F P - 3)))) ∨
      ((2 : F) = 0 ∧ 4 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧
        Module.finrank F (annihilator B) + 4 = Module.finrank F P ∧
        beta F B + 4 = Module.finrank F P ∧
        ∃ (m lam mu : Matrix (Fin 2) (Fin 2) F) (htr₁ : Matrix.trace lam = 0)
            (htr₂ : Matrix.trace mu = 0) (hcomm : lam * mu = mu * lam),
          Matrix.trace m = 0 ∧ Irreducible m.charpoly ∧
          m ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} ∧
          Matrix.det lam ≠ 0 ∧ LinearIndependent F ![lam, mu] ∧
          lam ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          mu ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          (let _ := LieAlgebra.Q4Lie.instLieRing htr₁ htr₂ hcomm
           let _ := LieAlgebra.Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
           Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q4Prod F lam mu (Module.finrank F P - 4)))) := by
  by_cases hβ2 : beta F B + 2 = Module.finrank F P
  · exact Or.inl hβ2
  · right
    have hβ_le_α := beta_le_alpha F B
    have hβ3 : beta F B + 3 ≤ Module.finrank F P := by omega
    have hnorm : normalizer B A = A := by
      rcases isIdeal_or_normalizer_eq_self_of_isMaximalSubalgebra hB hmax with hI | hnorm
      · exfalso; have hle := finrank_le_beta F hI hA; omega
      · exact hnorm
    obtain ⟨hCompl, hdimP₁⟩ := isCompl_and_finrank_fittingOne hB hA hcodim hnorm
    obtain ⟨-, hann_eq⟩ := mul_eq_zero_and_annihilator_eq_lieCenter hB hmax hA hcodim hnorm
    let b₁ : Module.Basis (Fin 2) F (fittingOne B A) :=
      Module.finBasisOfFinrankEq F (fittingOne B A) hdimP₁
    obtain ⟨hhA, hh_ne⟩ := bracket_fittingOne_mem_and_ne_zero hB hmax hA hcodim hnorm hβ3 b₁
    set M := fittingOneRep hB hA b₁
    let h : P := B (b₁ 0 : P) (b₁ 1 : P)
    have htr_all : ∀ a : A, Matrix.trace (M a) = 0 := fun a ↦ by
      have h0 : B a.1 h = 0 := hA.isLieAbelian a.1 a.2 h hhA
      rw [bracket_fittingOne_basis_pair hB hA b₁ a] at h0
      exact (smul_eq_zero.mp h0).resolve_right hh_ne
    set lam := M ⟨h, hhA⟩
    have htr_lam : Matrix.trace lam = 0 := htr_all ⟨h, hhA⟩
    by_cases hdet0 : Matrix.det lam = 0
    · exact Or.inl
        ⟨derivedSeries_three_eq_bot_of_det_eq_zero hB hA hCompl b₁ hhA htr_lam hdet0, hβ3⟩
    · right
      have hlam_ne : lam ≠ 0 := fun h0 ↦ hdet0 (by rw [h0, Matrix.det_zero])
      have hcomm_range : ∀ X ∈ LinearMap.range M, ∀ Y ∈ LinearMap.range M, X * Y = Y * X := by
        rintro _ ⟨a₁, rfl⟩ _ ⟨a₂, rfl⟩; exact fittingOneRep_commute hB hA b₁ a₁ a₂
      have hrk_ge : 1 ≤ Module.finrank F (LinearMap.range M) := by
        rw [← finrank_span_singleton (K := F) hlam_ne]
        exact Submodule.finrank_mono
          ((Submodule.span_singleton_le_iff_mem lam _).mpr ⟨⟨h, hhA⟩, rfl⟩)
      have hrk_le : Module.finrank F (LinearMap.range M) ≤ 2 :=
        LieAlgebra.finrank_le_two_of_commute_matrix_two (LinearMap.range M) hcomm_range
      have hrn_M : Module.finrank F (LinearMap.range M) + Module.finrank F (lieCenter B) =
          Module.finrank F A :=
        finrank_range_fittingOneRep_add_finrank_lieCenter hB hmax hA hcodim hCompl b₁
      have hβ_ge : Module.finrank F (annihilator B) ≤ beta F B :=
        finrank_le_beta F (isIdeal_annihilator hB) (isAbelian_annihilator B)
      rcases (show Module.finrank F (LinearMap.range M) = 1 ∨
          Module.finrank F (LinearMap.range M) = 2 by omega) with hrk1 | hrk2
      · left
        have hdim_ann : Module.finrank F (annihilator B) + 3 = Module.finrank F P := by
          rw [hann_eq]; omega
        have hspan_lam : Submodule.span F {lam} = LinearMap.range M :=
          Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem lam _).mpr ⟨⟨h, hhA⟩, rfl⟩)
            (by rw [finrank_span_singleton hlam_ne, hrk1])
        have hirr : Irreducible lam.charpoly := by
          by_contra hred
          have hredT : ¬ Irreducible lam.transpose.charpoly := by rwa [Matrix.charpoly_transpose]
          obtain ⟨v, hv_ne, r, hv_eig⟩ :=
            LieAlgebra.exists_eigenvector_of_not_irreducible_charpoly lam.transpose hredT
          refine not_exists_common_transpose_eigenvector hB hmax hA hcodim hCompl b₁ hv_ne
            fun a ↦ ?_
          have hmem : M a ∈ Submodule.span F {lam} := hspan_lam ▸ LinearMap.mem_range_self M a
          rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hMa⟩
          exact ⟨c * r, by
            rw [← hMa, Matrix.transpose_smul, Matrix.smul_mulVec, hv_eig, smul_smul]⟩
        let _ := LieAlgebra.Q3Lie.instLieRing htr_lam
        let _ := LieAlgebra.Q3Lie.instLieAlgebra htr_lam
        let k := Module.finrank F P - 3
        let φ := q3LieHom hB htr_lam (fittingOneRep_bracket_basis hB hA b₁ ⟨h, hhA⟩ 0)
          (fittingOneRep_bracket_basis hB hA b₁ ⟨h, hhA⟩ 1) rfl
        let eqv : hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q3Prod F lam k :=
          prodAbelianLieEquiv hB (by omega)
            (by rw [LieAlgebra.finrank_Q3Lie]; omega) φ fun u c hc hval ↦ by
            let a_part : P := u.toQ3.coords 0 • h + c
            let p_part : P := u.toQ3.coords 1 • (b₁ 0 : P) + u.toQ3.coords 2 • (b₁ 1 : P)
            have hsum : a_part + p_part = 0 := by
              change (u.toQ3.coords 0 • h + u.toQ3.coords 1 • (b₁ 0 : P) +
                u.toQ3.coords 2 • (b₁ 1 : P)) + c = 0 at hval
              dsimp only [a_part, p_part]; rw [← hval]; abel
            have hcA : c ∈ A := lieCenter_le_of_isMaximalSubalgebra_codim_two hB hmax hA hcodim hc
            have ha_mem : a_part ∈ A := A.add_mem (A.smul_mem _ hhA) hcA
            have hp_mem : p_part ∈ fittingOne B A := (fittingOne B A).add_mem
              ((fittingOne B A).smul_mem _ (b₁ 0).2) ((fittingOne B A).smul_mem _ (b₁ 1).2)
            have hp0 : p_part = 0 :=
              hCompl.disjoint.le_bot ⟨eq_neg_of_add_eq_zero_right hsum ▸ A.neg_mem ha_mem, hp_mem⟩
            have ha0 : a_part = 0 := by rwa [hp0, add_zero] at hsum
            obtain ⟨hc1, hc2⟩ := fittingOne_coord_eq_zero b₁ hp0
            have hM_c : M ⟨c, hcA⟩ = 0 := LinearMap.mem_ker.mp
              ((fittingOneRep_mem_ker_iff hA hCompl hB b₁ ⟨c, hcA⟩).mpr hc)
            have hM_a : u.toQ3.coords 0 • lam = 0 := by
              calc u.toQ3.coords 0 • lam
                  = M (u.toQ3.coords 0 • ⟨h, hhA⟩ + ⟨c, hcA⟩) := by
                    rw [map_add, map_smul, hM_c, add_zero]
                _ = M 0 := congrArg M (Subtype.ext ha0)
                _ = 0 := map_zero M
            have hc0 : u.toQ3.coords 0 = 0 := (smul_eq_zero.mp hM_a).resolve_right hlam_ne
            refine ⟨?_, by dsimp only [a_part] at ha0; rwa [hc0, zero_smul, zero_add] at ha0⟩
            apply LieAlgebra.Q3Lie.ext; ext i; fin_cases i <;> [exact hc0; exact hc1; exact hc2]
        have hβ_le : beta F B ≤ k :=
          (beta_le_betaL F B).trans (((betaL_eq_lieAlgebra_beta F hB).trans
            ((LieAlgebra.beta_congr F eqv).trans (LieAlgebra.Q3Prod.beta_eq htr_lam hdet0 k))).le)
        exact ⟨by omega, hann_eq, hdim_ann, by omega, lam, htr_lam, hirr, hdet0, ⟨eqv⟩⟩
      · right
        have hdim_ann : Module.finrank F (annihilator B) + 4 = Module.finrank F P := by
          rw [hann_eq]; omega
        have htr_range : ∀ X ∈ LinearMap.range M, Matrix.trace X = 0 := by
          rintro _ ⟨a, rfl⟩; exact htr_all a
        obtain ⟨hchar2, m, -, htr_m, hm_not_one, hrange_eq⟩ :=
          LieAlgebra.eq_span_one_of_commute_traceless_finrank_two (LinearMap.range M) hcomm_range
            htr_range hrk2
        have hspan_lt : Submodule.span F {lam} < LinearMap.range M := by
          refine lt_of_le_of_ne
            ((Submodule.span_singleton_le_iff_mem lam _).mpr ⟨⟨h, hhA⟩, rfl⟩) fun heq ↦ ?_
          have h1 := finrank_span_singleton (K := F) hlam_ne
          rw [heq, hrk2] at h1; omega
        obtain ⟨mu, hmu_range, hmu_not_span⟩ := IsConcreteLE.exists_of_lt hspan_lt
        rcases LinearMap.mem_range.mp hmu_range with ⟨a₀, ha₀_eq⟩
        have htr₂ : Matrix.trace mu = 0 := ha₀_eq ▸ htr_all a₀
        have hcomm : lam * mu = mu * lam := ha₀_eq ▸ fittingOneRep_commute hB hA b₁ ⟨h, hhA⟩ a₀
        have hlam_span : lam ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) :=
          hrange_eq ▸ LinearMap.mem_range_self M ⟨h, hhA⟩
        have hmu_span : mu ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) :=
          hrange_eq ▸ hmu_range
        have hlin : LinearIndependent F ![lam, mu] := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
          have hg1 : g 1 = 0 := by
            by_contra hg1_ne; apply hmu_not_span; rw [Submodule.mem_span_singleton]
            refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
            have hsm := congrArg (fun X ↦ (g 1)⁻¹ • X) hg
            simp only [smul_add, smul_smul, inv_mul_cancel₀ hg1_ne, one_smul, smul_zero] at hsm
            rw [neg_mul, neg_smul, eq_neg_of_add_eq_zero_right hsm]
          rw [hg1, zero_smul, add_zero] at hg
          have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hlam_ne
          intro i; fin_cases i
          · exact hg0
          · exact hg1
        have hirr_m : Irreducible m.charpoly := by
          by_contra hred
          have hredT : ¬ Irreducible m.transpose.charpoly := by rwa [Matrix.charpoly_transpose]
          obtain ⟨v, hv_ne, r, hv_eig⟩ :=
            LieAlgebra.exists_eigenvector_of_not_irreducible_charpoly m.transpose hredT
          refine not_exists_common_transpose_eigenvector hB hmax hA hcodim hCompl b₁ hv_ne
            fun a ↦ ?_
          have hmem : M a ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) :=
            hrange_eq ▸ LinearMap.mem_range_self M a
          rcases Submodule.mem_span_pair.mp hmem with ⟨c₁, c₂, hMa⟩
          exact ⟨c₁ + c₂ * r, by
            rw [← hMa, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
              Matrix.transpose_one, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
              Matrix.one_mulVec, hv_eig, smul_smul, add_smul]⟩
        let _ := LieAlgebra.Q4Lie.instLieRing htr_lam htr₂ hcomm
        let _ := LieAlgebra.Q4Lie.instLieAlgebra htr_lam htr₂ hcomm
        let k := Module.finrank F P - 4
        have ha₀x : B a₀.1 (b₁ 0 : P) = mu 0 0 • (b₁ 0 : P) + mu 0 1 • (b₁ 1 : P) := by
          rw [← ha₀_eq]; exact fittingOneRep_bracket_basis hB hA b₁ a₀ 0
        have ha₀y : B a₀.1 (b₁ 1 : P) = mu 1 0 • (b₁ 0 : P) + mu 1 1 • (b₁ 1 : P) := by
          rw [← ha₀_eq]; exact fittingOneRep_bracket_basis hB hA b₁ a₀ 1
        let φ₄ := q4LieHom hB htr_lam htr₂ hcomm (hA.isLieAbelian h hhA a₀.1 a₀.2)
          (fittingOneRep_bracket_basis hB hA b₁ ⟨h, hhA⟩ 0)
          (fittingOneRep_bracket_basis hB hA b₁ ⟨h, hhA⟩ 1) ha₀x ha₀y rfl
        let eqv : hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q4Prod F lam mu k :=
          prodAbelianLieEquiv hB (by omega)
            (by rw [LieAlgebra.finrank_Q4Lie]; omega) φ₄ fun u c hc hval ↦ by
            let a_part : P := u.toQ4.coords 0 • h + u.toQ4.coords 1 • a₀.1 + c
            let p_part : P := u.toQ4.coords 2 • (b₁ 0 : P) + u.toQ4.coords 3 • (b₁ 1 : P)
            have hsum : a_part + p_part = 0 := by
              change (u.toQ4.coords 0 • h + u.toQ4.coords 1 • a₀.1 +
                u.toQ4.coords 2 • (b₁ 0 : P) + u.toQ4.coords 3 • (b₁ 1 : P)) + c = 0 at hval
              dsimp only [a_part, p_part]; rw [← hval]; abel
            have hcA : c ∈ A := lieCenter_le_of_isMaximalSubalgebra_codim_two hB hmax hA hcodim hc
            have ha_mem : a_part ∈ A :=
              A.add_mem (A.add_mem (A.smul_mem _ hhA) (A.smul_mem _ a₀.2)) hcA
            have hp_mem : p_part ∈ fittingOne B A := (fittingOne B A).add_mem
              ((fittingOne B A).smul_mem _ (b₁ 0).2) ((fittingOne B A).smul_mem _ (b₁ 1).2)
            have hp0 : p_part = 0 :=
              hCompl.disjoint.le_bot ⟨eq_neg_of_add_eq_zero_right hsum ▸ A.neg_mem ha_mem, hp_mem⟩
            have ha0 : a_part = 0 := by rwa [hp0, add_zero] at hsum
            obtain ⟨hc2, hc3⟩ := fittingOne_coord_eq_zero b₁ hp0
            have hM_c : M ⟨c, hcA⟩ = 0 := LinearMap.mem_ker.mp
              ((fittingOneRep_mem_ker_iff hA hCompl hB b₁ ⟨c, hcA⟩).mpr hc)
            have hM_a : u.toQ4.coords 0 • lam + u.toQ4.coords 1 • mu = 0 := by
              calc u.toQ4.coords 0 • lam + u.toQ4.coords 1 • mu
                  = M (u.toQ4.coords 0 • ⟨h, hhA⟩ + u.toQ4.coords 1 • a₀ + ⟨c, hcA⟩) := by
                    rw [map_add, map_add, map_smul, map_smul, ha₀_eq, hM_c, add_zero]
                _ = M 0 := congrArg M (Subtype.ext ha0)
                _ = 0 := map_zero M
            have h01 := (Fintype.linearIndependent_iff.mp hlin)
              ![u.toQ4.coords 0, u.toQ4.coords 1]
              (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
                using hM_a)
            have hc0 : u.toQ4.coords 0 = 0 := h01 0
            have hc1 : u.toQ4.coords 1 = 0 := h01 1
            refine ⟨?_, by
              dsimp only [a_part] at ha0
              rwa [hc0, hc1, zero_smul, zero_smul, add_zero, zero_add] at ha0⟩
            apply LieAlgebra.Q4Lie.ext; ext i; fin_cases i
            · exact hc0
            · exact hc1
            · exact hc2
            · exact hc3
        have hβ_le : beta F B ≤ k :=
          (beta_le_betaL F B).trans (((betaL_eq_lieAlgebra_beta F hB).trans
            ((LieAlgebra.beta_congr F eqv).trans
              (LieAlgebra.Q4Prod.beta_eq htr_lam htr₂ hcomm hdet0 hlin k))).le)
        exact ⟨hchar2, by omega, hann_eq, hdim_ann, by omega, m, lam, mu, htr_lam, htr₂, hcomm,
          htr_m, hirr_m, hm_not_one, hdet0, hlin, hlam_span, hmu_span, ⟨eqv⟩⟩

/-- Subtracted-dimension form of `PoissonAlgebra.codimTwo_of_isMaximalSubalgebra` when
`alpha F B = Module.finrank F P - 2`. -/
theorem codimTwo_of_isMaximalSubalgebra_sub {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [FiniteDimensional F P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B = Module.finrank F P - 2)
    {A : Submodule F P} (hmax : IsMaximalSubalgebra B A) (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P) :
    beta F B = Module.finrank F P - 2 ∨
      (3 ≤ Module.finrank F P ∧ LieAlgebra.derivedSeries F hB.LieAlg 3 = ⊥ ∧
        beta F B ≤ Module.finrank F P - 3) ∨
      (3 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧
        Module.finrank F (annihilator B) = Module.finrank F P - 3 ∧
        beta F B = Module.finrank F P - 3 ∧
        ∃ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
          Irreducible lam.charpoly ∧ Matrix.det lam ≠ 0 ∧
          (let _ := LieAlgebra.Q3Lie.instLieRing htr
           let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
           Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q3Prod F lam (Module.finrank F P - 3)))) ∨
      ((2 : F) = 0 ∧ 4 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧
        Module.finrank F (annihilator B) = Module.finrank F P - 4 ∧
        beta F B = Module.finrank F P - 4 ∧
        ∃ (m lam mu : Matrix (Fin 2) (Fin 2) F) (htr₁ : Matrix.trace lam = 0)
            (htr₂ : Matrix.trace mu = 0) (hcomm : lam * mu = mu * lam),
          Matrix.trace m = 0 ∧ Irreducible m.charpoly ∧
          m ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} ∧
          Matrix.det lam ≠ 0 ∧ LinearIndependent F ![lam, mu] ∧
          lam ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          mu ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          (let _ := LieAlgebra.Q4Lie.instLieRing htr₁ htr₂ hcomm
           let _ := LieAlgebra.Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
           Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q4Prod F lam mu (Module.finrank F P - 4)))) := by
  rcases codimTwo_of_isMaximalSubalgebra hB (by omega) hmax hA hcodim with
    h0 | ⟨hd, hβ⟩ | ⟨h3, hann, hdimA, hβ, hex⟩ | ⟨hc2, h4, hann, hdimA, hβ, hex⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, hd, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, hann, by omega, by omega, hex⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hc2, h4, hann, by omega, by omega, hex⟩))

end PoissonAlgebra

end Papers.arxiv_2405_05859
