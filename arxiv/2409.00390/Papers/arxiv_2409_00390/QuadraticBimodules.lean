module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v2,
   https://arxiv.org/abs/2409.00390v2, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.Representations

/-!
# Quadratic Algebras and Bimodule Self-Duality

Formalization of Section 3 (Part 2: Bimodule morphisms & self-duality characterization of
quadratic algebras) of E. Barreiro, S. Benayadi, and C. Rizzo, *Bialgebra theory for nearly
associative algebras and $LR$-algebras: Equivalence, characterization, and $LR$-Yang-Baxter
equation* (`arXiv:2409.00390v2`), under standard Lean axioms. See `Representations.lean` for
Section 3 (Part 1).

## Main declarations

- **Bimodule morphisms & isomorphisms (Definition 3.14)**: `IsBimoduleHom`,
  `isBimoduleHom_def`, `isBimoduleHom_iff`, `IsBimoduleEquiv`, `isBimoduleEquiv_def`,
  `isBimoduleEquiv_iff`, `IsBimoduleEquiv.symm`.
- **Self-duality characterization of quadratic algebras (Prop 3.12, Thm 3.13, Cor 3.15)**:
  `isBimoduleEquiv_toDual_of_quadratic`, `exists_dual_intertwining_of_quadratic`,
  `exists_quadratic_iff_exists_dual_intertwining`,
  `exists_quadratic_iff_exists_dual_bimoduleEquiv`.
- **Concrete self-dual witness**: `hyperbolicSixAlg_coadjoint_and_selfDual`.

## Source correspondence

`main.tex` (Section 3, lines `862–960`):
- `pro: Quad Alg and bimodules` (`862`, Prop 3.12): `isBimoduleEquiv_toDual_of_quadratic`,
  `exists_dual_intertwining_of_quadratic`.
- `Teo: quadratic and bimodules` (`880`, Thm 3.13):
  `exists_quadratic_iff_exists_dual_intertwining`.
- `def: isomorphismrepresentation` (`939`, Def 3.14): `IsBimoduleHom`, `IsBimoduleEquiv`,
  `IsBimoduleEquiv.symm`.
- `cor:existence of quadratic` (`958`, Cor 3.15):
  `exists_quadratic_iff_exists_dual_bimoduleEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative

/-! ### 4. Bimodule morphisms and self-duality characterization of quadratic algebras -/

section BimoduleEquiv

variable {R A V₁ V₂ : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]

/-- An `R`-linear map `Φ : V₁ →ₗ[R] V₂` is a *morphism of `A`-bimodules* if it intertwines both the
left and right actions of `A`. -/
def IsBimoduleHom (l₁ r₁ : A →ₗ[R] Module.End R V₁) (l₂ r₂ : A →ₗ[R] Module.End R V₂)
    (Φ : V₁ →ₗ[R] V₂) : Prop :=
  (∀ (x : A) (v : V₁), Φ (l₁ x v) = l₂ x (Φ v)) ∧ (∀ (x : A) (v : V₁), Φ (r₁ x v) = r₂ x (Φ v))

/-- Definitional unfolding of `IsBimoduleHom`. -/
theorem isBimoduleHom_def (l₁ r₁ : A →ₗ[R] Module.End R V₁) (l₂ r₂ : A →ₗ[R] Module.End R V₂)
    (Φ : V₁ →ₗ[R] V₂) :
    IsBimoduleHom l₁ r₁ l₂ r₂ Φ =
      ((∀ (x : A) (v : V₁), Φ (l₁ x v) = l₂ x (Φ v)) ∧
        (∀ (x : A) (v : V₁), Φ (r₁ x v) = r₂ x (Φ v))) := by rfl

@[simp, grind =] theorem isBimoduleHom_iff (l₁ r₁ : A →ₗ[R] Module.End R V₁)
    (l₂ r₂ : A →ₗ[R] Module.End R V₂) (Φ : V₁ →ₗ[R] V₂) :
    IsBimoduleHom l₁ r₁ l₂ r₂ Φ ↔
      (∀ (x : A) (v : V₁), Φ (l₁ x v) = l₂ x (Φ v)) ∧
        (∀ (x : A) (v : V₁), Φ (r₁ x v) = r₂ x (Φ v)) := by rfl

/-- An `R`-linear equivalence `Φ : V₁ ≃ₗ[R] V₂` is an *isomorphism of `A`-bimodules* if its
underlying linear map is a morphism of `A`-bimodules. -/
def IsBimoduleEquiv (l₁ r₁ : A →ₗ[R] Module.End R V₁) (l₂ r₂ : A →ₗ[R] Module.End R V₂)
    (Φ : V₁ ≃ₗ[R] V₂) : Prop :=
  IsBimoduleHom l₁ r₁ l₂ r₂ Φ.toLinearMap

/-- Definitional unfolding of `IsBimoduleEquiv`. -/
theorem isBimoduleEquiv_def (l₁ r₁ : A →ₗ[R] Module.End R V₁) (l₂ r₂ : A →ₗ[R] Module.End R V₂)
    (Φ : V₁ ≃ₗ[R] V₂) :
    IsBimoduleEquiv l₁ r₁ l₂ r₂ Φ = IsBimoduleHom l₁ r₁ l₂ r₂ Φ.toLinearMap := by rfl

@[simp, grind =] theorem isBimoduleEquiv_iff (l₁ r₁ : A →ₗ[R] Module.End R V₁)
    (l₂ r₂ : A →ₗ[R] Module.End R V₂) (Φ : V₁ ≃ₗ[R] V₂) :
    IsBimoduleEquiv l₁ r₁ l₂ r₂ Φ ↔
      (∀ (x : A) (v : V₁), Φ (l₁ x v) = l₂ x (Φ v)) ∧
        (∀ (x : A) (v : V₁), Φ (r₁ x v) = r₂ x (Φ v)) := by rfl

/-- Symmetry of `IsBimoduleEquiv` under `LinearEquiv.symm`. -/
theorem IsBimoduleEquiv.symm {l₁ r₁ : A →ₗ[R] Module.End R V₁} {l₂ r₂ : A →ₗ[R] Module.End R V₂}
    {Φ : V₁ ≃ₗ[R] V₂} (hΦ : IsBimoduleEquiv l₁ r₁ l₂ r₂ Φ) :
    IsBimoduleEquiv l₂ r₂ l₁ r₁ Φ.symm := by
  rw [isBimoduleEquiv_iff] at hΦ ⊢
  refine ⟨fun x w ↦ Φ.injective ?_, fun x w ↦ Φ.injective ?_⟩
  · calc Φ (Φ.symm (l₂ x w)) = l₂ x w := Φ.apply_symm_apply _
      _ = l₂ x (Φ (Φ.symm w)) := by rw [Φ.apply_symm_apply]
      _ = Φ (l₁ x (Φ.symm w)) := (hΦ.1 x (Φ.symm w)).symm
  · calc Φ (Φ.symm (r₂ x w)) = r₂ x w := Φ.apply_symm_apply _
      _ = r₂ x (Φ (Φ.symm w)) := by rw [Φ.apply_symm_apply]
      _ = Φ (r₁ x (Φ.symm w)) := (hΦ.2 x (Φ.symm w)).symm

end BimoduleEquiv

section QuadraticSelfDual

/-- A quadratic bilinear form `B` on a finite-dimensional nonassociative `K`-algebra `A` induces an
explicit `A`-bimodule isomorphism `B.toDual hB.nondegenerate : A ≃ₗ[K] Module.Dual K A` between the
adjoint and dual-adjoint actions. -/
theorem isBimoduleEquiv_toDual_of_quadratic {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {B : LinearMap.BilinForm K A} (hB : IsQuadratic B) :
    IsBimoduleEquiv (LinearMap.mul K A) (LinearMap.mul K A).flip
      (dualLeftMap (LinearMap.mul K A).flip) (dualRightMap (LinearMap.mul K A))
      (B.toDual hB.nondegenerate) := by
  rw [isBimoduleEquiv_iff]
  refine ⟨fun x a ↦ LinearMap.ext fun b ↦ ?_, fun x a ↦ LinearMap.ext fun b ↦ ?_⟩
  · simp only [LinearMap.mul_apply', dualLeftMap_apply, LinearMap.flip_apply]
    change B (x * a) b = B a (b * x)
    calc B (x * a) b = B b (x * a) := hB.isSymm.eq _ _
      _ = B (b * x) a := (LinearMap.BilinForm.isInvariant_iff _ |>.mp hB.isInvariant b x a).symm
      _ = B a (b * x) := hB.isSymm.eq _ _
  · simp only [LinearMap.mul_apply', LinearMap.flip_apply, dualRightMap_apply]
    change B (a * x) b = B a (x * b)
    exact (LinearMap.BilinForm.isInvariant_iff _).mp hB.isInvariant a x b

/-- Every finite-dimensional quadratic `K`-algebra `(A, B)` admits a linear isomorphism
`Φ : A ≃ₗ[K] Module.Dual K A` intertwining left and right multiplications with `L*` and `R*`. -/
theorem exists_dual_intertwining_of_quadratic {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {B : LinearMap.BilinForm K A} (hB : IsQuadratic B) :
    ∃ Φ : A ≃ₗ[K] Module.Dual K A,
      (∀ x a : A,
        Φ (LinearMap.mulLeft K x a) = dualLeftMap (LinearMap.mul K A).flip x (Φ a)) ∧
      (∀ x a : A,
        Φ (LinearMap.mulRight K x a) = dualRightMap (LinearMap.mul K A) x (Φ a)) := by
  have hΦ := isBimoduleEquiv_toDual_of_quadratic hB
  rw [isBimoduleEquiv_iff] at hΦ
  exact ⟨B.toDual hB.nondegenerate, hΦ.1, hΦ.2⟩

private lemma isCompl_sup_left_of_disjoint {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {W N U : Submodule K A} (hNW : Disjoint N W) (hU : IsCompl (W ⊔ N) U) :
    IsCompl W (N ⊔ U) := by
  refine ⟨?_, by rw [codisjoint_iff, ← sup_assoc, hU.sup_eq_top]⟩
  rw [disjoint_iff, Submodule.eq_bot_iff]
  rintro x ⟨hxW, hxNU⟩
  rcases Submodule.mem_sup.mp hxNU with ⟨n, hn, u, hu, rfl⟩
  have huWN : u ∈ W ⊔ N := by
    simpa only [add_sub_cancel_left] using
      (W ⊔ N).sub_mem (Submodule.mem_sup_left hxW) (Submodule.mem_sup_right hn)
  have hu0 : u = 0 := by
    have hmem : u ∈ (W ⊔ N) ⊓ U := Submodule.mem_inf.mpr ⟨huWN, hu⟩
    rwa [hU.disjoint.eq_bot, Submodule.mem_bot] at hmem
  rw [hu0, add_zero] at hxW ⊢
  have hn0 : n ∈ N ⊓ W := Submodule.mem_inf.mpr ⟨hn, hxW⟩
  rwa [hNW.eq_bot, Submodule.mem_bot] at hn0

/-- A finite-dimensional nonassociative algebra `A` over a field `K` with `char(K) ≠ 2` admits a
quadratic bilinear form if and only if there exists a linear isomorphism
`Φ : A ≃ₗ[K] Module.Dual K A` intertwining left and right multiplications with `L*` and `R*`. -/
theorem exists_quadratic_iff_exists_dual_intertwining {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] :
    (∃ B : LinearMap.BilinForm K A, IsQuadratic B) ↔
      ∃ Φ : A ≃ₗ[K] Module.Dual K A,
        (∀ x a : A,
          Φ (LinearMap.mulLeft K x a) = dualLeftMap (LinearMap.mul K A).flip x (Φ a)) ∧
        (∀ x a : A,
          Φ (LinearMap.mulRight K x a) = dualRightMap (LinearMap.mul K A) x (Φ a)) := by
  classical
  refine ⟨fun ⟨B, hB⟩ ↦ exists_dual_intertwining_of_quadratic hB, ?_⟩
  rintro ⟨Φ, hΦL, hΦR⟩
  let T : LinearMap.BilinForm K A := Φ.toLinearMap
  have hT_nondeg : T.Nondegenerate :=
    ⟨fun x hx ↦ Φ.injective (LinearMap.ext fun y ↦ by simpa [T] using hx y),
     fun y hy ↦ (Module.forall_dual_apply_eq_zero_iff K y).mp fun f ↦ by
       simpa [T] using hy (Φ.symm f)⟩
  have hT_inv (x y z : A) : T (x * y) z = T x (y * z) := by
    simpa [T] using LinearMap.congr_fun (hΦR y x) z
  have hT_cyc (x y z : A) : T (x * y) z = T y (z * x) := by
    simpa [T] using LinearMap.congr_fun (hΦL x y) z
  let Ts : LinearMap.BilinForm K A := (2 : K)⁻¹ • (T + T.flip)
  let Ta : LinearMap.BilinForm K A := (2 : K)⁻¹ • (T - T.flip)
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hTs_Ta : Ts + Ta = T := by
    ext x y
    simp only [Ts, Ta, LinearMap.BilinForm.add_apply, LinearMap.smul_apply,
      LinearMap.BilinForm.sub_apply, LinearMap.BilinForm.flip_apply, smul_eq_mul]
    field_simp
    ring
  have hTs_symm : Ts.IsSymm := ⟨fun x y ↦ by
    simp only [Ts, LinearMap.smul_apply, LinearMap.BilinForm.add_apply,
      LinearMap.BilinForm.flip_apply, smul_eq_mul, add_comm]⟩
  have hTs_inv : Ts.IsInvariant := (LinearMap.BilinForm.isInvariant_iff Ts).mpr fun x y z ↦ by
    simp only [Ts, LinearMap.smul_apply, LinearMap.BilinForm.add_apply,
      LinearMap.BilinForm.flip_apply, smul_eq_mul]
    rw [hT_inv x y z, hT_cyc y z x]
  have hTa_mul (x y z : A) : Ta (x * y) z = 0 := by
    have hTa_inv (u v w : A) : Ta (u * v) w = Ta u (v * w) := by
      simp only [Ta, LinearMap.smul_apply, LinearMap.BilinForm.sub_apply,
        LinearMap.BilinForm.flip_apply, smul_eq_mul]
      rw [hT_inv u v w, hT_cyc v w u]
    have hTa_cyc : Ta (x * y) z = Ta y (z * x) := by
      simp only [Ta, LinearMap.smul_apply, LinearMap.BilinForm.sub_apply,
        LinearMap.BilinForm.flip_apply, smul_eq_mul]
      rw [hT_cyc x y z, hT_inv z x y]
    have hTa_skew : Ta (y * z) x = -Ta x (y * z) := by
      simp only [Ta, LinearMap.smul_apply, LinearMap.BilinForm.sub_apply,
        LinearMap.BilinForm.flip_apply, smul_eq_mul]
      ring
    have hcyc : Ta (x * y) z = -Ta (x * y) z :=
      hTa_cyc.trans ((hTa_inv y z x).symm.trans (hTa_skew.trans (by rw [hTa_inv x y z])))
    exact (mul_eq_zero.mp (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hcyc)).resolve_left h2
  let N : Submodule K A := LinearMap.ker Ta
  let W : Submodule K A := LinearMap.ker Ts
  have h_mul_N (x y : A) : x * y ∈ N := LinearMap.mem_ker.mpr (LinearMap.ext fun z ↦ hTa_mul x y z)
  have hNW : Disjoint N W := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hxN, hxW⟩
    refine hT_nondeg.1 x fun y ↦ ?_
    calc T x y = Ts x y + Ta x y := by rw [← hTs_Ta]; rfl
      _ = 0 := by
        rw [LinearMap.congr_fun (LinearMap.mem_ker.mp hxW) y,
          LinearMap.congr_fun (LinearMap.mem_ker.mp hxN) y]
        simp
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (W ⊔ N)
  let V : Submodule K A := N ⊔ U
  have hWV : IsCompl W V := isCompl_sup_left_of_disjoint hNW hU
  let b := Module.finBasis K W
  let H : LinearMap.BilinForm K W := b.toDual
  have hH_symm : H.IsSymm := (LinearMap.BilinForm.isSymm_iff_basis b).mpr fun i j ↦ by
    simp only [H, Module.Basis.toDual_apply, eq_comm]
  have hH_sep : H.SeparatingLeft := LinearMap.separatingLeft_iff_ker_eq_bot.mpr b.toDual_ker
  let pW : A →ₗ[K] W := W.projectionOnto V hWV
  let B : LinearMap.BilinForm K A := Ts + H.compl₁₂ pW pW
  have hB_symm : B.IsSymm := hTs_symm.add ⟨fun x y ↦ hH_symm.eq (pW x) (pW y)⟩
  have hB_inv : B.IsInvariant := (LinearMap.BilinForm.isInvariant_iff B).mpr fun x y z ↦ by
    have hxy : pW (x * y) = 0 :=
      (W.projectionOnto_apply_eq_zero_iff hWV).mpr (Submodule.mem_sup_left (h_mul_N x y))
    have hyz : pW (y * z) = 0 :=
      (W.projectionOnto_apply_eq_zero_iff hWV).mpr (Submodule.mem_sup_left (h_mul_N y z))
    simp only [B, LinearMap.BilinForm.add_apply, LinearMap.compl₁₂_apply, hxy, hyz,
      LinearMap.BilinForm.zero_left, LinearMap.BilinForm.zero_right, add_zero]
    exact (LinearMap.BilinForm.isInvariant_iff Ts).mp hTs_inv x y z
  have hB_sep : B.SeparatingLeft := fun x hx ↦ by
    have hpW : pW x = 0 := hH_sep (pW x) fun w ↦ by
      have hx_w : Ts x w.1 = 0 :=
        (hTs_symm.eq w.1 x).symm.trans (LinearMap.congr_fun (LinearMap.mem_ker.mp w.2) x)
      have hBxw := hx w.1
      simp only [B, LinearMap.BilinForm.add_apply, hx_w, zero_add, LinearMap.compl₁₂_apply] at hBxw
      simpa [pW, Submodule.projectionOnto_apply_left hWV w] using hBxw
    have hxV : x ∈ V := (W.projectionOnto_apply_eq_zero_iff hWV).mp hpW
    have hxW : x ∈ W := LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ by
      have hw' : Ts x (W.projection V hWV y) = 0 :=
        (hTs_symm.eq _ x).symm.trans
          (LinearMap.congr_fun (LinearMap.mem_ker.mp (W.projection_apply_mem hWV y)) x)
      have hv' : Ts x (V.projection W hWV.symm y) = 0 := by
        have hpv' : pW (V.projection W hWV.symm y) = 0 :=
          (W.projectionOnto_apply_eq_zero_iff hWV).mpr (V.projection_apply_mem hWV.symm y)
        have hBxv := hx (V.projection W hWV.symm y)
        simp only [B, LinearMap.BilinForm.add_apply, LinearMap.compl₁₂_apply, hpv',
          LinearMap.BilinForm.zero_right, add_zero] at hBxv
        exact hBxv
      simp only [LinearMap.zero_apply]
      rw [← Submodule.projection_add_projection_eq_self hWV y, LinearMap.BilinForm.add_right,
        hw', hv', add_zero])
    have hxWV : x ∈ W ⊓ V := Submodule.mem_inf.mpr ⟨hxW, hxV⟩
    rwa [hWV.disjoint.eq_bot, Submodule.mem_bot] at hxWV
  refine ⟨B, (NearlyAssociative.isQuadratic_iff B).mpr
    ⟨hB_symm, ⟨hB_sep, fun y hy ↦ hB_sep y fun x ↦ ?_⟩, hB_inv⟩⟩
  rw [hB_symm.eq]
  exact hy x

/-- A finite-dimensional nonassociative algebra `A` over a field `K` with `char(K) ≠ 2` admits a
quadratic bilinear form if and only if its adjoint and dual-adjoint `A`-bimodules are
isomorphic. -/
theorem exists_quadratic_iff_exists_dual_bimoduleEquiv {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] :
    (∃ B : LinearMap.BilinForm K A, IsQuadratic B) ↔
      ∃ Φ : A ≃ₗ[K] Module.Dual K A,
        IsBimoduleEquiv (LinearMap.mul K A) (LinearMap.mul K A).flip
          (dualLeftMap (LinearMap.mul K A).flip) (dualRightMap (LinearMap.mul K A)) Φ := by
  rw [exists_quadratic_iff_exists_dual_intertwining]
  simp only [isBimoduleEquiv_iff]
  rfl

/-- Concrete six-dimensional nonassociative witness `HyperbolicSixAlg` jointly verifying quadratic
structure, near associativity, nonassociativity, the coadjoint representation, and `A`-bimodule
self-duality. -/
theorem hyperbolicSixAlg_coadjoint_and_selfDual :
    IsQuadratic HyperbolicSixAlg.quadForm ∧
      IsNearlyAssociative HyperbolicSixAlg ∧
      (∃ x y z : HyperbolicSixAlg, associator x y z ≠ 0) ∧
      IsRepresentation (dualLeftMap (LinearMap.mul ℚ HyperbolicSixAlg).flip)
        (dualRightMap (LinearMap.mul ℚ HyperbolicSixAlg)) ∧
      ∃ Φ : HyperbolicSixAlg ≃ₗ[ℚ] Module.Dual ℚ HyperbolicSixAlg,
        IsBimoduleEquiv (LinearMap.mul ℚ HyperbolicSixAlg)
          (LinearMap.mul ℚ HyperbolicSixAlg).flip
          (dualLeftMap (LinearMap.mul ℚ HyperbolicSixAlg).flip)
          (dualRightMap (LinearMap.mul ℚ HyperbolicSixAlg)) Φ := by
  let _ : FiniteDimensional ℚ HyperbolicSixAlg :=
    inferInstanceAs (FiniteDimensional ℚ (Fin 6 → ℚ))
  have hQ := HyperbolicSixAlg.isQuadratic_quadForm
  exact ⟨hQ, inferInstance, HyperbolicSixAlg.nonassoc_and_noncomm.2.2.2.1,
    isRepresentation_coadjoint_of_quadratic hQ,
    ⟨HyperbolicSixAlg.quadForm.toDual hQ.nondegenerate, isBimoduleEquiv_toDual_of_quadratic hQ⟩⟩

end QuadraticSelfDual

end Papers.arxiv_2409_00390

end
