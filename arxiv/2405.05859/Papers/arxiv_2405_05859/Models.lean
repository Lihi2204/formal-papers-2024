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

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Papers.arxiv_2405_05859.Defs

/-!
# Concrete Lie and Poisson Algebra Families `L₁(γ)` and `𝔭ₙ(γ)`

Canonical coordinate-space models and structural classification theorems for the concrete Lie and
Poisson algebra families appearing in the codimension-two theory:
- The `k`-dimensional abelian Lie algebra `LieAlgebra.AbelianLie` and the 3-dimensional parametric
  simple Lie algebra `LieAlgebra.L1` (`L₁(γ)`), simple in arbitrary characteristic and isomorphic
  to `𝔰𝔩₂` (and `L₁(0)`) away from characteristic 2, together with the direct sum
  `LieAlgebra.L1Prod` (`L₁(γ) ⊕ F^k`).
- The componentwise product bracket `PoissonAlgebra.prodBracket`, the `k`-dimensional zero Poisson
  algebra `PoissonAlgebra.ZeroPoisson`, the 4-dimensional non-unital Poisson algebra
  `PoissonAlgebra.P4` (`𝔭₄(γ)`), and its direct sum `PoissonAlgebra.Pn`
  (`𝔭ₙ(γ) = 𝔭₄(γ) ⊕ F^{n-4}`), together with `𝔭₄(γ) ≅ 𝔭₄(0)` away from characteristic 2, the
  identification of `(𝔭ₙ(γ))_L` with `L₁(γ) ⊕ F^{n-3}`, and the codimension-two abelian subalgebra
  in `𝔭ₙ(γ)`.

## Main declarations

- `LieAlgebra.AbelianLie`, `LieAlgebra.finrank_abelianLie`
- `LieAlgebra.L1`, `LieAlgebra.finrank_L1`, `LieAlgebra.L1.isSimple`,
  `LieAlgebra.L1.not_isSolvable`, `LieAlgebra.L1.equivZero`, `LieAlgebra.L1.equivSl2`,
  `LieAlgebra.L1.alpha_eq_one`, `LieAlgebra.L1.beta_eq_zero`, `LieAlgebra.L1Prod`,
  `LieAlgebra.finrank_L1Prod`
- `PoissonAlgebra.prodBracket`, `PoissonAlgebra.isPoissonBracket_prodBracket`,
  `PoissonAlgebra.ZeroPoisson`, `PoissonAlgebra.finrank_zeroPoisson`
- `PoissonAlgebra.P4`, `PoissonAlgebra.P4Bracket`, `PoissonAlgebra.finrank_P4`,
  `PoissonAlgebra.isPoissonBracket_P4Bracket`, `PoissonAlgebra.isNonTrivial_P4Bracket`,
  `PoissonAlgebra.P4.equivZero`, `PoissonAlgebra.P4.lieAlgEquiv`
- `PoissonAlgebra.Pn`, `PoissonAlgebra.PnBracket`, `PoissonAlgebra.isPoissonBracket_PnBracket`,
  `PoissonAlgebra.isNonTrivial_PnBracket`, `PoissonAlgebra.finrank_Pn`,
  `PoissonAlgebra.Pn.equivZero`, `PoissonAlgebra.Pn.lieAlgEquiv`,
  `PoissonAlgebra.Pn.exists_isAbelian_codim_two`

## Source correspondence

- Family `L₁(γ)` and isomorphism with `𝔰𝔩₂`: `LieAlgebra.L1`, `LieAlgebra.L1.isSimple`,
  `LieAlgebra.L1.equivZero`, `LieAlgebra.L1.equivSl2`.
- Algebra `𝔭₄(γ)` and `𝔭ₙ(γ)` in Lemma `\label{sl2+}`: `PoissonAlgebra.P4`,
  `PoissonAlgebra.P4Bracket`, `PoissonAlgebra.P4.equivZero`, `PoissonAlgebra.Pn`,
  `PoissonAlgebra.PnBracket`, `PoissonAlgebra.Pn.lieAlgEquiv`,
  `PoissonAlgebra.Pn.exists_isAbelian_codim_two`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace LieAlgebra

/-- The `k`-dimensional abelian Lie algebra over `R` with underlying coordinate space `Fin k → R`
and identically zero Lie bracket. -/
@[ext]
structure AbelianLie (R : Type*) (k : ℕ) where
  /-- Coordinate representation in `Fin k → R`. -/
  coords : Fin k → R

namespace AbelianLie

section CommRing

variable {R : Type*} [CommRing R] {k : ℕ}

instance : Zero (AbelianLie R k) := ⟨⟨0⟩⟩
instance : Add (AbelianLie R k) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance : Neg (AbelianLie R k) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance : Sub (AbelianLie R k) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance : SMul ℕ (AbelianLie R k) := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance : SMul ℤ (AbelianLie R k) := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance : SMul R (AbelianLie R k) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩
instance : Bracket (AbelianLie R k) (AbelianLie R k) := ⟨fun _ _ ↦ 0⟩

@[simp] lemma zero_coords : (0 : AbelianLie R k).coords = 0 := rfl
@[simp] lemma add_coords (x y : AbelianLie R k) : (x + y).coords = x.coords + y.coords := rfl
@[simp] lemma neg_coords (x : AbelianLie R k) : (-x).coords = -x.coords := rfl
@[simp] lemma sub_coords (x y : AbelianLie R k) : (x - y).coords = x.coords - y.coords := rfl
@[simp] lemma smul_coords (r : R) (x : AbelianLie R k) : (r • x).coords = r • x.coords := rfl
@[simp] lemma bracket_eq_zero (x y : AbelianLie R k) : ⁅x, y⁆ = 0 := rfl

/-- Additive group structure on `AbelianLie R k`. -/
instance : AddCommGroup (AbelianLie R k) :=
  Function.Injective.addCommGroup AbelianLie.coords (fun _ _ ↦ AbelianLie.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `AbelianLie R k`. -/
instance : Module R (AbelianLie R k) :=
  Function.Injective.module R
    { toFun := AbelianLie.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ AbelianLie.ext) (fun _ _ ↦ rfl)

/-- Trivial `LieRing` structure on `AbelianLie R k`. -/
instance : LieRing (AbelianLie R k) where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp

/-- Trivial `LieAlgebra` structure on `AbelianLie R k`. -/
instance : LieAlgebra R (AbelianLie R k) where
  lie_smul _ _ _ := by simp

/-- `AbelianLie R k` is Lie-abelian. -/
instance : IsLieAbelian (AbelianLie R k) := ⟨fun _ _ ↦ rfl⟩

end CommRing

/-- Canonical `R`-linear equivalence between `AbelianLie R k` and `Fin k → R`. -/
def toLinearEquiv (R : Type*) [CommRing R] (k : ℕ) : AbelianLie R k ≃ₗ[R] (Fin k → R) where
  toFun := AbelianLie.coords; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := AbelianLie.mk; left_inv _ := rfl; right_inv _ := rfl

/-- Standard coordinate basis of `AbelianLie R k`. -/
noncomputable def basis (R : Type*) [CommRing R] (k : ℕ) :
    Module.Basis (Fin k) R (AbelianLie R k) :=
  Module.Basis.ofEquivFun (toLinearEquiv R k)

section LinearEquivLemmas

variable {R : Type*} [CommRing R] {k : ℕ}

@[simp] lemma toLinearEquiv_apply (x : AbelianLie R k) : toLinearEquiv R k x = x.coords := rfl
@[simp] lemma toLinearEquiv_symm_apply (f : Fin k → R) :
    (toLinearEquiv R k).symm f = ⟨f⟩ := rfl

end LinearEquivLemmas

section Field
variable (F : Type*) [Field F] (k : ℕ)
/-- `AbelianLie F k` is finite-dimensional over `F`. -/
instance : FiniteDimensional F (AbelianLie F k) :=
  (toLinearEquiv F k).symm.finiteDimensional
end Field
end AbelianLie

/-- The dimension of `AbelianLie F k` over `F` is `k`. -/
@[simp]
theorem finrank_abelianLie (F : Type*) [Field F] (k : ℕ) :
    Module.finrank F (AbelianLie F k) = k :=
  (AbelianLie.toLinearEquiv F k).finrank_eq.trans (Module.finrank_fin_fun F)

/-- The 3-dimensional Lie algebra `L₁(γ)` over `R` with basis `(e₁, e₂, e₃)` and Lie brackets
`[e₁, e₂] = e₂`, `[e₁, e₃] = γ • e₂ - e₃`, `[e₂, e₃] = e₁`. -/
@[ext]
structure L1 (R : Type*) (γ : R) where
  /-- Coordinate vector in `Fin 3 → R` with respect to `(e₁, e₂, e₃)`. -/
  coords : Fin 3 → R

namespace L1

section CommRing

variable {R : Type*} [CommRing R] {γ : R}

instance : Zero (L1 R γ) := ⟨⟨0⟩⟩
instance : Add (L1 R γ) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance : Neg (L1 R γ) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance : Sub (L1 R γ) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance : SMul ℕ (L1 R γ) := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance : SMul ℤ (L1 R γ) := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance : SMul R (L1 R γ) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

/-- Coordinate Lie bracket on `L₁(γ)`. -/
def bracketCoords (γ : R) (u v : Fin 3 → R) : Fin 3 → R
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => (u 0 * v 1 - u 1 * v 0) + γ * (u 0 * v 2 - u 2 * v 0)
  | 2 => -(u 0 * v 2 - u 2 * v 0)

@[simp] lemma bracketCoords_zero (γ : R) (u v : Fin 3 → R) :
    bracketCoords γ u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma bracketCoords_one (γ : R) (u v : Fin 3 → R) :
    bracketCoords γ u v 1 = (u 0 * v 1 - u 1 * v 0) + γ * (u 0 * v 2 - u 2 * v 0) := rfl
@[simp] lemma bracketCoords_two (γ : R) (u v : Fin 3 → R) :
    bracketCoords γ u v 2 = -(u 0 * v 2 - u 2 * v 0) := rfl

instance : Bracket (L1 R γ) (L1 R γ) := ⟨fun x y ↦ ⟨bracketCoords γ x.coords y.coords⟩⟩

@[simp] lemma zero_coords : (0 : L1 R γ).coords = 0 := rfl
@[simp] lemma add_coords (x y : L1 R γ) : (x + y).coords = x.coords + y.coords := rfl
@[simp] lemma neg_coords (x : L1 R γ) : (-x).coords = -x.coords := rfl
@[simp] lemma sub_coords (x y : L1 R γ) : (x - y).coords = x.coords - y.coords := rfl
@[simp] lemma smul_coords (r : R) (x : L1 R γ) : (r • x).coords = r • x.coords := rfl
@[simp] lemma bracket_coords (x y : L1 R γ) :
    ⁅x, y⁆.coords = bracketCoords γ x.coords y.coords := rfl

/-- Additive group structure on `L1 R γ`. -/
instance : AddCommGroup (L1 R γ) :=
  Function.Injective.addCommGroup L1.coords (fun _ _ ↦ L1.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `L1 R γ`. -/
instance : Module R (L1 R γ) :=
  Function.Injective.module R
    { toFun := L1.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ L1.ext) (fun _ _ ↦ rfl)

/-- `LieRing` structure on `L1 R γ` in arbitrary characteristic. -/
instance : LieRing (L1 R γ) where
  add_lie x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_add x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_self x := by ext i; fin_cases i <;> simp <;> ring
  leibniz_lie x y z := by ext i; fin_cases i <;> simp <;> ring

/-- `LieAlgebra` structure on `L1 R γ` over `R`. -/
instance : LieAlgebra R (L1 R γ) where
  lie_smul r x y := by ext i; fin_cases i <;> simp <;> ring

end CommRing

/-- Canonical `R`-linear equivalence between `L1 R γ` and `Fin 3 → R`. -/
def toLinearEquiv (R : Type*) [CommRing R] (γ : R) : L1 R γ ≃ₗ[R] (Fin 3 → R) where
  toFun := L1.coords; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := L1.mk; left_inv _ := rfl; right_inv _ := rfl

/-- Standard coordinate basis `(e₁, e₂, e₃)` of `L1 R γ`. -/
noncomputable def basis (R : Type*) [CommRing R] (γ : R) : Module.Basis (Fin 3) R (L1 R γ) :=
  Module.Basis.ofEquivFun (toLinearEquiv R γ)

/-- First basis element `e₁` of `L₁(γ)`. -/
def e1 (R : Type*) [CommRing R] (γ : R) : L1 R γ := ⟨![1, 0, 0]⟩
/-- Second basis element `e₂` of `L₁(γ)`. -/
def e2 (R : Type*) [CommRing R] (γ : R) : L1 R γ := ⟨![0, 1, 0]⟩
/-- Third basis element `e₃` of `L₁(γ)`. -/
def e3 (R : Type*) [CommRing R] (γ : R) : L1 R γ := ⟨![0, 0, 1]⟩

section BasisLemmas
variable {R : Type*} [CommRing R] {γ : R}
@[simp] lemma toLinearEquiv_apply (x : L1 R γ) : toLinearEquiv R γ x = x.coords := rfl
@[simp] lemma toLinearEquiv_symm_apply (f : Fin 3 → R) : (toLinearEquiv R γ).symm f = ⟨f⟩ := rfl
@[simp] lemma e1_coords : (e1 R γ).coords = ![1, 0, 0] := rfl
@[simp] lemma e2_coords : (e2 R γ).coords = ![0, 1, 0] := rfl
@[simp] lemma e3_coords : (e3 R γ).coords = ![0, 0, 1] := rfl
lemma coords_eq_sum (x : L1 R γ) :
    x = x.coords 0 • e1 R γ + x.coords 1 • e2 R γ + x.coords 2 • e3 R γ := by
  ext i; fin_cases i <;> simp
@[simp] lemma lie_e1_e2 : ⁅e1 R γ, e2 R γ⁆ = e2 R γ := by ext i; fin_cases i <;> simp
@[simp] lemma lie_e1_e3 : ⁅e1 R γ, e3 R γ⁆ = γ • e2 R γ - e3 R γ := by ext i; fin_cases i <;> simp
@[simp] lemma lie_e2_e3 : ⁅e2 R γ, e3 R γ⁆ = e1 R γ := by ext i; fin_cases i <;> simp
end BasisLemmas

section Field

variable (F : Type*) [Field F] (γ : F)

/-- `L1 F γ` is finite-dimensional over `F`. -/
instance : FiniteDimensional F (L1 F γ) :=
  (toLinearEquiv F γ).symm.finiteDimensional

private lemma eq_top_of_e2_mem {I : LieIdeal F (L1 F γ)} (he2 : e2 F γ ∈ I) : I = ⊤ := by
  have he1 : e1 F γ ∈ I := by
    have h : ⁅e3 F γ, e2 F γ⁆ ∈ I := I.lie_mem he2
    rw [← lie_skew, lie_e2_e3] at h
    exact neg_neg (e1 F γ) ▸ I.neg_mem h
  have he3 : e3 F γ ∈ I := by
    have h : ⁅e3 F γ, e1 F γ⁆ ∈ I := I.lie_mem he1
    rw [← lie_skew, lie_e1_e3, neg_sub] at h
    have h' := I.add_mem h (I.smul_mem γ he2)
    simpa [sub_add_cancel] using h'
  rw [eq_top_iff]
  intro x _
  rw [coords_eq_sum x]
  exact I.add_mem (I.add_mem (I.smul_mem _ he1) (I.smul_mem _ he2)) (I.smul_mem _ he3)

/-- `L₁(γ)` is a simple Lie algebra over any field `F` of arbitrary characteristic. -/
instance isSimple : LieAlgebra.IsSimple F (L1 F γ) where
  eq_bot_or_eq_top I := by
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      obtain ⟨v, hvI, hv0⟩ : ∃ v ∈ I, v ≠ 0 := by
        by_contra! h
        exact hbot (eq_bot_iff.mpr fun x hx ↦ by rw [h x hx]; exact LieSubmodule.zero_mem ⊥)
      have hv1 : ⁅e2 F γ, v⁆ ∈ I := I.lie_mem hvI
      have hv2 : ⁅e2 F γ, ⁅e2 F γ, v⁆⁆ ∈ I := I.lie_mem hv1
      have h_eq2 : ⁅e2 F γ, ⁅e2 F γ, v⁆⁆ = (-v.coords 2) • e2 F γ := by
        ext i; fin_cases i <;> simp
      by_cases hc2 : v.coords 2 ≠ 0
      · rw [h_eq2] at hv2
        exact eq_top_of_e2_mem F γ (by
          simpa [hc2] using I.smul_mem (-v.coords 2)⁻¹ hv2)
      · push Not at hc2
        have h_eq1 : ⁅e2 F γ, v⁆ = (-v.coords 0) • e2 F γ := by
          ext i; fin_cases i <;> simp [hc2]
        by_cases hc0 : v.coords 0 ≠ 0
        · rw [h_eq1] at hv1
          exact eq_top_of_e2_mem F γ (by
            simpa [hc0] using I.smul_mem (-v.coords 0)⁻¹ hv1)
        · push Not at hc0
          have hc1 : v.coords 1 ≠ 0 := fun hc1 ↦ hv0 <| by
            ext i; fin_cases i <;> simp [hc0, hc1, hc2]
          have hv_eq : v = v.coords 1 • e2 F γ := by
            ext i; fin_cases i <;> simp [hc0, hc2]
          rw [hv_eq] at hvI
          have hmem := I.smul_mem (v.coords 1)⁻¹ hvI
          rw [inv_smul_smul₀ hc1] at hmem
          exact eq_top_of_e2_mem F γ hmem
  non_abelian hAb := by
    have h0 : ⁅e1 F γ, e2 F γ⁆ = 0 := hAb.trivial _ _
    rw [lie_e1_e2] at h0
    have h1 : (1 : F) = 0 := by simpa using congrFun (congrArg L1.coords h0) 1
    exact one_ne_zero h1

/-- `L₁(γ)` is not solvable over any field `F`. -/
theorem not_isSolvable : ¬ LieAlgebra.IsSolvable (L1 F γ) := by
  intro hsol
  have htop : (⊤ : LieIdeal F (L1 F γ)) = ⊥ :=
    _root_.LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable (R := F) (L := L1 F γ) ⊤
  have hmem : e1 F γ ∈ (⊥ : LieIdeal F (L1 F γ)) := htop ▸ trivial
  have h0 : e1 F γ = 0 := (LieSubmodule.mem_bot _).mp hmem
  exact one_ne_zero (by simpa using congrFun (congrArg L1.coords h0) 0 : (1 : F) = 0)

/-- Every abelian Lie ideal of `L₁(γ)` has dimension zero (`β(L₁(γ)) = 0`). -/
theorem beta_eq_zero : LieAlgebra.beta F (L1 F γ) = 0 := by
  obtain ⟨I, hI, hfin⟩ := exists_lieIdeal_finrank_eq_beta F (L := L1 F γ)
  have hbot : I = ⊥ :=
    (_root_.LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F (L1 F γ)).mp inferInstance I hI
  rw [← hfin, hbot]
  exact finrank_bot F (L1 F γ)

/-- The maximal dimension of an abelian Lie subalgebra of `L₁(γ)` is `1` (`α(L₁(γ)) = 1`). -/
theorem alpha_eq_one : LieAlgebra.alpha F (L1 F γ) = 1 := by
  apply le_antisymm
  · obtain ⟨A, hA, hfin⟩ := exists_lieSubalgebra_finrank_eq_alpha F (L := L1 F γ)
    rw [← hfin]
    by_contra! hgt
    have hge2 : 2 ≤ Module.finrank F A := hgt
    by_cases he2 : e2 F γ ∈ A
    · let S : Submodule F (L1 F γ) := F ∙ e2 F γ
      have hSdim : Module.finrank F S ≤ 1 := finrank_span_singleton (by
        intro h; exact one_ne_zero (by simpa using congrFun (congrArg L1.coords h) 1 : (1 : F) = 0))
        |>.le
      have hnot : ¬ A.toSubmodule ≤ S := fun hle ↦ by
        have := Submodule.finrank_mono hle
        change Module.finrank F A ≤ Module.finrank F S at this
        omega
      obtain ⟨x, hxA, hxS⟩ : ∃ x ∈ A, x ∉ S := by
        by_contra! hall; exact hnot hall
      have hbr : (⁅(⟨e2 F γ, he2⟩ : A), ⟨x, hxA⟩⁆ : A) = 0 := hA.trivial _ _
      have hbr' : ⁅e2 F γ, x⁆ = 0 := congrArg Subtype.val hbr
      have hx2 : x.coords 2 = 0 := by
        simpa using congrFun (congrArg L1.coords hbr') 0
      have hx0 : x.coords 0 = 0 := by
        simpa using congrFun (congrArg L1.coords hbr') 1
      apply hxS
      have hxeq : x = x.coords 1 • e2 F γ := by
        ext i; fin_cases i <;> simp [hx0, hx2]
      rw [hxeq]
      exact Submodule.mem_span_singleton.mpr ⟨x.coords 1, rfl⟩
    · let proj : A →ₗ[F] (Fin 2 → F) :=
        { toFun := fun u ↦ ![u.1.coords 0, u.1.coords 2]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun r u ↦ by ext i; fin_cases i <;> rfl }
      have hinj : Function.Injective proj := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro u hu
        have hu0 : u.1.coords 0 = 0 := congrFun hu 0
        have hu2 : u.1.coords 2 = 0 := congrFun hu 1
        by_contra hu_ne
        have hu1 : u.1.coords 1 ≠ 0 := fun hu1 ↦ hu_ne <| Subtype.ext <| by
          ext i; fin_cases i <;> simp [hu0, hu1, hu2]
        have hu_eq : u.1 = u.1.coords 1 • e2 F γ := by
          ext i; fin_cases i <;> simp [hu0, hu2]
        let c : F := u.1.coords 1
        have hmem : c⁻¹ • u.1 ∈ A := A.smul_mem c⁻¹ u.2
        have hmem' : c⁻¹ • (c • e2 F γ) ∈ A := hu_eq ▸ hmem
        rw [inv_smul_smul₀ hu1] at hmem'
        exact he2 hmem'
      have hle2 : Module.finrank F A ≤ 2 := by
        simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj
      have heq2 : Module.finrank F A = 2 := le_antisymm hle2 hge2
      have hsurj : Function.Surjective proj :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [heq2, Module.finrank_fin_fun])).mp hinj
      obtain ⟨u, hu⟩ := hsurj ![1, 0]
      obtain ⟨v, hv⟩ := hsurj ![0, 1]
      have hu0 : u.1.coords 0 = 1 := congrFun hu 0
      have hu2 : u.1.coords 2 = 0 := congrFun hu 1
      have hv0 : v.1.coords 0 = 0 := congrFun hv 0
      have hv2 : v.1.coords 2 = 1 := congrFun hv 1
      have hbr : ⁅u.1, v.1⁆ = 0 := congrArg Subtype.val (hA.trivial u v)
      have hc2 : ⁅u.1, v.1⁆.coords 2 = 0 := congrFun (congrArg L1.coords hbr) 2
      simp [hu0, hu2, hv0, hv2] at hc2
  · let A0 : LieSubalgebra F (L1 F γ) :=
      { toSubmodule := F ∙ e1 F γ
        lie_mem' := fun {x y} hx hy ↦ by
          rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
          rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
          simp }
    have hAb : _root_.IsLieAbelian A0 := ⟨fun x y ↦ Subtype.ext <| by
      rcases Submodule.mem_span_singleton.mp x.2 with ⟨a, ha⟩
      rcases Submodule.mem_span_singleton.mp y.2 with ⟨b, hb⟩
      change ⁅x.1, y.1⁆ = 0
      rw [← ha, ← hb]
      simp⟩
    have he1_ne : e1 F γ ≠ 0 :=
      fun h ↦ one_ne_zero (by simpa using congrFun (congrArg L1.coords h) 0 : (1 : F) = 0)
    have hdim : Module.finrank F A0 = 1 := finrank_span_singleton he1_ne
    exact hdim ▸ finrank_le_alpha F A0 hAb

end Field

/-- When `2 ≠ 0` in `F`, `L₁(γ)` is isomorphic as a Lie algebra to `L₁(0)` via the basis
`E₁ = e₁`, `E₂ = e₂`, `E₃ = -(γ / 2) e₂ + e₃`. -/
noncomputable def equivZero {F : Type*} [Field F] (γ : F) (hchar : (2 : F) ≠ 0) :
    L1 F γ ≃ₗ⁅F⁆ L1 F 0 where
  toFun x := ⟨![x.coords 0, x.coords 1 + (γ / 2) * x.coords 2, x.coords 2]⟩
  invFun y := ⟨![y.coords 0, y.coords 1 - (γ / 2) * y.coords 2, y.coords 2]⟩
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' r x := by ext i; fin_cases i <;> simp; ring
  map_lie' {x y} := by
    ext i; fin_cases i <;> simp <;> field_simp [hchar] <;> ring

@[simp] lemma equivZero_coords {F : Type*} [Field F] (γ : F) (hchar : (2 : F) ≠ 0) (x : L1 F γ) :
    (equivZero γ hchar x).coords =
      ![x.coords 0, x.coords 1 + (γ / 2) * x.coords 2, x.coords 2] := rfl
@[simp] lemma equivZero_symm_coords {F : Type*} [Field F] (γ : F) (hchar : (2 : F) ≠ 0)
    (y : L1 F 0) :
    ((equivZero γ hchar).symm y).coords =
      ![y.coords 0, y.coords 1 - (γ / 2) * y.coords 2, y.coords 2] := rfl

/-- The `2 × 2` traceless matrix corresponding to an element of `L₁(0)`. -/
def sl2Mat {F : Type*} [Field F] (x : L1 F 0) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => x.coords 0 / 2
    | 0, 1 => x.coords 1
    | 1, 0 => x.coords 2 / 2
    | 1, 1 => -(x.coords 0 / 2)

lemma sl2Mat_mem {F : Type*} [Field F] (x : L1 F 0) :
    sl2Mat x ∈ LieAlgebra.SpecialLinear.sl (Fin 2) F := by
  change Matrix.trace (sl2Mat x) = 0
  simp [Matrix.trace, Fin.sum_univ_two, sl2Mat]

/-- When `2 ≠ 0` in `F`, `L₁(0)` is isomorphic as a Lie algebra to `𝔰𝔩₂(F)`. -/
noncomputable def zeroEquivSl2 {F : Type*} [Field F] (hchar : (2 : F) ≠ 0) :
    L1 F 0 ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.sl (Fin 2) F where
  toFun x := ⟨sl2Mat x, sl2Mat_mem x⟩
  invFun A := ⟨![2 * A.1 0 0, A.1 0 1, 2 * A.1 1 0]⟩
  left_inv x := by
    ext i
    fin_cases i <;> simp [sl2Mat] <;> field_simp [hchar]
  right_inv A := by
    have htr : A.1 0 0 + A.1 1 1 = 0 := by
      have := A.2
      change Matrix.trace A.1 = 0 at this
      simpa [Matrix.trace, Fin.sum_univ_two] using this
    have h11 : A.1 1 1 = -A.1 0 0 := eq_neg_of_add_eq_zero_right htr
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> change sl2Mat _ _ _ = A.1 _ _ <;>
      simp [sl2Mat, h11] <;> field_simp [hchar]
  map_add' x y := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2Mat] <;> ring
  map_smul' r x := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2Mat] <;> ring
  map_lie' {x y} := by
    apply Subtype.ext
    rw [LieAlgebra.SpecialLinear.sl_bracket]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hchar] <;> ring

/-- When `2 ≠ 0` in `F`, `L₁(γ)` is isomorphic as a Lie algebra to `𝔰𝔩₂(F)`. -/
noncomputable def equivSl2 {F : Type*} [Field F] (γ : F) (hchar : (2 : F) ≠ 0) :
    L1 F γ ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.sl (Fin 2) F :=
  (equivZero γ hchar).trans (zeroEquivSl2 hchar)

end L1

/-- The dimension of `L₁(γ)` over `F` is `3`. -/
@[simp]
theorem finrank_L1 (F : Type*) [Field F] (γ : F) : Module.finrank F (L1 F γ) = 3 :=
  (L1.toLinearEquiv F γ).finrank_eq.trans (Module.finrank_fin_fun F)

/-- Direct sum `L₁(γ) ⊕ F^k` of `L₁(γ)` with a `k`-dimensional abelian Lie algebra. -/
abbrev L1Prod (R : Type*) (γ : R) (k : ℕ) : Type _ := L1 R γ × AbelianLie R k

/-- The dimension of `L₁(γ) ⊕ F^k` over `F` is `3 + k`. -/
theorem finrank_L1Prod (F : Type*) [Field F] (γ : F) (k : ℕ) :
    Module.finrank F (L1Prod F γ k) = 3 + k := by
  rw [Module.finrank_prod, finrank_L1, finrank_abelianLie]

end LieAlgebra

namespace PoissonAlgebra

section ProdPoisson

variable {R P Q : Type*} [CommRing R]
variable [NonUnitalCommRing P] [Module R P]
variable [NonUnitalCommRing Q] [Module R Q]

/-- Componentwise bilinear bracket on a Cartesian product `P × Q`. -/
def prodBracket (B₁ : P →ₗ[R] P →ₗ[R] P) (B₂ : Q →ₗ[R] Q →ₗ[R] Q) :
    (P × Q) →ₗ[R] (P × Q) →ₗ[R] (P × Q) where
  toFun u :=
    { toFun := fun v ↦ (B₁ u.1 v.1, B₂ u.2 v.2)
      map_add' := fun v w ↦ Prod.ext (map_add (B₁ u.1) v.1 w.1) (map_add (B₂ u.2) v.2 w.2)
      map_smul' := fun r v ↦ Prod.ext (map_smul (B₁ u.1) r v.1) (map_smul (B₂ u.2) r v.2) }
  map_add' u v := LinearMap.ext fun w ↦ Prod.ext (by simp) (by simp)
  map_smul' r u := LinearMap.ext fun w ↦ Prod.ext (by simp) (by simp)

@[simp]
lemma prodBracket_apply (B₁ : P →ₗ[R] P →ₗ[R] P) (B₂ : Q →ₗ[R] Q →ₗ[R] Q) (u v : P × Q) :
    prodBracket B₁ B₂ u v = (B₁ u.1 v.1, B₂ u.2 v.2) := rfl

/-- The componentwise bracket of two Poisson brackets on `P × Q` is a Poisson bracket. -/
theorem isPoissonBracket_prodBracket {B₁ : P →ₗ[R] P →ₗ[R] P} {B₂ : Q →ₗ[R] Q →ₗ[R] Q}
    (hB₁ : IsPoissonBracket B₁) (hB₂ : IsPoissonBracket B₂) :
    IsPoissonBracket (prodBracket B₁ B₂) :=
  ⟨fun u ↦ Prod.ext (hB₁.apply_self u.1) (hB₂.apply_self u.2),
    fun u v w ↦ Prod.ext (hB₁.jacobi u.1 v.1 w.1) (hB₂.jacobi u.2 v.2 w.2),
    fun u v w ↦ Prod.ext (hB₁.leibniz_left u.1 v.1 w.1) (hB₂.leibniz_left u.2 v.2 w.2)⟩

end ProdPoisson

/-- The `k`-dimensional zero Poisson algebra `R^k` with identically zero associative multiplication
and zero Poisson bracket. -/
@[ext]
structure ZeroPoisson (R : Type*) (k : ℕ) where
  /-- Coordinate representation in `Fin k → R`. -/
  coords : Fin k → R

namespace ZeroPoisson

section CommRing

variable {R : Type*} [CommRing R] {k : ℕ}

instance : Zero (ZeroPoisson R k) := ⟨⟨0⟩⟩
instance : Add (ZeroPoisson R k) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance : Neg (ZeroPoisson R k) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance : Sub (ZeroPoisson R k) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance : Mul (ZeroPoisson R k) := ⟨fun _ _ ↦ 0⟩
instance : SMul ℕ (ZeroPoisson R k) := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance : SMul ℤ (ZeroPoisson R k) := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance : SMul R (ZeroPoisson R k) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

@[simp] lemma zero_coords : (0 : ZeroPoisson R k).coords = 0 := rfl
@[simp] lemma add_coords (x y : ZeroPoisson R k) : (x + y).coords = x.coords + y.coords := rfl
@[simp] lemma neg_coords (x : ZeroPoisson R k) : (-x).coords = -x.coords := rfl
@[simp] lemma sub_coords (x y : ZeroPoisson R k) : (x - y).coords = x.coords - y.coords := rfl
@[simp] lemma mul_eq_zero (x y : ZeroPoisson R k) : x * y = 0 := rfl
@[simp] lemma smul_coords (r : R) (x : ZeroPoisson R k) : (r • x).coords = r • x.coords := rfl

/-- Additive group structure on `ZeroPoisson R k`. -/
instance : AddCommGroup (ZeroPoisson R k) :=
  Function.Injective.addCommGroup ZeroPoisson.coords (fun _ _ ↦ ZeroPoisson.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Trivial `NonUnitalCommRing` structure on `ZeroPoisson R k`. -/
instance : NonUnitalCommRing (ZeroPoisson R k) :=
  { (inferInstance : AddCommGroup (ZeroPoisson R k)) with
    mul := (· * ·)
    left_distrib := fun _ _ _ ↦ by simp
    right_distrib := fun _ _ _ ↦ by simp
    zero_mul := fun _ ↦ rfl
    mul_zero := fun _ ↦ rfl
    mul_assoc := fun _ _ _ ↦ rfl
    mul_comm := fun _ _ ↦ rfl }

/-- `R`-module structure on `ZeroPoisson R k`. -/
instance : Module R (ZeroPoisson R k) :=
  Function.Injective.module R
    { toFun := ZeroPoisson.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ ZeroPoisson.ext) (fun _ _ ↦ rfl)

/-- Scalar-tower compatibility on `ZeroPoisson R k`. -/
instance : IsScalarTower R (ZeroPoisson R k) (ZeroPoisson R k) where
  smul_assoc _ _ _ := by simp

end CommRing

/-- Canonical `R`-linear equivalence between `ZeroPoisson R k` and `Fin k → R`. -/
def toLinearEquiv (R : Type*) [CommRing R] (k : ℕ) : ZeroPoisson R k ≃ₗ[R] (Fin k → R) where
  toFun := ZeroPoisson.coords; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := ZeroPoisson.mk; left_inv _ := rfl; right_inv _ := rfl

/-- Standard coordinate basis of `ZeroPoisson R k`. -/
noncomputable def basis (R : Type*) [CommRing R] (k : ℕ) :
    Module.Basis (Fin k) R (ZeroPoisson R k) :=
  Module.Basis.ofEquivFun (toLinearEquiv R k)

section LinearEquivLemmas
variable {R : Type*} [CommRing R] {k : ℕ}
@[simp] lemma toLinearEquiv_apply (x : ZeroPoisson R k) : toLinearEquiv R k x = x.coords := rfl
@[simp] lemma toLinearEquiv_symm_apply (f : Fin k → R) : (toLinearEquiv R k).symm f = ⟨f⟩ := rfl
end LinearEquivLemmas

section Field
variable (F : Type*) [Field F] (k : ℕ)
/-- `ZeroPoisson F k` is finite-dimensional over `F`. -/
instance : FiniteDimensional F (ZeroPoisson F k) :=
  (toLinearEquiv F k).symm.finiteDimensional
end Field
end ZeroPoisson

/-- The dimension of `ZeroPoisson F k` over `F` is `k`. -/
@[simp]
theorem finrank_zeroPoisson (F : Type*) [Field F] (k : ℕ) :
    Module.finrank F (ZeroPoisson F k) = k :=
  (ZeroPoisson.toLinearEquiv F k).finrank_eq.trans (Module.finrank_fin_fun F)

/-- The 4-dimensional non-unital Poisson algebra `𝔭₄(γ)` over `R` with basis `(e₁, e₂, e₃, e₄)`,
associative multiplication `e₁ * e₁ = e₂ * e₃ = e₄`, `e₃ * e₃ = γ • e₄`, and Lie bracket
`[e₁, e₂] = e₂`, `[e₁, e₃] = γ • e₂ - e₃`, `[e₂, e₃] = e₁`. -/
@[ext]
structure P4 (R : Type*) (γ : R) where
  /-- Coordinate vector in `Fin 4 → R` with respect to `(e₁, e₂, e₃, e₄)`. -/
  coords : Fin 4 → R

namespace P4

section CommRing

variable {R : Type*} [CommRing R] {γ : R}

instance : Zero (P4 R γ) := ⟨⟨0⟩⟩
instance : Add (P4 R γ) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance : Neg (P4 R γ) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance : Sub (P4 R γ) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance : SMul ℕ (P4 R γ) := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance : SMul ℤ (P4 R γ) := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance : SMul R (P4 R γ) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

/-- Coordinate associative multiplication on `𝔭₄(γ)`. -/
def mulCoords (γ : R) (u v : Fin 4 → R) : Fin 4 → R
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => u 0 * v 0 + u 1 * v 2 + u 2 * v 1 + γ * (u 2 * v 2)

@[simp] lemma mulCoords_zero (γ : R) (u v : Fin 4 → R) : mulCoords γ u v 0 = 0 := rfl
@[simp] lemma mulCoords_one (γ : R) (u v : Fin 4 → R) : mulCoords γ u v 1 = 0 := rfl
@[simp] lemma mulCoords_two (γ : R) (u v : Fin 4 → R) : mulCoords γ u v 2 = 0 := rfl
@[simp] lemma mulCoords_three (γ : R) (u v : Fin 4 → R) :
    mulCoords γ u v 3 = u 0 * v 0 + u 1 * v 2 + u 2 * v 1 + γ * (u 2 * v 2) := rfl

instance : Mul (P4 R γ) := ⟨fun x y ↦ ⟨mulCoords γ x.coords y.coords⟩⟩

@[simp] lemma zero_coords : (0 : P4 R γ).coords = 0 := rfl
@[simp] lemma add_coords (x y : P4 R γ) : (x + y).coords = x.coords + y.coords := rfl
@[simp] lemma neg_coords (x : P4 R γ) : (-x).coords = -x.coords := rfl
@[simp] lemma sub_coords (x y : P4 R γ) : (x - y).coords = x.coords - y.coords := rfl
@[simp] lemma smul_coords (r : R) (x : P4 R γ) : (r • x).coords = r • x.coords := rfl
@[simp] lemma mul_coords (x y : P4 R γ) :
    (x * y).coords = mulCoords γ x.coords y.coords := rfl

/-- Additive group structure on `P4 R γ`. -/
instance : AddCommGroup (P4 R γ) :=
  Function.Injective.addCommGroup P4.coords (fun _ _ ↦ P4.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `NonUnitalCommRing` structure on `P4 R γ`. -/
instance : NonUnitalCommRing (P4 R γ) :=
  { (inferInstance : AddCommGroup (P4 R γ)) with
    mul := (· * ·)
    left_distrib := fun x y z ↦ by ext i; fin_cases i <;> simp; ring
    right_distrib := fun x y z ↦ by ext i; fin_cases i <;> simp; ring
    zero_mul := fun x ↦ by ext i; fin_cases i <;> simp
    mul_zero := fun x ↦ by ext i; fin_cases i <;> simp
    mul_assoc := fun x y z ↦ by ext i; fin_cases i <;> simp
    mul_comm := fun x y ↦ by ext i; fin_cases i <;> simp; ring }

/-- `R`-module structure on `P4 R γ`. -/
instance : Module R (P4 R γ) :=
  Function.Injective.module R
    { toFun := P4.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ P4.ext) (fun _ _ ↦ rfl)

/-- Scalar-tower compatibility on `P4 R γ`. -/
instance : IsScalarTower R (P4 R γ) (P4 R γ) where
  smul_assoc r x y := by ext i; fin_cases i <;> simp; ring

/-- Coordinate Lie bracket on `𝔭₄(γ)`. -/
def bracketCoords (γ : R) (u v : Fin 4 → R) : Fin 4 → R
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => (u 0 * v 1 - u 1 * v 0) + γ * (u 0 * v 2 - u 2 * v 0)
  | 2 => -(u 0 * v 2 - u 2 * v 0)
  | 3 => 0

@[simp] lemma bracketCoords_zero (γ : R) (u v : Fin 4 → R) :
    bracketCoords γ u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma bracketCoords_one (γ : R) (u v : Fin 4 → R) :
    bracketCoords γ u v 1 = (u 0 * v 1 - u 1 * v 0) + γ * (u 0 * v 2 - u 2 * v 0) := rfl
@[simp] lemma bracketCoords_two (γ : R) (u v : Fin 4 → R) :
    bracketCoords γ u v 2 = -(u 0 * v 2 - u 2 * v 0) := rfl
@[simp] lemma bracketCoords_three (γ : R) (u v : Fin 4 → R) :
    bracketCoords γ u v 3 = 0 := rfl

end CommRing

/-- Canonical `R`-linear equivalence between `P4 R γ` and `Fin 4 → R`. -/
def toLinearEquiv (R : Type*) [CommRing R] (γ : R) : P4 R γ ≃ₗ[R] (Fin 4 → R) where
  toFun := P4.coords; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := P4.mk; left_inv _ := rfl; right_inv _ := rfl

/-- Standard coordinate basis `(e₁, e₂, e₃, e₄)` of `P4 R γ`. -/
noncomputable def basis (R : Type*) [CommRing R] (γ : R) : Module.Basis (Fin 4) R (P4 R γ) :=
  Module.Basis.ofEquivFun (toLinearEquiv R γ)

/-- First basis element `e₁` of `𝔭₄(γ)`. -/
def e1 (R : Type*) [CommRing R] (γ : R) : P4 R γ := ⟨![1, 0, 0, 0]⟩
/-- Second basis element `e₂` of `𝔭₄(γ)`. -/
def e2 (R : Type*) [CommRing R] (γ : R) : P4 R γ := ⟨![0, 1, 0, 0]⟩
/-- Third basis element `e₃` of `𝔭₄(γ)`. -/
def e3 (R : Type*) [CommRing R] (γ : R) : P4 R γ := ⟨![0, 0, 1, 0]⟩
/-- Fourth basis element `e₄` of `𝔭₄(γ)`. -/
def e4 (R : Type*) [CommRing R] (γ : R) : P4 R γ := ⟨![0, 0, 0, 1]⟩

section BasisLemmas
variable {R : Type*} [CommRing R] {γ : R}
@[simp] lemma toLinearEquiv_apply (x : P4 R γ) : toLinearEquiv R γ x = x.coords := rfl
@[simp] lemma toLinearEquiv_symm_apply (f : Fin 4 → R) : (toLinearEquiv R γ).symm f = ⟨f⟩ := rfl
@[simp] lemma e1_coords : (e1 R γ).coords = ![1, 0, 0, 0] := rfl
@[simp] lemma e2_coords : (e2 R γ).coords = ![0, 1, 0, 0] := rfl
@[simp] lemma e3_coords : (e3 R γ).coords = ![0, 0, 1, 0] := rfl
@[simp] lemma e4_coords : (e4 R γ).coords = ![0, 0, 0, 1] := rfl
lemma coords_eq_sum (x : P4 R γ) :
    x = x.coords 0 • e1 R γ + x.coords 1 • e2 R γ +
      x.coords 2 • e3 R γ + x.coords 3 • e4 R γ := by
  ext i; fin_cases i <;> simp
@[simp] lemma mul_e1_e1 : e1 R γ * e1 R γ = e4 R γ := by ext i; fin_cases i <;> simp
@[simp] lemma mul_e1_e2 : e1 R γ * e2 R γ = 0 := by ext i; fin_cases i <;> simp
@[simp] lemma mul_e1_e3 : e1 R γ * e3 R γ = 0 := by ext i; fin_cases i <;> simp
@[simp] lemma mul_e2_e1 : e2 R γ * e1 R γ = 0 := by ext i; fin_cases i <;> simp
@[simp] lemma mul_e2_e2 : e2 R γ * e2 R γ = 0 := by ext i; fin_cases i <;> simp
@[simp] lemma mul_e2_e3 : e2 R γ * e3 R γ = e4 R γ := by ext i; fin_cases i <;> simp
@[simp] lemma mul_e3_e1 : e3 R γ * e1 R γ = 0 := by ext i; fin_cases i <;> simp
@[simp] lemma mul_e3_e2 : e3 R γ * e2 R γ = e4 R γ := by ext i; fin_cases i <;> simp
@[simp] lemma mul_e3_e3 : e3 R γ * e3 R γ = γ • e4 R γ := by ext i; fin_cases i <;> simp
@[simp] lemma mul_e4_left (x : P4 R γ) : e4 R γ * x = 0 := by ext i; fin_cases i <;> simp
@[simp] lemma mul_e4_right (x : P4 R γ) : x * e4 R γ = 0 := by ext i; fin_cases i <;> simp
end BasisLemmas

section Field
variable (F : Type*) [Field F] (γ : F)
/-- `P4 F γ` is finite-dimensional over `F`. -/
instance : FiniteDimensional F (P4 F γ) :=
  (toLinearEquiv F γ).symm.finiteDimensional
end Field
end P4

/-- The Poisson bracket on `𝔭₄(γ)` extending `L₁(γ)` on `span(e₁, e₂, e₃)` with `e₄` central. -/
def P4Bracket (R : Type*) [CommRing R] (γ : R) : P4 R γ →ₗ[R] P4 R γ →ₗ[R] P4 R γ where
  toFun x :=
    { toFun := fun y ↦ ⟨P4.bracketCoords γ x.coords y.coords⟩
      map_add' := fun y z ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' x y := LinearMap.ext fun z ↦ by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := LinearMap.ext fun z ↦ by ext i; fin_cases i <;> simp <;> ring

@[simp] lemma P4Bracket_coords {R : Type*} [CommRing R] (γ : R) (x y : P4 R γ) :
    (P4Bracket R γ x y).coords = P4.bracketCoords γ x.coords y.coords := rfl
@[simp] lemma P4Bracket_self {R : Type*} [CommRing R] (γ : R) (x : P4 R γ) :
    P4Bracket R γ x x = 0 := by ext i; fin_cases i <;> simp <;> ring
@[simp] lemma P4Bracket_e1_e2 {R : Type*} [CommRing R] (γ : R) :
    P4Bracket R γ (P4.e1 R γ) (P4.e2 R γ) = P4.e2 R γ := by ext i; fin_cases i <;> simp
@[simp] lemma P4Bracket_e1_e3 {R : Type*} [CommRing R] (γ : R) :
    P4Bracket R γ (P4.e1 R γ) (P4.e3 R γ) = γ • P4.e2 R γ - P4.e3 R γ := by
  ext i; fin_cases i <;> simp
@[simp] lemma P4Bracket_e2_e1 {R : Type*} [CommRing R] (γ : R) :
    P4Bracket R γ (P4.e2 R γ) (P4.e1 R γ) = -P4.e2 R γ := by ext i; fin_cases i <;> simp
@[simp] lemma P4Bracket_e2_e3 {R : Type*} [CommRing R] (γ : R) :
    P4Bracket R γ (P4.e2 R γ) (P4.e3 R γ) = P4.e1 R γ := by ext i; fin_cases i <;> simp
@[simp] lemma P4Bracket_e3_e1 {R : Type*} [CommRing R] (γ : R) :
    P4Bracket R γ (P4.e3 R γ) (P4.e1 R γ) = -(γ • P4.e2 R γ) + P4.e3 R γ := by
  ext i; fin_cases i <;> simp
@[simp] lemma P4Bracket_e3_e2 {R : Type*} [CommRing R] (γ : R) :
    P4Bracket R γ (P4.e3 R γ) (P4.e2 R γ) = -P4.e1 R γ := by ext i; fin_cases i <;> simp
@[simp] lemma P4Bracket_e4_left {R : Type*} [CommRing R] (γ : R) (x : P4 R γ) :
    P4Bracket R γ (P4.e4 R γ) x = 0 := by ext i; fin_cases i <;> simp
@[simp] lemma P4Bracket_e4_right {R : Type*} [CommRing R] (γ : R) (x : P4 R γ) :
    P4Bracket R γ x (P4.e4 R γ) = 0 := by ext i; fin_cases i <;> simp

/-- The dimension of `𝔭₄(γ)` over `F` is `4`. -/
@[simp]
theorem finrank_P4 (F : Type*) [Field F] (γ : F) : Module.finrank F (P4 F γ) = 4 :=
  (P4.toLinearEquiv F γ).finrank_eq.trans (Module.finrank_fin_fun F)

/-- `P4Bracket R γ` is a genuine Poisson bracket on `P4 R γ`. -/
theorem isPoissonBracket_P4Bracket (R : Type*) [CommRing R] (γ : R) :
    IsPoissonBracket (P4Bracket R γ) := by
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · exact P4Bracket_self γ x
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp; ring

/-- `𝔭₄(γ)` is a non-trivial Poisson algebra over any nontrivial commutative ring `R`. -/
theorem isNonTrivial_P4Bracket (R : Type*) [CommRing R] [Nontrivial R] (γ : R) :
    IsNonTrivial (P4Bracket R γ) := by
  refine ⟨⟨P4.e1 R γ, P4.e1 R γ, ?_⟩, ?_⟩
  · rw [P4.mul_e1_e1]
    intro h
    exact one_ne_zero (by simpa using congrFun (congrArg P4.coords h) 3 : (1 : R) = 0)
  · intro h
    have h0 : P4Bracket R γ (P4.e1 R γ) (P4.e2 R γ) = 0 := by simp [h]
    rw [P4Bracket_e1_e2] at h0
    exact one_ne_zero (by simpa using congrFun (congrArg P4.coords h0) 1 : (1 : R) = 0)

namespace P4

/-- When `2 ≠ 0` in `F`, `𝔭₄(γ)` is isomorphic as a Poisson algebra to `𝔭₄(0)` via
`E₁ = e₁`, `E₂ = e₂`, `E₃ = -(γ / 2) e₂ + e₃`, `E₄ = e₄`. -/
noncomputable def equivZero {F : Type*} [Field F] (γ : F) (hchar : (2 : F) ≠ 0) :
    PoissonEquiv F (P4Bracket F γ) (P4Bracket F 0) where
  toFun x := ⟨![x.coords 0, x.coords 1 + (γ / 2) * x.coords 2, x.coords 2, x.coords 3]⟩
  invFun y := ⟨![y.coords 0, y.coords 1 - (γ / 2) * y.coords 2, y.coords 2, y.coords 3]⟩
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' r x := by ext i; fin_cases i <;> simp; ring
  map_mul' x y := by
    ext i; fin_cases i <;> simp
    field_simp [hchar]; ring
  map_bracket' x y := by
    ext i; fin_cases i <;> simp <;> field_simp [hchar] <;> ring

@[simp] lemma equivZero_coords {F : Type*} [Field F] (γ : F) (hchar : (2 : F) ≠ 0) (x : P4 F γ) :
    (equivZero γ hchar x).coords =
      ![x.coords 0, x.coords 1 + (γ / 2) * x.coords 2, x.coords 2, x.coords 3] := rfl
@[simp] lemma equivZero_symm_coords {F : Type*} [Field F] (γ : F) (hchar : (2 : F) ≠ 0)
    (y : P4 F 0) :
    ((equivZero γ hchar).symm y).coords =
      ![y.coords 0, y.coords 1 - (γ / 2) * y.coords 2, y.coords 2, y.coords 3] := rfl

/-- Lie algebra isomorphism `(𝔭₄(γ))_L ≃ₗ⁅R⁆ L₁(γ) × F`. -/
def lieAlgEquiv (R : Type*) [CommRing R] (γ : R) :
    (isPoissonBracket_P4Bracket R γ).LieAlg ≃ₗ⁅R⁆
      LieAlgebra.L1 R γ × LieAlgebra.AbelianLie R 1 where
  toFun x := (⟨![x.val.coords 0, x.val.coords 1, x.val.coords 2]⟩, ⟨![x.val.coords 3]⟩)
  invFun p := ⟨⟨![p.1.coords 0, p.1.coords 1, p.1.coords 2, p.2.coords 0]⟩⟩
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i; rfl)
  map_add' x y := Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i; rfl)
  map_smul' r x := Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i; rfl)
  map_lie' {x y} := Prod.ext
    (by ext i; fin_cases i <;> simp)
    (by ext i; fin_cases i; rfl)

end P4

/-- Scalar-tower compatibility on a product `P × Q` of `R`-algebras. -/
scoped instance instIsScalarTowerProd {R P Q : Type*} [CommRing R]
    [NonUnitalCommRing P] [Module R P] [IsScalarTower R P P]
    [NonUnitalCommRing Q] [Module R Q] [IsScalarTower R Q Q] :
    IsScalarTower R (P × Q) (P × Q) where
  smul_assoc r x y := Prod.ext (smul_mul_assoc r x.1 y.1) (smul_mul_assoc r x.2 y.2)

/-- The `(4 + m)`-dimensional Poisson algebra `𝔭ₙ(γ) = 𝔭₄(γ) ⊕ F^m` (where `m = n - 4`). -/
abbrev Pn (R : Type*) (γ : R) (m : ℕ) : Type _ := P4 R γ × ZeroPoisson R m

/-- The Poisson bracket on `Pn R γ m = P4 R γ × ZeroPoisson R m`. -/
def PnBracket (R : Type*) [CommRing R] (γ : R) (m : ℕ) :
    Pn R γ m →ₗ[R] Pn R γ m →ₗ[R] Pn R γ m :=
  prodBracket (P4Bracket R γ) 0

lemma PnBracket_def (R : Type*) [CommRing R] (γ : R) (m : ℕ) :
    PnBracket R γ m = prodBracket (P4Bracket R γ) 0 := rfl
@[simp] lemma PnBracket_apply {R : Type*} [CommRing R] (γ : R) (m : ℕ) (u v : Pn R γ m) :
    PnBracket R γ m u v = (P4Bracket R γ u.1 v.1, 0) := rfl

/-- `PnBracket R γ m` is a Poisson bracket on `Pn R γ m`. -/
theorem isPoissonBracket_PnBracket (R : Type*) [CommRing R] (γ : R) (m : ℕ) :
    IsPoissonBracket (PnBracket R γ m) :=
  isPoissonBracket_prodBracket (isPoissonBracket_P4Bracket R γ) isPoissonBracket_zero

/-- `Pn R γ m` is a non-trivial Poisson algebra over any nontrivial commutative ring `R`. -/
theorem isNonTrivial_PnBracket (R : Type*) [CommRing R] [Nontrivial R] (γ : R) (m : ℕ) :
    IsNonTrivial (PnBracket R γ m) := by
  refine ⟨⟨(P4.e1 R γ, 0), (P4.e1 R γ, 0), ?_⟩, ?_⟩
  · intro h
    have h1 : P4.e1 R γ * P4.e1 R γ = 0 := congrArg Prod.fst h
    rw [P4.mul_e1_e1] at h1
    exact one_ne_zero (by simpa using congrFun (congrArg P4.coords h1) 3 : (1 : R) = 0)
  · intro h
    have h0 : PnBracket R γ m (P4.e1 R γ, 0) (P4.e2 R γ, 0) = 0 := by simp [h]
    have h1 : P4Bracket R γ (P4.e1 R γ) (P4.e2 R γ) = 0 := congrArg Prod.fst h0
    rw [P4Bracket_e1_e2] at h1
    exact one_ne_zero (by simpa using congrFun (congrArg P4.coords h1) 1 : (1 : R) = 0)

/-- The dimension of `Pn F γ m` over `F` is `4 + m`. -/
theorem finrank_Pn (F : Type*) [Field F] (γ : F) (m : ℕ) :
    Module.finrank F (Pn F γ m) = 4 + m := by
  rw [Module.finrank_prod, finrank_P4, finrank_zeroPoisson]

namespace Pn

/-- When `2 ≠ 0` in `F`, `Pn F γ m` is isomorphic as a Poisson algebra to `Pn F 0 m`. -/
noncomputable def equivZero {F : Type*} [Field F] (γ : F) (m : ℕ) (hchar : (2 : F) ≠ 0) :
    PoissonEquiv F (PnBracket F γ m) (PnBracket F 0 m) where
  toLinearEquiv := (P4.equivZero γ hchar).toLinearEquiv.prodCongr (LinearEquiv.refl F _)
  map_mul' x y := Prod.ext ((P4.equivZero γ hchar).map_mul x.1 y.1) rfl
  map_bracket' x y := Prod.ext ((P4.equivZero γ hchar).map_bracket x.1 y.1) rfl

@[simp] lemma equivZero_apply {F : Type*} [Field F] (γ : F) (m : ℕ) (hchar : (2 : F) ≠ 0)
    (x : Pn F γ m) : equivZero γ m hchar x = (P4.equivZero γ hchar x.1, x.2) := rfl
@[simp] lemma equivZero_symm_apply {F : Type*} [Field F] (γ : F) (m : ℕ) (hchar : (2 : F) ≠ 0)
    (y : Pn F 0 m) : (equivZero γ m hchar).symm y = ((P4.equivZero γ hchar).symm y.1, y.2) := rfl

/-- Lie algebra isomorphism `(𝔭₄(γ) ⊕ F^m)_L ≃ₗ⁅R⁆ L₁(γ) ⊕ F^{m+1}`. -/
def lieAlgEquiv (R : Type*) [CommRing R] (γ : R) (m : ℕ) :
    (isPoissonBracket_PnBracket R γ m).LieAlg ≃ₗ⁅R⁆
      LieAlgebra.L1 R γ × LieAlgebra.AbelianLie R (m + 1) where
  toFun x :=
    (⟨![x.val.1.coords 0, x.val.1.coords 1, x.val.1.coords 2]⟩,
      ⟨Fin.cons (x.val.1.coords 3) x.val.2.coords⟩)
  invFun p :=
    ⟨(⟨![p.1.coords 0, p.1.coords 1, p.1.coords 2, p.2.coords 0]⟩,
      ⟨fun j ↦ p.2.coords j.succ⟩)⟩
  left_inv x := LiePart.ext <| Prod.ext
    (by ext i; fin_cases i <;> rfl)
    (by ext j; rfl)
  right_inv p := Prod.ext
    (by ext i; fin_cases i <;> rfl)
    (by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i)
  map_add' x y := Prod.ext
    (by ext i; fin_cases i <;> rfl)
    (by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i)
  map_smul' r x := Prod.ext
    (by ext i; fin_cases i <;> rfl)
    (by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i)
  map_lie' {x y} := Prod.ext
    (by ext i; fin_cases i <;> simp)
    (by
      ext i
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · change (P4Bracket R γ x.val.1 y.val.1).coords 3 = 0
        simp
      · rfl)

/-- `Pn F γ m` contains an abelian Poisson subalgebra `span(e₂, e₄) ⊕ F^m` of codimension two
(dimension `2 + m`). -/
theorem exists_isAbelian_codim_two (F : Type*) [Field F] (γ : F) (m : ℕ) :
    ∃ A : Submodule F (Pn F γ m),
      IsAbelian (PnBracket F γ m) A ∧ Module.finrank F A = 2 + m := by
  let A : Submodule F (Pn F γ m) :=
    { carrier := {u | u.1.coords 0 = 0 ∧ u.1.coords 2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' := fun r _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  refine ⟨A, ?_, ?_⟩
  · intro x hx y hy
    refine ⟨Prod.ext ?_ rfl, Prod.ext ?_ rfl⟩
    · ext i; fin_cases i <;> simp [hx.1, hx.2, hy.1, hy.2]
    · ext i; fin_cases i <;> simp [hx.1, hx.2, hy.1, hy.2]
  · let e : A ≃ₗ[F] (Fin 2 → F) × (Fin m → F) :=
      { toFun := fun u ↦ (![u.1.1.coords 1, u.1.1.coords 3], u.1.2.coords)
        invFun := fun q ↦ ⟨(⟨![0, q.1 0, 0, q.1 1]⟩, ⟨q.2⟩), rfl, rfl⟩
        left_inv := fun u ↦ Subtype.ext <| Prod.ext
          (by ext i; fin_cases i <;> simp [u.2.1, u.2.2])
          (by ext j; rfl)
        right_inv := fun q ↦ Prod.ext (by ext i; fin_cases i <;> rfl) (by ext j; rfl)
        map_add' := fun u v ↦ Prod.ext (by ext i; fin_cases i <;> rfl) (by ext j; rfl)
        map_smul' := fun r u ↦ Prod.ext (by ext i; fin_cases i <;> rfl) (by ext j; rfl) }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]

end Pn

end PoissonAlgebra

end Papers.arxiv_2405_05859
