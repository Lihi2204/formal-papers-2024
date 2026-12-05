module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers,
"Abelian Subalgebras and Ideals of Maximal Dimension in Poisson algebras", arXiv:2405.05859,
https://arxiv.org/abs/2405.05859 (Journal of Algebra, 2024,
https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2405_05859.CodimTwoSubalgebra
public import Papers.arxiv_2405_05859.ModelsQProd

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Codimension-Two Abelian Subalgebras: Non-Ideal Subalgebra Case and Algebraically Closed Theory

Classification of finite-dimensional non-unital Poisson algebras with a codimension-two abelian
subalgebra inside a non-Lie-ideal codimension-one subalgebra, algebraically closed classification
for `alpha = n - 2`, solvable corollary, and complex dichotomy, under standard Lean axioms.

## Source correspondence
- Section 3, Proposition `\label{acod2}`: `acod2_of_isAlgClosed`, `acod2_complex`.
- Section 4.2, Theorem `\label{lPACODIM2a}`: `codimTwo_of_codimOne_not_isLieIdeal`,
  `codimTwo_of_exists_codimOne_isSubalgebra` (and `_of_two_ne_zero` variants).
- Section 4.2, Theorem `\label{PACODIM2}` and solvable corollary: `codimTwo_algClosed`,
  `beta_add_two_eq_of_alpha_add_two_eq_of_lieIsSolvable`,
  `LieAlgebra.beta_add_two_eq_of_alpha_add_two_eq_of_isSolvable` (and subtracted forms).

## Formalization notes
- In Case (2) of Theorem `\label{lPACODIM2a}` (`arXiv:2405.05859`, Section 4.2) and Theorem
  `\label{PACODIM2}`, `[e_1, [y, e_j]] = -λ [y, e_j] ⇒ [y, e_j] = 0` uses `2 ≠ 0`; for `2 = 0`,
  `P_L ≃ 𝔮₄(I₂ + γ E₂₁, E₂₁) ⊕ F^{n-4}` (`β = n - 4`, `Papers/arxiv_2405_05859/README.md`).
-/

public section

namespace Papers.arxiv_2405_05859
namespace PoissonAlgebra
section Case2Helpers
private lemma exists_mem_add_smul {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {S T :
    Submodule F V} {v : V} (h : S ⊔ Submodule.span F {v} = T) {z : V} (hz : z ∈ T) : ∃ s ∈ S, ∃ c
    : F, z = s + c • v := by
  rcases Submodule.mem_sup.mp (h ▸ hz) with ⟨s, hs, wv, hwv, rfl⟩
  rcases Submodule.mem_span_singleton.mp hwv with ⟨c, rfl⟩; exact ⟨s, hs, c, rfl⟩
private lemma exists_mem_add_smul_top {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {S :
    Submodule F V} {v : V} (h : S ⊔ Submodule.span F {v} = ⊤) (z : V) : ∃ s ∈ S, ∃ c : F, z = s +
    c • v := exists_mem_add_smul h (Submodule.mem_top : z ∈ ⊤)
private lemma finrank_map_ker_add_one {F P : Type*} [Field F] [AddCommGroup P] [Module F P]
    {S : Submodule F P} [FiniteDimensional F S] (φ : S →ₗ[F] F) {v : S} (hv : φ v = 1) :
    Module.finrank F ((LinearMap.ker φ).map S.subtype) + 1 = Module.finrank F S := by
  have hrange : LinearMap.range φ = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦ ⟨r • v, by rw
    [map_smul, hv, smul_eq_mul, mul_one]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self] at hrn
  have heq := (Submodule.equivMapOfInjective S.subtype S.injective_subtype (LinearMap.ker
    φ)).symm.finrank_eq; omega
private lemma mem_of_mapsTo_of_isNilpotent {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {S : Submodule F V} (hcodim : Module.finrank F S + 1 = Module.finrank
    F V) {y : V} (hy : y ∉ S) {f : Module.End F V} (hMaps : ∀ b ∈ S, f b ∈ S) (hnil :
    _root_.IsNilpotent f) : f y ∈ S := by
  let c := codimOneCoord hcodim hy (f y); have hb₀ := sub_codimOneCoord_smul_mem hcodim hy (f y)
  have hpow : ∀ k : ℕ, (f ^ k) y - (c ^ k) • y ∈ S := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, one_apply_eq_self, pow_zero, one_smul, sub_self]; exact S.zero_mem
    | succ k ih =>
      have heq : (f ^ (k + 1)) y - (c ^ (k + 1)) • y = f ((f ^ k) y - (c ^ k) • y) + (c ^ k) • (f
        y - c • y) := by
        rw [pow_succ', mul_apply_eq_comp, map_sub, map_smul, smul_sub, smul_smul, ← pow_succ]
        abel
      rw [heq]; exact S.add_mem (hMaps _ ih) (S.smul_mem _ hb₀)
  obtain ⟨r, hr⟩ := hnil; have h := hpow r; rw [hr, LinearMap.zero_apply, zero_sub] at h
  have h0 := codimOneCoord_apply_mem hcodim hy (neg_neg ((c ^ r) • y) ▸ S.neg_mem h)
  rw [map_smul, codimOneCoord_self hcodim hy, smul_eq_mul, mul_one] at h0
  simpa only [c, eq_zero_of_pow_eq_zero h0, zero_smul, sub_zero] using hb₀
private lemma not_lieIsSolvable_of_L1_triple {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {E₁ E₂ E₃ : P} {γ : F} (hE₁_ne
    : E₁ ≠ 0) (h12 : B E₁ E₂ = E₂) (h13 : B E₁ E₃ = γ • E₂ - E₃) (h23 : B E₂ E₃ = E₁) : ¬
    LieAlgebra.IsSolvable hB.LieAlg := by
  intro hsol; obtain ⟨m, hm⟩ := (LieAlgebra.isSolvable_iff F hB.LieAlg).mp hsol
  have hmem : ∀ k : ℕ, (⟨E₁⟩ : hB.LieAlg) ∈ LieAlgebra.derivedSeries F hB.LieAlg k ∧ (⟨E₂⟩ :
    hB.LieAlg) ∈ LieAlgebra.derivedSeries F hB.LieAlg k ∧ (⟨E₃⟩ : hB.LieAlg) ∈
    LieAlgebra.derivedSeries F hB.LieAlg k := fun k ↦ by
    induction k with
    | zero =>
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
      exact ⟨trivial, trivial, trivial⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih; let D := LieAlgebra.derivedSeries F hB.LieAlg k
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      change _ ∈ ⁅D, D⁆ ∧ _ ∈ ⁅D, D⁆ ∧ _ ∈ ⁅D, D⁆
      have h2' : (⟨E₂⟩ : hB.LieAlg) ∈ ⁅D, D⁆ := (LiePart.ext h12 : (⁅(⟨E₁⟩ : hB.LieAlg), ⟨E₂⟩⁆ :
        hB.LieAlg) = ⟨E₂⟩) ▸ LieSubmodule.lie_mem_lie h1 h2
      have h1' : (⟨E₁⟩ : hB.LieAlg) ∈ ⁅D, D⁆ := (LiePart.ext h23 : (⁅(⟨E₂⟩ : hB.LieAlg), ⟨E₃⟩⁆ :
        hB.LieAlg) = ⟨E₁⟩) ▸ LieSubmodule.lie_mem_lie h2 h3
      have hsub := (⁅D, D⁆).sub_mem ((⁅D, D⁆).smul_mem γ h2') (LieSubmodule.lie_mem_lie h1 h3)
      have heq : γ • (⟨E₂⟩ : hB.LieAlg) - ⁅(⟨E₁⟩ : hB.LieAlg), ⟨E₃⟩⁆ = ⟨E₃⟩ := LiePart.ext (by
        change γ • E₂ - B E₁ E₃ = E₃; rw [h13]; abel)
      exact ⟨h1', h2', heq ▸ hsub⟩
  exact hE₁_ne (congrArg LiePart.val ((LieSubmodule.mem_bot _).mp (hm ▸ (hmem m).1)))
private lemma annihilator_beta_of_lieEquiv {F P M : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [FiniteDimensional F P] [LieRing M] [LieAlgebra F M]
    [FiniteDimensional F M] {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {Z : Submodule F P}
    {k : ℕ} (hdimZ : Module.finrank F Z = k) (hZ_ann : Z ≤ annihilator B) (eL : hB.LieAlg ≃ₗ⁅F⁆
    M) (hcentM : Module.finrank F (LieAlgebra.center F M) = k) (hbetaM : LieAlgebra.beta F M = k)
    : annihilator B = lieCenter B ∧ Module.finrank F (annihilator B) = k ∧ beta F B = k := by
  let eCent : LieAlgebra.center F hB.LieAlg ≃ₗ[F] LieAlgebra.center F M :=
    { toFun := fun x ↦ ⟨eL x.1, fun y ↦ by
        rw [← eL.apply_symm_apply y, ← eL.map_lie, x.2 (eL.symm y), map_zero]⟩
      invFun := fun y ↦ ⟨eL.symm y.1, fun x ↦ by
        rw [← eL.symm_apply_apply x, ← eL.symm.map_lie, y.2 (eL x), map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (eL.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eL.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (eL.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (eL.map_smul r x.1) }
  have hfin_cent : Module.finrank F (lieCenter B) = k := by
    rw [lieCenter_eq_map_center hB]
    exact ((LinearEquiv.submoduleMap LiePart.toLinearEquiv (LieAlgebra.center F
      hB.LieAlg).toSubmodule).symm.finrank_eq.trans eCent.finrank_eq).trans hcentM
  have hZ_eq := Submodule.eq_of_le_of_finrank_eq (hZ_ann.trans (annihilator_le_lieCenter B))
    (hdimZ.trans hfin_cent.symm)
  have hann_eq := le_antisymm (annihilator_le_lieCenter B) (hZ_eq ▸ hZ_ann)
  have hle1 : k ≤ beta F B := by
    rw [← hfin_cent, ← hann_eq]
    exact finrank_le_beta F (isIdeal_annihilator hB) (isAbelian_annihilator B)
  have hle2 : beta F B ≤ k := (beta_le_betaL F B).trans <| by
    rw [betaL_eq_lieAlgebra_beta F hB, LieAlgebra.beta_congr F eL, hbetaM]
  exact ⟨hann_eq, hann_eq ▸ hfin_cent, le_antisymm hle2 hle1⟩
end Case2Helpers
section Case2NotLieIdeal
variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]
  [FiniteDimensional F P]
/-- Non-Lie-ideal codimension-one subalgebra case for codimension-two abelian subalgebras over an
arbitrary field, including the characteristic-`2` `𝔮₄` outer-derivation branch. -/
theorem codimTwo_of_codimOne_not_isLieIdeal {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) (hα
    : alpha F B + 2 = Module.finrank F P) {A B_sub : Submodule F P} (hA : IsAbelian B A) (hcodimA
    : Module.finrank F A + 2 = Module.finrank F P) (hB_sub : IsSubalgebra B B_sub) (hcodimB :
    Module.finrank F B_sub + 1 = Module.finrank F P) (hAB : A ≤ B_sub) (hnotLieI : ¬ IsLieIdeal B
    B_sub) : beta F B + 2 = Module.finrank F P ∨ (3 ≤ Module.finrank F P ∧ annihilator B =
    lieCenter B ∧ Module.finrank F (annihilator B) + 3 = Module.finrank F P ∧ beta F B + 3 =
    Module.finrank F P ∧ ¬ LieAlgebra.IsSolvable hB.LieAlg ∧ ∃ γ : F, Nonempty (hB.LieAlg ≃ₗ⁅F⁆
    LieAlgebra.L1Prod F γ (Module.finrank F P - 3)) ∧ ((∀ x y : P, x * y = 0) ∨ (4 ≤
    Module.finrank F P ∧ Nonempty (PoissonEquiv F B (PnBracket F γ (Module.finrank F P - 4))))))
    ∨ ((2 : F) = 0 ∧ 4 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧ Module.finrank F
    (annihilator B) + 4 = Module.finrank F P ∧ beta F B + 4 = Module.finrank F P ∧ ¬
    LieAlgebra.IsSolvable hB.LieAlg ∧ ∃ (γ : F) (htr₁ : Matrix.trace (!![1, 0; γ, 1] : Matrix
    (Fin 2) (Fin 2) F) = 0) (htr₂ : Matrix.trace (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) F) = 0)
    (hcomm : (!![1, 0; γ, 1] : Matrix (Fin 2) (Fin 2) F) * !![0, 0; 1, 0] = !![0, 0; 1, 0] *
    !![1, 0; γ, 1]),
          let _ := LieAlgebra.Q4Lie.instLieRing htr₁ htr₂ hcomm
          let _ := LieAlgebra.Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
          Nonempty (hB.LieAlg ≃ₗ⁅F⁆
            LieAlgebra.Q4Prod F !![1, 0; γ, 1] !![0, 0; 1, 0] (Module.finrank F P - 4))) := by
  by_cases hβ2 : beta F B + 2 = Module.finrank F P
  · exact Or.inl hβ2
  · right
    obtain ⟨A₁, hA₁B, hA₁_ab, hA₁_codim, hA₁_ideal_B⟩ :=
      exists_isAbelian_ideal_of_codimOne_isSubalgebra hB hα hA hcodimA hB_sub hcodimB hAB
    have hnotI : ¬ IsIdeal B A₁ := fun hI ↦ hβ2 <| by
      have h1 := finrank_le_beta F hI hA₁_ab; have h2 := beta_le_alpha F B; omega
    have hQ_nil : ∀ a ∈ A₁, _root_.IsNilpotent (QMap B a) := fun a ha ↦ by
      by_contra hnotnil
      obtain ⟨I, hI, hI_ab, hI_codim⟩ := exists_isIdeal_codim_two_of_not_isNilpotent_QMap hB hα
        hA₁_ab hA₁_codim hcodimB hA₁B hA₁_ideal_B ⟨a, ha, hnotnil⟩
      have h1 := finrank_le_beta F hI hI_ab; have h2 := beta_le_alpha F B; exact hβ2 (by omega)
    have hB_ne_top : B_sub ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hcodimB; omega
    obtain ⟨y, -, hy_notB⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hB_ne_top)
    have htopP := sup_span_eq_top_of_codim_one hcodimB hy_notB
    let coordY : P →ₗ[F] F := codimOneCoord hcodimB hy_notB
    have hBy_A₁_B : ∀ a ∈ A₁, B y a ∈ B_sub := fun a ha ↦ by
      rw [hB.skew y a]; exact B_sub.neg_mem (mem_of_mapsTo_of_isNilpotent hcodimB hy_notB
        (fun b hb ↦ hA₁B (hA₁_ideal_B a ha b hb).2) (hQ_nil a ha))
    have hnotLieI_A₁ : ¬ IsLieIdeal B A₁ := fun hL ↦ hnotI
      (isIdeal_of_isLieIdeal_of_finrank_eq_alpha hB hA₁_ab (by omega) hL)
    have hex_e₂ : ∃ e₂ ∈ A₁, B y e₂ ∉ A₁ := by
      by_contra! hall
      refine hnotLieI_A₁ ((isLieIdeal_iff_of_isPoissonBracket hB).mpr fun a ha z ↦ ?_)
      rcases exists_mem_add_smul_top htopP z with ⟨b, hb, cy, rfl⟩
      rw [map_add, map_smul, hB.skew a y]
      exact A₁.add_mem (hA₁_ideal_B a ha b hb).2 (A₁.smul_mem cy (A₁.neg_mem (hall a ha)))
    obtain ⟨e₂, he₂A₁, he₁_notA₁⟩ := hex_e₂; let e₁ := B y e₂; have he₁B := hBy_A₁_B e₂ he₂A₁
    have he₁_ne : e₁ ≠ 0 := fun h0 ↦ he₁_notA₁ (by change e₁ ∈ A₁; rw [h0]; exact A₁.zero_mem)
    have hsupB : A₁ ⊔ Submodule.span F {e₁} = B_sub := by
      have hle := sup_le hA₁B ((Submodule.span_singleton_le_iff_mem e₁ B_sub).mpr he₁B)
      have hlt := finrank_lt_sup_span_of_notMem A₁ (v := e₁) he₁_notA₁
      have hle_dim := Submodule.finrank_mono hle
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    let A₁_B : Submodule F B_sub := A₁.comap B_sub.subtype
    have hmap_A₁B : A₁_B.map B_sub.subtype = A₁ := le_antisymm (by rintro _ ⟨a, ha, rfl⟩; exact
      ha) fun z hz ↦ ⟨⟨z, hA₁B hz⟩, hz, rfl⟩
    have hcodim_A₁B : Module.finrank F A₁_B + 1 = Module.finrank F B_sub := by
      have heq := (Submodule.equivMapOfInjective B_sub.subtype B_sub.injective_subtype
        A₁_B).finrank_eq
      rw [hmap_A₁B] at heq; omega
    have he₁_notA₁B : (⟨e₁, he₁B⟩ : B_sub) ∉ A₁_B := he₁_notA₁
    let coordE₁ : B_sub →ₗ[F] F := codimOneCoord hcodim_A₁B he₁_notA₁B
    have hsub_coordE₁ : ∀ b : B_sub, b.1 - coordE₁ b • e₁ ∈ A₁ := sub_codimOneCoord_smul_mem
      hcodim_A₁B he₁_notA₁B
    let α₁ : A₁ →ₗ[F] F :=
      { toFun := fun a ↦ coordE₁ ⟨B y a.1, hBy_A₁_B a.1 a.2⟩
        map_add' := fun a₁ a₂ ↦ by
          rw [← map_add]; congr 1; exact Subtype.ext (map_add (B y) a₁.1 a₂.1)
        map_smul' := fun r a ↦ by
          rw [RingHom.id_apply, ← map_smul]; congr 1; exact Subtype.ext (map_smul (B y) r a.1) }
    have hα₁_e₂ : α₁ ⟨e₂, he₂A₁⟩ = 1 := codimOneCoord_self hcodim_A₁B he₁_notA₁B
    let A' : Submodule F P := (LinearMap.ker α₁).map A₁.subtype
    have hA'_le_A₁ : A' ≤ A₁ := Submodule.map_subtype_le A₁ (LinearMap.ker α₁)
    have hA'_dim : Module.finrank F A' + 1 = Module.finrank F A₁ := finrank_map_ker_add_one α₁
      hα₁_e₂
    have h3_le : 3 ≤ Module.finrank F P := by omega
    have hα₁_A' : ∀ w : P, (hw : w ∈ A') → α₁ ⟨w, hA'_le_A₁ hw⟩ = 0 := by
      rintro _ ⟨⟨_, _⟩, hker, rfl⟩; exact LinearMap.mem_ker.mp hker
    have hBy_A' : ∀ w ∈ A', B y w ∈ A₁ := fun w hw ↦ by
      have hsub := hsub_coordE₁ ⟨B y w, hBy_A₁_B w (hA'_le_A₁ hw)⟩
      have h0 : coordE₁ ⟨B y w, hBy_A₁_B w (hA'_le_A₁ hw)⟩ = 0 := hα₁_A' w hw
      rwa [h0, zero_smul, sub_zero] at hsub
    have hBe₁_A' : ∀ w ∈ A', B e₁ w = 0 := fun w hw ↦ by
      have hjac := hB.leibniz_bracket y e₂ w
      rw [hA₁_ab.isLieAbelian e₂ he₂A₁ w (hA'_le_A₁ hw), map_zero,
        hA₁_ab.isLieAbelian e₂ he₂A₁ (B y w) (hBy_A' w hw), add_zero] at hjac; exact hjac.symm
    have hBB_A' : ∀ b ∈ B_sub, ∀ w ∈ A', B b w = 0 := fun b hb w hw ↦ by
      rcases exists_mem_add_smul hsupB hb with ⟨a, ha, ce, rfl⟩
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hA₁_ab.isLieAbelian a ha w (hA'_le_A₁ hw), hBe₁_A' w hw, smul_zero, add_zero]
    have hA₁_decomp : ∀ a : A₁, a.1 - α₁ a • e₂ ∈ A' := fun a ↦ ⟨⟨a.1 - α₁ a • e₂, A₁.sub_mem a.2
      (A₁.smul_mem (α₁ a) he₂A₁)⟩, LinearMap.mem_ker.mpr <| by
        change α₁ (a - α₁ a • ⟨e₂, he₂A₁⟩) = 0
        rw [map_sub, map_smul, hα₁_e₂, smul_eq_mul, mul_one, sub_self], rfl⟩
    have hBye₁_notB : B y e₁ ∉ B_sub := fun hmem ↦ hnotLieI <|
      (isLieIdeal_iff_of_isPoissonBracket hB).mpr fun b hb z ↦ by
        rcases exists_mem_add_smul_top htopP z with ⟨b', hb', cy, rfl⟩
        rw [map_add, map_smul, hB.skew b y]
        refine B_sub.add_mem (hB_sub.isLieSubalgebra b hb b' hb') (B_sub.smul_mem cy
          (B_sub.neg_mem ?_))
        rcases exists_mem_add_smul hsupB hb with ⟨a, ha, ce, rfl⟩
        rw [map_add, map_smul]; exact B_sub.add_mem (hBy_A₁_B a ha) (B_sub.smul_mem ce hmem)
    let lam := coordY (B y e₁); let b := B y e₁ - lam • y
    have hb_mem : b ∈ B_sub := sub_codimOneCoord_smul_mem hcodimB hy_notB (B y e₁)
    have hBye₁_eq : B y e₁ = lam • y + b := by simp only [b, add_sub_cancel]
    have hlam_ne : lam ≠ 0 := fun h0 ↦
      hBye₁_notB (by rw [hBye₁_eq, h0, zero_smul, zero_add]; exact hb_mem)
    let b₁ := coordE₁ ⟨b, hb_mem⟩; have hba_mem : b - b₁ • e₁ ∈ A₁ := hsub_coordE₁ ⟨b, hb_mem⟩
    let b₂ := α₁ ⟨b - b₁ • e₁, hba_mem⟩; let wb := (b - b₁ • e₁) - b₂ • e₂
    have hwb_A' : wb ∈ A' := hA₁_decomp ⟨b - b₁ • e₁, hba_mem⟩
    have hb_eq : b = b₁ • e₁ + b₂ • e₂ + wb := by simp only [wb]; abel
    let f := B e₁ e₂; have hf_A₁ : f ∈ A₁ := by
      rw [show f = B e₁ e₂ from rfl, hB.skew e₁ e₂]
      exact A₁.neg_mem (hA₁_ideal_B e₂ he₂A₁ e₁ he₁B).2
    have hBe₁_a : ∀ a : A₁, B e₁ a.1 = α₁ a • f := fun a ↦ by
      rw [show a.1 = (a.1 - α₁ a • e₂) + α₁ a • e₂ from (sub_add_cancel _ _).symm, map_add,
        map_smul, hBe₁_A' _ (hA₁_decomp a), zero_add]
    have hf_ne : f ≠ 0 := fun hf0 ↦ by
      have hjac := hB.leibniz_bracket e₂ y e₁; have he₂y : B e₂ y = -e₁ := hB.skew e₂ y
      have he₂e₁ : B e₂ e₁ = 0 := by rw [hB.skew e₂ e₁, show B e₁ e₂ = f from rfl, hf0, neg_zero]
      rw [he₂y, map_neg, LinearMap.neg_apply, hB.apply_self e₁, neg_zero, he₂e₁, map_zero,
        zero_add] at hjac
      have hb_e₂ : B e₂ b = 0 := by
        simp only [hb_eq, map_add, map_smul, he₂e₁, hB.apply_self e₂,
          hA₁_ab.isLieAbelian e₂ he₂A₁ wb (hA'_le_A₁ hwb_A'), smul_zero, add_zero]
      rw [hBye₁_eq, map_add, map_smul, he₂y, hb_e₂, add_zero, smul_neg, neg_eq_zero] at hjac
      exact he₁_ne ((smul_eq_zero.mp hjac).resolve_left hlam_ne)
    let γ₂ := α₁ ⟨f, hf_A₁⟩; let wγ := f - γ₂ • e₂; have hwγ_A' : wγ ∈ A' := hA₁_decomp ⟨f, hf_A₁⟩
    have hf_eq_γ₂ : f = γ₂ • e₂ + wγ := by simp only [wγ, add_sub_cancel]
    have hBye₁_e₂_one : B (B y e₁) e₂ = lam • e₁ + b₁ • f := by
      have hbe₂ : B b e₂ = b₁ • f := by
        simp only [hb_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          hB.apply_self e₂, hA₁_ab.isLieAbelian wb (hA'_le_A₁ hwb_A') e₂ he₂A₁, smul_zero,
          add_zero, show B e₁ e₂ = f from rfl]
      rw [hBye₁_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hbe₂]
    have hBye₁_e₂_two : B (B y e₁) e₂ = γ₂ • e₁ + B y wγ := by
      have hjac := hB.leibniz_bracket y e₁ e₂
      rw [show B y e₂ = e₁ from rfl, hB.apply_self e₁, add_zero, show B e₁ e₂ = f from rfl,
        hf_eq_γ₂, map_add, map_smul] at hjac; exact hjac.symm
    have hγ₂_eq_lam : γ₂ = lam := by
      have hdiff : (lam - γ₂) • e₁ = B y wγ - b₁ • f := by
        calc (lam - γ₂) • e₁ = (lam • e₁ + b₁ • f) - b₁ • f - γ₂ • e₁ := by rw [sub_smul]; abel
          _ = (γ₂ • e₁ + B y wγ) - b₁ • f - γ₂ • e₁ := by
            rw [hBye₁_e₂_one.symm.trans hBye₁_e₂_two]
          _ = B y wγ - b₁ • f := by abel
      have hmemA₁ := hdiff ▸ A₁.sub_mem (hBy_A' wγ hwγ_A') (A₁.smul_mem b₁ hf_A₁)
      by_contra hne; have hsm := A₁.smul_mem (lam - γ₂)⁻¹ hmemA₁
      rw [inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm hne))] at hsm; exact he₁_notA₁ hsm
    have hBy_wγ : B y wγ = b₁ • f := (add_left_cancel (hγ₂_eq_lam ▸ hBye₁_e₂_one.symm.trans
      hBye₁_e₂_two)).symm
    have hα₁_f : α₁ ⟨f, hf_A₁⟩ = lam := hγ₂_eq_lam
    have hBe₁_f : B e₁ f = lam • f := hα₁_f ▸ hBe₁_a ⟨f, hf_A₁⟩
    have hBy_A'_formula : ∀ w : P, (hw : w ∈ A') → B y w = (-lam⁻¹ * α₁ ⟨B y w, hBy_A' w hw⟩) • f
      ∧ (2 : F) * α₁ ⟨B y w, hBy_A' w hw⟩ = 0 := fun w hw ↦ by
      have hjac := hB.leibniz_bracket y e₁ w
      rw [hBe₁_A' w hw, map_zero, hBye₁_eq, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, hBB_A' b hb_mem w hw, add_zero] at hjac
      have hBe₁_Byw : B e₁ (B y w) = -(lam • B y w) := eq_neg_of_add_eq_zero_right hjac.symm
      let c := α₁ ⟨B y w, hBy_A' w hw⟩; have hByw_eq : B y w = (-lam⁻¹ * c) • f := by
        have h2 := congrArg (lam⁻¹ • ·) (neg_eq_iff_eq_neg.mp (hBe₁_Byw.symm.trans (hBe₁_a ⟨B y
          w, hBy_A' w hw⟩)))
        rwa [inv_smul_smul₀ hlam_ne, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2
      have hc_eq : c = -c := by
        have h := congrArg α₁ (Subtype.ext hByw_eq : (⟨B y w, hBy_A' w hw⟩ : A₁) = (-lam⁻¹ * c) •
          ⟨f, hf_A₁⟩)
        change c = α₁ ((-lam⁻¹ * c) • ⟨f, hf_A₁⟩) at h
        rw [map_smul, hα₁_f, smul_eq_mul] at h; exact h.trans (by field_simp [hlam_ne])
      exact ⟨hByw_eq, by linear_combination hc_eq⟩
    let e := B y e₁; have hBe₁_e : B e₁ e = -(lam • e) + b₂ • f := by
      have he₁b : B e₁ b = b₂ • f := by
        simp only [hb_eq, map_add, map_smul, hB.apply_self e₁, hBe₁_A' wb hwb_A',
          hBe₁_a ⟨e₂, he₂A₁⟩, hα₁_e₂, one_smul, smul_zero, zero_add, add_zero]
      rw [show B e₁ e = B e₁ (lam • y + b) from congrArg (B e₁) hBye₁_eq, map_add, map_smul,
        hB.skew e₁ y, smul_neg, he₁b]
    have hBf_e_gen : B f e = -(lam ^ 2) • e₁ - ((2 : F) * lam * b₁) • f := by
      have hfb : B f b = -(b₁ * lam) • f := by
        simp only [hb_eq, map_add, map_smul, hB.skew f e₁, hBe₁_f,
          hA₁_ab.isLieAbelian f hf_A₁ e₂ he₂A₁,
          hA₁_ab.isLieAbelian f hf_A₁ wb (hA'_le_A₁ hwb_A'), smul_zero, add_zero, smul_neg,
          smul_smul, neg_smul]
      have hfy : B f (lam • y) = -(lam ^ 2) • e₁ - (lam * b₁) • f := by
        calc B f (lam • y) = lam • B (lam • e₂ + wγ) y := by
              rw [map_smul, ← hγ₂_eq_lam, ← hf_eq_γ₂]
          _ = -(lam ^ 2) • e₁ - (lam * b₁) • f := by
              rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB.skew e₂ y,
                hB.skew wγ y, hBy_wγ, show B y e₂ = e₁ from rfl]
              simp only [smul_add, smul_neg, smul_smul, sq, sub_eq_add_neg, neg_smul]
      rw [show B f e = B f (lam • y + b) from congrArg (B f) hBye₁_eq, map_add, hfy, hfb,
        sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
      congr 2; ring
    let γ : F := b₂ * (lam ^ 4)⁻¹; let E₁ : P := lam⁻¹ • e₁
    let E₂ : P := f; let E₃ : P := γ • f - (lam ^ 3)⁻¹ • e
    have hE₁_ne : E₁ ≠ 0 := smul_ne_zero (inv_ne_zero hlam_ne) he₁_ne
    have h12 : B E₁ E₂ = E₂ := by
      change B (lam⁻¹ • e₁) f = f
      rw [map_smul, LinearMap.smul_apply, hBe₁_f, inv_smul_smul₀ hlam_ne]
    have h13 : B E₁ E₃ = γ • E₂ - E₃ := by
      change B (lam⁻¹ • e₁) (γ • f - (lam ^ 3)⁻¹ • e) = γ • f - (γ • f - (lam ^ 3)⁻¹ • e)
      simp only [map_smul, LinearMap.smul_apply, map_sub, hBe₁_f, hBe₁_e, smul_add, smul_neg,
        smul_smul]
      have hc3 : (lam ^ 3)⁻¹ * (lam⁻¹ * b₂) = γ := by dsimp only [γ]; field_simp [hlam_ne]
      rw [inv_mul_cancel₀ hlam_ne, mul_one, mul_one, hc3]; abel
    have hE₁B : E₁ ∈ B_sub := B_sub.smul_mem lam⁻¹ he₁B; have hE₂B : E₂ ∈ B_sub := hA₁B hf_A₁
    have hcoordY_E₃ : coordY E₃ = -(lam ^ 2)⁻¹ := by
      have he_eq : E₃ = (γ • f - (lam ^ 3)⁻¹ • b) - ((lam ^ 3)⁻¹ * lam) • y := by
        dsimp only [E₃, e]; rw [hBye₁_eq, smul_add, smul_smul]; abel
      have hb'_mem := B_sub.sub_mem (B_sub.smul_mem γ hE₂B) (B_sub.smul_mem (lam ^ 3)⁻¹ hb_mem)
      rw [he_eq, map_sub, codimOneCoord_apply_mem hcodimB hy_notB hb'_mem, zero_sub, map_smul,
        codimOneCoord_self hcodimB hy_notB, smul_eq_mul, mul_one]; congr 1; field_simp [hlam_ne]
    have hcoordE₁_E₁ : coordE₁ ⟨E₁, hE₁B⟩ = lam⁻¹ := by
      have h : (⟨E₁, hE₁B⟩ : B_sub) = lam⁻¹ • ⟨e₁, he₁B⟩ := rfl
      rw [h, map_smul, codimOneCoord_self hcodim_A₁B he₁_notA₁B, smul_eq_mul, mul_one]
    have hflag_zero : ∀ (c₀ c₁ c₂ : F) (w : P), w ∈ A' → c₀ • E₁ + c₁ • E₂ + c₂ • E₃ + w = 0 → c₀
      = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ w = 0 := by
      intro c₀ c₁ c₂ w hw hsum; have hwB : w ∈ B_sub := hA₁B (hA'_le_A₁ hw)
      have hc₂ : c₂ = 0 := by
        have hy0 := congrArg coordY hsum
        rw [map_add, map_add, map_add, map_smul coordY c₀, map_smul coordY c₁,
          map_smul coordY c₂, map_zero, hcoordY_E₃] at hy0; dsimp only [coordY] at hy0
        rw [codimOneCoord_apply_mem hcodimB hy_notB hE₁B,
          codimOneCoord_apply_mem hcodimB hy_notB hE₂B,
          codimOneCoord_apply_mem hcodimB hy_notB hwB, smul_zero, smul_zero, zero_add, zero_add,
          add_zero, smul_eq_mul] at hy0
        exact (mul_eq_zero.mp hy0).resolve_right (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2
          hlam_ne)))
      rw [hc₂, zero_smul, add_zero] at hsum; have hc₀ : c₀ = 0 := by
        have he0 := congrArg coordE₁ (Subtype.ext hsum : (c₀ • ⟨E₁, hE₁B⟩ + c₁ • ⟨E₂, hE₂B⟩ + ⟨w,
          hwB⟩ : B_sub) = 0)
        have hE₂_A₁B : (⟨E₂, hE₂B⟩ : B_sub) ∈ A₁_B := hf_A₁
        have hw_A₁B : (⟨w, hwB⟩ : B_sub) ∈ A₁_B := hA'_le_A₁ hw
        rw [map_add, map_add, map_smul coordE₁ c₀, map_smul coordE₁ c₁, map_zero,
          hcoordE₁_E₁] at he0; dsimp only [coordE₁] at he0
        rw [codimOneCoord_apply_mem hcodim_A₁B he₁_notA₁B hE₂_A₁B,
          codimOneCoord_apply_mem hcodim_A₁B he₁_notA₁B hw_A₁B, smul_zero, add_zero, add_zero,
          smul_eq_mul] at he0
        exact (mul_eq_zero.mp he0).resolve_right (inv_ne_zero hlam_ne)
      rw [hc₀, zero_smul, zero_add] at hsum; have hc₁ : c₁ = 0 := by
        have ha0 := congrArg α₁ (Subtype.ext hsum : (c₁ • ⟨E₂, hf_A₁⟩ + ⟨w, hA'_le_A₁ hw⟩ : A₁) =
          0)
        rw [map_add, map_smul, hα₁_f, hα₁_A' w hw, map_zero, smul_eq_mul, add_zero] at ha0
        exact (mul_eq_zero.mp ha0).resolve_right hlam_ne
      rw [hc₁, zero_smul, zero_add] at hsum; exact ⟨hc₀, hc₁, hc₂, hsum⟩
    have hcent_of_By_zero : ∀ z ∈ A', B y z = 0 → z ∈ lieCenter B := fun z hz hyz ↦ by
      rw [mem_lieCenter_iff]; intro u
      rcases exists_mem_add_smul_top htopP u with ⟨bu, hbu, cy, rfl⟩
      rw [map_add, map_smul, hB.skew z bu, hBB_A' bu hbu z hz, neg_zero, zero_add, hB.skew z y,
        hyz, neg_zero, smul_zero]
    have hann_of_cent : ∀ z ∈ A', B E₂ E₃ = E₁ → z ∈ lieCenter B → z ∈ annihilator B := fun z hz
      h23 hz_cent ↦ by
        have hzA₁ : z ∈ A₁ := hA'_le_A₁ hz
        have hz2 : z * E₂ = 0 := hA₁_ab.isAssocAbelian z hzA₁ f hf_A₁
        have hz_all : ∀ u : P, B z u = 0 := mem_lieCenter_iff.mp hz_cent
        have hz1 : z * E₁ = 0 := by
          have hleib := hB.leibniz_left z E₂ E₃
          rw [hz2, map_zero, LinearMap.zero_apply, hz_all E₃, zero_mul, zero_add, h23] at hleib
          exact hleib.symm
        have hz3 : z * E₃ = 0 := by
          have hleib := hB.leibniz_left z E₁ E₃
          rw [hz1, map_zero, LinearMap.zero_apply, hz_all E₃, zero_mul, zero_add, h13, mul_sub,
            mul_comm z (γ • E₂), smul_mul_assoc, mul_comm E₂ z, hz2, smul_zero,
            zero_sub] at hleib
          exact neg_eq_zero.mp hleib.symm
        have hze₁ : z * e₁ = 0 := by
          have he₁_eq : e₁ = lam • E₁ := by
            dsimp only [E₁]; rw [smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
          rw [he₁_eq, mul_comm z, smul_mul_assoc, mul_comm E₁ z, hz1, smul_zero]
        have hzB : ∀ bu ∈ B_sub, z * bu = 0 := fun bu hbu ↦ by
          rcases exists_mem_add_smul hsupB hbu with ⟨a, ha, ce, rfl⟩
          rw [mul_add, hA₁_ab.isAssocAbelian z hzA₁ a ha, zero_add, mul_comm z, smul_mul_assoc,
            mul_comm e₁ z, hze₁, smul_zero]
        have hze : z * e = 0 := by
          have he_eq : e = (lam ^ 3) • (γ • E₂ - E₃) := by
            dsimp only [E₃, E₂]
            rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hlam_ne), one_smul]
          rw [he_eq, mul_comm z, smul_mul_assoc, sub_mul, smul_mul_assoc, mul_comm E₂ z, hz2,
            mul_comm E₃ z, hz3, smul_zero, sub_zero, smul_zero]
        have hzy : z * y = 0 := by
          have h0 : lam • (z * y) = 0 := by
            rw [mul_comm z y, ← smul_mul_assoc, eq_sub_of_add_eq hBye₁_eq.symm, sub_mul,
              mul_comm e z, hze, mul_comm b z, hzB b hb_mem, sub_zero]
          exact (smul_eq_zero.mp h0).resolve_left hlam_ne
        refine mem_annihilator_iff.mpr fun u ↦ ⟨?_, hz_all u⟩
        rcases exists_mem_add_smul_top htopP u with ⟨bu, hbu, cy, rfl⟩
        rw [mul_add, hzB bu hbu, zero_add, mul_comm z, smul_mul_assoc, mul_comm y z, hzy,
          smul_zero]
    have h23_of_Bf_e : B f e = -(lam ^ 2) • e₁ → B E₂ E₃ = E₁ := fun hBf_e ↦ by
      change B f (γ • f - (lam ^ 3)⁻¹ • e) = lam⁻¹ • e₁
      rw [map_sub, map_smul, map_smul, hB.apply_self f, smul_zero, zero_sub, hBf_e, neg_smul,
        smul_neg, neg_neg, smul_smul]; congr 1; field_simp [hlam_ne]
    by_cases hpsi : ∀ w ∈ A', B y w = 0
    · left
      have hb₁_zero := (smul_eq_zero.mp (hBy_wγ.symm.trans (hpsi wγ hwγ_A'))).resolve_right hf_ne
      have h23 := h23_of_Bf_e (by rw [hBf_e_gen, hb₁_zero, mul_zero, zero_smul, sub_zero])
      have hA'_ann : A' ≤ annihilator B := fun z hz ↦ hann_of_cent z hz h23 (hcent_of_By_zero z
        hz (hpsi z hz))
      have hA'_cent : A' ≤ lieCenter B := hA'_ann.trans (annihilator_le_lieCenter B)
      let k := Module.finrank F P - 3; have hdimA' : Module.finrank F A' = k := by omega
      let bA' := Module.finBasisOfFinrankEq F A' hdimA'
      let φLin : LieAlgebra.L1Prod F γ k →ₗ[F] hB.LieAlg :=
        { toFun := fun p ↦ ⟨p.1.coords 0 • E₁ + p.1.coords 1 • E₂ + p.1.coords 2 • E₃ +
            (bA'.equivFun.symm p.2.coords : A').1⟩
          map_add' := fun p q ↦ LiePart.ext <| by
            simp only [LiePart.add_val, Prod.fst_add, Prod.snd_add, LieAlgebra.L1.add_coords,
              LieAlgebra.AbelianLie.add_coords, Pi.add_apply, map_add, Submodule.coe_add,
              add_smul]; abel
          map_smul' := fun r p ↦ LiePart.ext <| by
            simp only [RingHom.id_apply, LiePart.smul_val, Prod.smul_fst, Prod.smul_snd,
              LieAlgebra.L1.smul_coords, LieAlgebra.AbelianLie.smul_coords, Pi.smul_apply,
              smul_eq_mul, map_smul, Submodule.coe_smul_of_tower, mul_smul, smul_add] }
      have hφ_inj : Function.Injective φLin := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro p hp
        obtain ⟨hc0, hc1, hc2, hw0⟩ := hflag_zero _ _ _ _ (bA'.equivFun.symm p.2.coords).2
          (congrArg LiePart.val (LinearMap.mem_ker.mp hp))
        have hw_sub : bA'.equivFun.symm p.2.coords = 0 := Subtype.ext hw0
        have hp2 : p.2 = 0 := LieAlgebra.AbelianLie.ext <| by
          rw [← bA'.equivFun.apply_symm_apply p.2.coords, hw_sub, map_zero]; rfl
        refine (Submodule.mem_bot F).mpr (Prod.ext ?_ hp2); ext i; fin_cases i <;> assumption
      have hdim_eq : Module.finrank F (LieAlgebra.L1Prod F γ k) = Module.finrank F hB.LieAlg := by
        rw [LieAlgebra.finrank_L1Prod, LiePart.finrank_liePart]; omega
      have hφ_surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hφ_inj
      have hφ_lie : ∀ p q : LieAlgebra.L1Prod F γ k, φLin ⁅p, q⁆ = ⁅φLin p, φLin q⁆ := fun p q ↦
        by
          apply LiePart.ext
          let wp : A' := bA'.equivFun.symm p.2.coords; let wq : A' := bA'.equivFun.symm q.2.coords
          have hwp : ∀ u : P, B wp.1 u = 0 := mem_lieCenter_iff.mp (hA'_cent wp.2)
          have hwq : ∀ u : P, B u wq.1 = 0 := fun u ↦ by
            rw [hB.skew u wq.1, mem_lieCenter_iff.mp (hA'_cent wq.2) u, neg_zero]
          have hbr2 : ⁅p, q⁆.2.coords = 0 := rfl
          change ⁅p.1, q.1⁆.coords 0 • E₁ + ⁅p.1, q.1⁆.coords 1 • E₂ + ⁅p.1, q.1⁆.coords 2 • E₃ +
            (bA'.equivFun.symm ⁅p, q⁆.2.coords : A').1 = B (p.1.coords 0 • E₁ + p.1.coords 1 • E₂
            + p.1.coords 2 • E₃ + wp.1) (q.1.coords 0 • E₁ + q.1.coords 1 • E₂ + q.1.coords 2 •
            E₃ + wq.1)
          rw [hbr2, map_zero, Submodule.coe_zero, add_zero, map_add B, LinearMap.add_apply,
            hwp _, add_zero, map_add (B _), hwq _, add_zero]
          simp only [LieAlgebra.L1.bracket_coords, LieAlgebra.L1.bracketCoords_zero,
            LieAlgebra.L1.bracketCoords_one, LieAlgebra.L1.bracketCoords_two, map_add, map_smul,
            LinearMap.add_apply, LinearMap.smul_apply, hB.apply_self, hB.skew E₂ E₁,
            hB.skew E₃ E₁, hB.skew E₃ E₂, h12, h13, h23, neg_sub, smul_zero, smul_neg, smul_add,
            smul_sub, smul_smul]
          let p0 := p.1.coords 0; let p1 := p.1.coords 1; let p2 := p.1.coords 2
          let q0 := q.1.coords 0; let q1 := q.1.coords 1; let q2 := q.1.coords 2
          have hmid : (p1 * q2 - p2 * q1) • E₁ + (p0 * q1 - p1 * q0 + γ * (p0 * q2 - p2 * q0)) •
            E₂ + (p2 * q0 - p0 * q2) • E₃ = (q2 * p1 - q1 * p2) • E₁ + (q1 * p0 - q0 * p1 + q2 *
            (p0 * γ) - q0 * (p2 * γ)) • E₂ + (q0 * p2 - q2 * p0) • E₃ := by
            congr 1; · congr 1 <;> (congr 1; ring)
            · congr 1; ring
          refine hmid.trans ?_; simp only [p0, p1, p2, q0, q1, q2, add_smul, sub_smul]; abel
      let eL : hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F γ k :=
        (LieEquiv.ofBijective { φLin with map_lie' := fun {p q} ↦ hφ_lie p q }
          ⟨hφ_inj, hφ_surj⟩).symm
      have hnoAb : ∀ J : LieIdeal F (LieAlgebra.L1 F γ), _root_.IsLieAbelian J → J = ⊥ :=
        (_root_.LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F (LieAlgebra.L1 F γ)).mp
        inferInstance
      obtain ⟨hann_eq, hfin_ann, hbeta_eq⟩ := annihilator_beta_of_lieEquiv hB hdimA' hA'_ann eL
        (LieAlgebra.finrank_center_prod_abelianLie hnoAb k) (LieAlgebra.beta_prod_abelianLie
        hnoAb k)
      refine ⟨h3_le, hann_eq, by omega, by omega,
        not_lieIsSolvable_of_L1_triple hB hE₁_ne h12 h13 h23, γ, ⟨eL⟩, ?_⟩
      by_cases hmul0 : ∀ x z : P, x * z = 0
      · exact Or.inl hmul0
      · right; push Not at hmul0
        have hB_ne : B ≠ 0 := fun h0 ↦ hf_ne (by
          have h := h12; rw [h0, LinearMap.zero_apply, LinearMap.zero_apply] at h; exact h.symm)
        exact sl2Plus_classification hB ⟨hmul0, hB_ne⟩ hA hcodimA ⟨eL⟩
    · right; push Not at hpsi; obtain ⟨w₀, hw₀_A', hByw₀_ne⟩ := hpsi
      have hchar : (2 : F) = 0 := by
        obtain ⟨hform, h2c⟩ := hBy_A'_formula w₀ hw₀_A'
        exact (mul_eq_zero.mp h2c).resolve_right fun hc0 ↦ hByw₀_ne (by rw [hform, hc0, mul_zero,
          zero_smul])
      have h23 := h23_of_Bf_e (by rw [hBf_e_gen, hchar, zero_mul, zero_mul, zero_smul, sub_zero])
      have hBW_3 : ∀ w ∈ A', B w E₃ = (lam ^ 2)⁻¹ • B y w := fun w hw ↦ by
        change B w (γ • f - (lam ^ 3)⁻¹ • e) = _; have hwe : B w e = -(lam • B y w) := by
          change B w (B y e₁) = _
          rw [hBye₁_eq, map_add, map_smul, hB.skew w b, hBB_A' b hb_mem w hw, neg_zero, add_zero,
            hB.skew w y, smul_neg]
        rw [map_sub, map_smul, map_smul, hA₁_ab.isLieAbelian w (hA'_le_A₁ hw) f hf_A₁, smul_zero,
          zero_sub, hwe, smul_neg, neg_neg, smul_smul]; congr 1; field_simp [hlam_ne]
      let ψ : A' →ₗ[F] F :=
        { toFun := fun w ↦ (-(lam ^ 3)⁻¹) * α₁ ⟨B y w.1, hBy_A' w.1 w.2⟩
          map_add' := fun u v ↦ by
            have h : (⟨B y (u + v).1, hBy_A' (u + v).1 (u + v).2⟩ : A₁) = ⟨B y u.1, hBy_A' u.1
              u.2⟩ + ⟨B y v.1, hBy_A' v.1 v.2⟩ := Subtype.ext (map_add (B y) u.1 v.1)
            rw [h, map_add, mul_add]
          map_smul' := fun r u ↦ by
            have h : (⟨B y (r • u).1, hBy_A' (r • u).1 (r • u).2⟩ : A₁) = r • ⟨B y u.1, hBy_A'
              u.1 u.2⟩ := Subtype.ext (map_smul (B y) r u.1)
            simp only [RingHom.id_apply, h, map_smul, smul_eq_mul]; ring }
      have hBW_3_ψ : ∀ w : A', B w.1 E₃ = ψ w • E₂ := fun w ↦ by
        rw [hBW_3 w.1 w.2, (hBy_A'_formula w.1 w.2).1, smul_smul]
        change ((lam ^ 2)⁻¹ * (-lam⁻¹ * α₁ ⟨B y w.1, hBy_A' w.1 w.2⟩)) • f = (-(lam ^ 3)⁻¹ * α₁
          ⟨B y w.1, hBy_A' w.1 w.2⟩) • f; congr 1; field_simp [hlam_ne]
      have hψ_w₀_ne : ψ ⟨w₀, hw₀_A'⟩ ≠ 0 := fun h0 ↦ hByw₀_ne <| by
        have h1 : B w₀ E₃ = 0 := by rw [hBW_3_ψ ⟨w₀, hw₀_A'⟩, h0, zero_smul]
        rw [hBW_3 w₀ hw₀_A'] at h1
        exact (smul_eq_zero.mp h1).resolve_left (inv_ne_zero (pow_ne_zero 2 hlam_ne))
      let a₀ : P := (ψ ⟨w₀, hw₀_A'⟩)⁻¹ • w₀; have ha₀_A' : a₀ ∈ A' := A'.smul_mem _ hw₀_A'
      have hψ_a₀ : ψ ⟨a₀, ha₀_A'⟩ = 1 := by
        have h : (⟨a₀, ha₀_A'⟩ : A') = (ψ ⟨w₀, hw₀_A'⟩)⁻¹ • ⟨w₀, hw₀_A'⟩ := rfl
        rw [h, map_smul, smul_eq_mul, inv_mul_cancel₀ hψ_w₀_ne]
      let Z₀ : Submodule F P := (LinearMap.ker ψ).map A'.subtype
      have hZ₀_le_A' : Z₀ ≤ A' := Submodule.map_subtype_le A' (LinearMap.ker ψ)
      have hZ₀_dim : Module.finrank F Z₀ + 1 = Module.finrank F A' := finrank_map_ker_add_one ψ
        hψ_a₀
      have h4_le : 4 ≤ Module.finrank F P := by omega
      have hψ_Z₀ : ∀ z : P, (hz : z ∈ Z₀) → ψ ⟨z, hZ₀_le_A' hz⟩ = 0 := by
        rintro _ ⟨⟨_, _⟩, hker, rfl⟩; exact LinearMap.mem_ker.mp hker
      have hZ₀_ann : Z₀ ≤ annihilator B := fun z hz ↦ by
        have hBz3 : B z E₃ = 0 := by rw [hBW_3_ψ ⟨z, hZ₀_le_A' hz⟩, hψ_Z₀ z hz, zero_smul]
        rw [hBW_3 z (hZ₀_le_A' hz)] at hBz3
        have hyz := (smul_eq_zero.mp hBz3).resolve_left (inv_ne_zero (pow_ne_zero 2 hlam_ne))
        exact hann_of_cent z (hZ₀_le_A' hz) h23 (hcent_of_By_zero z (hZ₀_le_A' hz) hyz)
      have ha₀_1 : B a₀ E₁ = 0 := by
        change B a₀ (lam⁻¹ • e₁) = 0
        rw [map_smul, hB.skew a₀ e₁, hBe₁_A' a₀ ha₀_A', neg_zero, smul_zero]
      have ha₀_2 : B a₀ E₂ = 0 := hA₁_ab.isLieAbelian a₀ (hA'_le_A₁ ha₀_A') f hf_A₁
      have ha₀_3 : B a₀ E₃ = E₂ := by rw [hBW_3_ψ ⟨a₀, ha₀_A'⟩, hψ_a₀, one_smul]
      let lamM : Matrix (Fin 2) (Fin 2) F := !![1, 0; γ, 1]
      let muM : Matrix (Fin 2) (Fin 2) F := !![0, 0; 1, 0]
      have htr₁ : Matrix.trace lamM = 0 := by
        simp only [lamM, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (one_add_one_eq_two (R := F)).trans hchar
      have htr₂ : Matrix.trace muM = 0 := by
        simp only [muM, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
      have hcommM : lamM * muM = muM * lamM := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [lamM, muM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] <;> ring
      have hdetM : Matrix.det lamM ≠ 0 := by
        rw [Matrix.det_fin_two]; simp only [lamM, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, zero_mul, sub_zero]; exact one_ne_zero
      have hlinM : LinearIndependent F ![lamM, muM] := by
        rw [Fintype.linearIndependent_iff]; intro g hg i
        have h00 := congrFun (congrFun hg 0) 0; have h10 := congrFun (congrFun hg 1) 0
        simp only [Fin.sum_univ_two, lamM, muM, Matrix.add_apply, Matrix.smul_apply,
          Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, mul_one, mul_zero, add_zero] at h00 h10
        fin_cases i
        · exact h00
        · rw [h00, zero_mul, zero_add] at h10; exact h10
      let _ := LieAlgebra.Q4Lie.instLieRing htr₁ htr₂ hcommM
      let _ := LieAlgebra.Q4Lie.instLieAlgebra htr₁ htr₂ hcommM
      let k' := Module.finrank F P - 4; have hdimZ₀ : Module.finrank F Z₀ = k' := by omega
      let bZ₀ := Module.finBasisOfFinrankEq F Z₀ hdimZ₀
      have hZ₀_cent : Z₀ ≤ lieCenter B := hZ₀_ann.trans (annihilator_le_lieCenter B)
      let φ4Lin : LieAlgebra.Q4Prod F lamM muM k' →ₗ[F] hB.LieAlg :=
        { toFun := fun p ↦ ⟨p.1.toQ4.coords 0 • E₁ + p.1.toQ4.coords 1 • a₀ +
            p.1.toQ4.coords 2 • E₂ + p.1.toQ4.coords 3 • E₃ +
            (bZ₀.equivFun.symm p.2.coords : Z₀).1⟩
          map_add' := fun p q ↦ LiePart.ext <| by
            simp only [LiePart.add_val, Prod.fst_add, Prod.snd_add, LieAlgebra.Q4Lie.add_toQ4,
              LieAlgebra.Q4.add_coords, LieAlgebra.AbelianLie.add_coords, Pi.add_apply, map_add,
              Submodule.coe_add, add_smul]; abel
          map_smul' := fun r p ↦ LiePart.ext <| by
            simp only [RingHom.id_apply, LiePart.smul_val, Prod.smul_fst, Prod.smul_snd,
              LieAlgebra.Q4Lie.smul_toQ4, LieAlgebra.Q4.smul_coords,
              LieAlgebra.AbelianLie.smul_coords, Pi.smul_apply, smul_eq_mul, map_smul,
              Submodule.coe_smul_of_tower, mul_smul, smul_add] }
      have hφ4_inj : Function.Injective φ4Lin := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro p hp
        have hval : p.1.toQ4.coords 0 • E₁ + p.1.toQ4.coords 1 • a₀ + p.1.toQ4.coords 2 • E₂ +
          p.1.toQ4.coords 3 • E₃ + (bZ₀.equivFun.symm p.2.coords : Z₀).1 = 0 := congrArg
          LiePart.val (LinearMap.mem_ker.mp hp)
        let zp : Z₀ := bZ₀.equivFun.symm p.2.coords; let wsum := p.1.toQ4.coords 1 • a₀ + zp.1
        have hwsum_A' : wsum ∈ A' := A'.add_mem (A'.smul_mem _ ha₀_A') (hZ₀_le_A' zp.2)
        obtain ⟨hd0, hd2, hd3, hw0⟩ := hflag_zero (p.1.toQ4.coords 0) (p.1.toQ4.coords 2)
          (p.1.toQ4.coords 3) wsum hwsum_A' (by rw [← hval]; dsimp only [wsum, zp]; abel)
        have hd1 : p.1.toQ4.coords 1 = 0 := by
          have hψ0 := congrArg ψ (Subtype.ext hw0 : (p.1.toQ4.coords 1 • ⟨a₀, ha₀_A'⟩ + ⟨zp.1,
            hZ₀_le_A' zp.2⟩ : A') = 0)
          rw [map_add, map_smul, hψ_a₀, hψ_Z₀ zp.1 zp.2, map_zero, smul_eq_mul, mul_one,
            add_zero] at hψ0; exact hψ0
        have hzp0 : bZ₀.equivFun.symm p.2.coords = 0 := Subtype.ext (by
          change p.1.toQ4.coords 1 • a₀ + (bZ₀.equivFun.symm p.2.coords : Z₀).1 = 0 at hw0
          rwa [hd1, zero_smul, zero_add] at hw0)
        have hp2 : p.2 = 0 := LieAlgebra.AbelianLie.ext <| by
          rw [← bZ₀.equivFun.apply_symm_apply p.2.coords, hzp0, map_zero]; rfl
        refine (Submodule.mem_bot F).mpr (Prod.ext ?_ hp2); ext i; fin_cases i <;> assumption
      have hdim4_eq : Module.finrank F (LieAlgebra.Q4Prod F lamM muM k') = Module.finrank F
        hB.LieAlg := by
        rw [LieAlgebra.finrank_Q4Prod, LiePart.finrank_liePart]; omega
      have hφ4_surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim4_eq).mp
        hφ4_inj
      have h13_char2 : B E₁ E₃ = γ • E₂ + E₃ := by
        have hneg : -E₃ = E₃ := by
          rw [← neg_one_smul F E₃, show (-1 : F) = 1 by linear_combination -hchar, one_smul]
        rw [h13, sub_eq_add_neg, hneg]
      have hφ4_lie : ∀ p q : LieAlgebra.Q4Prod F lamM muM k', φ4Lin ⁅p, q⁆ = ⁅φ4Lin p, φ4Lin q⁆
        := fun p q ↦ by
          apply LiePart.ext
          let zp : Z₀ := bZ₀.equivFun.symm p.2.coords; let zq : Z₀ := bZ₀.equivFun.symm q.2.coords
          have hzp : ∀ u : P, B zp.1 u = 0 := mem_lieCenter_iff.mp (hZ₀_cent zp.2)
          have hzq : ∀ u : P, B u zq.1 = 0 := fun u ↦ by
            rw [hB.skew u zq.1, mem_lieCenter_iff.mp (hZ₀_cent zq.2) u, neg_zero]
          have hbr2 : ⁅p, q⁆.2.coords = 0 := rfl
          change ⁅p.1, q.1⁆.toQ4.coords 0 • E₁ + ⁅p.1, q.1⁆.toQ4.coords 1 • a₀ + ⁅p.1,
            q.1⁆.toQ4.coords 2 • E₂ + ⁅p.1, q.1⁆.toQ4.coords 3 • E₃ + (bZ₀.equivFun.symm ⁅p,
            q⁆.2.coords : Z₀).1 = B (p.1.toQ4.coords 0 • E₁ + p.1.toQ4.coords 1 • a₀ +
            p.1.toQ4.coords 2 • E₂ + p.1.toQ4.coords 3 • E₃ + zp.1) (q.1.toQ4.coords 0 • E₁ +
            q.1.toQ4.coords 1 • a₀ + q.1.toQ4.coords 2 • E₂ + q.1.toQ4.coords 3 • E₃ + zq.1)
          rw [hbr2, map_zero, Submodule.coe_zero, add_zero, map_add B, LinearMap.add_apply,
            hzp _, add_zero, map_add (B _), hzq _, add_zero]
          simp only [LieAlgebra.Q4Lie.bracket_toQ4, LieAlgebra.Q4Bracket_coords,
            LieAlgebra.Q4.bracketCoords_zero, LieAlgebra.Q4.bracketCoords_one,
            LieAlgebra.Q4.bracketCoords_two, LieAlgebra.Q4.bracketCoords_three, lamM, muM,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
            LinearMap.add_apply, LinearMap.smul_apply, hB.apply_self, hB.skew E₁ a₀,
            hB.skew E₂ a₀, hB.skew E₃ a₀, hB.skew E₂ E₁, hB.skew E₃ E₁, hB.skew E₃ E₂, ha₀_1,
            ha₀_2, ha₀_3, h12, h13_char2, h23, neg_zero, smul_zero, smul_neg, smul_add,
            smul_smul, one_mul, zero_mul, zero_smul, add_zero, zero_add]
          let p0 := p.1.toQ4.coords 0; let p1 := p.1.toQ4.coords 1
          let p2 := p.1.toQ4.coords 2; let p3 := p.1.toQ4.coords 3
          let q0 := q.1.toQ4.coords 0; let q1 := q.1.toQ4.coords 1
          let q2 := q.1.toQ4.coords 2; let q3 := q.1.toQ4.coords 3
          have hmid : (p2 * q3 - p3 * q2) • E₁ + ((p0 * q2 - p2 * q0 + γ * (p0 * q3 - p3 * q0)) +
            (p1 * q3 - p3 * q1)) • E₂ + (p0 * q3 - p3 * q0) • E₃ = (q3 * p2 - q2 * p3) • E₁ + (q2
            * p0 - q0 * p2 + q3 * (p0 * γ) - q0 * (p3 * γ) + q3 * p1 - q1 * p3) • E₂ + (q3 * p0 -
            q0 * p3) • E₃ := by
            congr 1; · congr 1 <;> (congr 1; ring)
            · congr 1; ring
          refine hmid.trans ?_
          simp only [p0, p1, p2, p3, q0, q1, q2, q3, add_smul, sub_smul]; abel
      let eL4 : hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q4Prod F lamM muM k' :=
        (LieEquiv.ofBijective { φ4Lin with map_lie' := fun {p q} ↦ hφ4_lie p q }
          ⟨hφ4_inj, hφ4_surj⟩).symm
      obtain ⟨hann_eq4, hfin_ann4, hbeta_eq4⟩ := annihilator_beta_of_lieEquiv hB hdimZ₀ hZ₀_ann
        eL4 (LieAlgebra.Q4Prod.finrank_center htr₁ htr₂ hcommM hdetM hlinM k')
        (LieAlgebra.Q4Prod.beta_eq htr₁ htr₂ hcommM hdetM hlinM k')
      exact ⟨hchar, h4_le, hann_eq4, by omega, by omega,
        not_lieIsSolvable_of_L1_triple hB hE₁_ne h12 h13 h23, γ, htr₁, htr₂, hcommM, ⟨eL4⟩⟩
/-- Away from characteristic `2`, non-Lie-ideal codimension-one subalgebra case. -/
theorem codimTwo_of_codimOne_not_isLieIdeal_of_two_ne_zero (hchar : (2 : F) ≠ 0) {B : P →ₗ[F] P
    →ₗ[F] P} (hB : IsPoissonBracket B) (hα : alpha F B + 2 = Module.finrank F P) {A B_sub :
    Submodule F P} (hA : IsAbelian B A) (hcodimA : Module.finrank F A + 2 = Module.finrank F P)
    (hB_sub : IsSubalgebra B B_sub) (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P)
    (hAB : A ≤ B_sub) (hnotLieI : ¬ IsLieIdeal B B_sub) : beta F B + 2 = Module.finrank F P ∨ (3
    ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧ Module.finrank F (annihilator B) + 3 =
    Module.finrank F P ∧ beta F B + 3 = Module.finrank F P ∧ ¬ LieAlgebra.IsSolvable hB.LieAlg ∧
    ∃ γ : F, Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F γ (Module.finrank F P - 3)) ∧ ((∀ x y
    : P, x * y = 0) ∨ (4 ≤ Module.finrank F P ∧ Nonempty (PoissonEquiv F B (PnBracket F γ
    (Module.finrank F P - 4)))))) := by
  exact (codimTwo_of_codimOne_not_isLieIdeal hB hα hA hcodimA hB_sub hcodimB hAB hnotLieI).elim
    Or.inl fun h ↦ h.elim Or.inr fun hQ4 ↦ absurd hQ4.1 hchar
/-- Combined codimension-one-subalgebra classification over an arbitrary field. -/
theorem codimTwo_of_exists_codimOne_isSubalgebra {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket
    B) (hα : alpha F B + 2 = Module.finrank F P) {A B_sub : Submodule F P} (hA : IsAbelian B A)
    (hcodimA : Module.finrank F A + 2 = Module.finrank F P) (hB_sub : IsSubalgebra B B_sub)
    (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P) (hAB : A ≤ B_sub) : (IsLieIdeal B
    B_sub ∧ LieAlgebra.derivedSeries F hB.LieAlg 3 = ⊥ ∧ (beta F B + 2 = Module.finrank F P ∨
    (IsIdeal B (subalgebraLieCenter B B_sub) ∧ IsAbelian B (subalgebraLieCenter B B_sub) ∧
    Module.finrank F (subalgebraLieCenter B B_sub) + 3 = Module.finrank F P ∧ IsAssocAbelian
    B_sub ∧ beta F B + 3 = Module.finrank F P))) ∨ (¬ IsLieIdeal B B_sub ∧ (beta F B + 2 =
    Module.finrank F P ∨ (3 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧ Module.finrank F
    (annihilator B) + 3 = Module.finrank F P ∧ beta F B + 3 = Module.finrank F P ∧ ¬
    LieAlgebra.IsSolvable hB.LieAlg ∧ ∃ γ : F, Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F γ
    (Module.finrank F P - 3)) ∧ ((∀ x y : P, x * y = 0) ∨ (4 ≤ Module.finrank F P ∧ Nonempty
    (PoissonEquiv F B (PnBracket F γ (Module.finrank F P - 4)))))) ∨ ((2 : F) = 0 ∧ 4 ≤
    Module.finrank F P ∧ annihilator B = lieCenter B ∧ Module.finrank F (annihilator B) + 4 =
    Module.finrank F P ∧ beta F B + 4 = Module.finrank F P ∧ ¬ LieAlgebra.IsSolvable hB.LieAlg ∧
    ∃ (γ : F) (htr₁ : Matrix.trace (!![1, 0; γ, 1] : Matrix (Fin 2) (Fin 2) F) = 0) (htr₂ :
    Matrix.trace (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) F) = 0) (hcomm : (!![1, 0; γ, 1] :
    Matrix (Fin 2) (Fin 2) F) * !![0, 0; 1, 0] = !![0, 0; 1, 0] * !![1, 0; γ, 1]),
          let _ := LieAlgebra.Q4Lie.instLieRing htr₁ htr₂ hcomm
          let _ := LieAlgebra.Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
          Nonempty (hB.LieAlg ≃ₗ⁅F⁆
            LieAlgebra.Q4Prod F !![1, 0; γ, 1] !![0, 0; 1, 0] (Module.finrank F P - 4))))) := by
  by_cases hLI : IsLieIdeal B B_sub
  · obtain ⟨hsolv, hdich⟩ := codimTwo_of_codimOne_isLieIdeal hB hα hA hcodimA hB_sub hcodimB hAB
      hLI; exact Or.inl ⟨hLI, hsolv, hdich⟩
  · exact Or.inr ⟨hLI,
      codimTwo_of_codimOne_not_isLieIdeal hB hα hA hcodimA hB_sub hcodimB hAB hLI⟩
/-- Combined codimension-one-subalgebra classification away from characteristic `2`. -/
theorem codimTwo_of_exists_codimOne_isSubalgebra_of_two_ne_zero (hchar : (2 : F) ≠ 0) {B : P
    →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) (hα : alpha F B + 2 = Module.finrank F P) {A B_sub
    : Submodule F P} (hA : IsAbelian B A) (hcodimA : Module.finrank F A + 2 = Module.finrank F P)
    (hB_sub : IsSubalgebra B B_sub) (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P)
    (hAB : A ≤ B_sub) : (IsLieIdeal B B_sub ∧ LieAlgebra.derivedSeries F hB.LieAlg 3 = ⊥ ∧ (beta
    F B + 2 = Module.finrank F P ∨ (IsIdeal B (subalgebraLieCenter B B_sub) ∧ IsAbelian B
    (subalgebraLieCenter B B_sub) ∧ Module.finrank F (subalgebraLieCenter B B_sub) + 3 =
    Module.finrank F P ∧ IsAssocAbelian B_sub ∧ beta F B + 3 = Module.finrank F P))) ∨ (¬
    IsLieIdeal B B_sub ∧ (beta F B + 2 = Module.finrank F P ∨ (3 ≤ Module.finrank F P ∧
    annihilator B = lieCenter B ∧ Module.finrank F (annihilator B) + 3 = Module.finrank F P ∧
    beta F B + 3 = Module.finrank F P ∧ ¬ LieAlgebra.IsSolvable hB.LieAlg ∧ ∃ γ : F, Nonempty
    (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F γ (Module.finrank F P - 3)) ∧ ((∀ x y : P, x * y = 0) ∨
    (4 ≤ Module.finrank F P ∧ Nonempty (PoissonEquiv F B (PnBracket F γ (Module.finrank F P -
    4)))))))) := by
  by_cases hLI : IsLieIdeal B B_sub
  · obtain ⟨hsolv, hdich⟩ := codimTwo_of_codimOne_isLieIdeal hB hα hA hcodimA hB_sub hcodimB hAB
      hLI; exact Or.inl ⟨hLI, hsolv, hdich⟩
  · exact Or.inr ⟨hLI, codimTwo_of_codimOne_not_isLieIdeal_of_two_ne_zero hchar hB hα hA hcodimA
      hB_sub hcodimB hAB hLI⟩
end Case2NotLieIdeal
section AlgClosedCodimTwo
variable {F P : Type*} [Field F] [IsAlgClosed F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [FiniteDimensional F P]
/-- Classification of Poisson algebras with `alpha F B + 2 = Module.finrank F P` over an
algebraically closed field of arbitrary characteristic. -/
theorem codimTwo_algClosed {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) (hα : alpha F B + 2
    = Module.finrank F P) : beta F B + 2 = Module.finrank F P ∨ (3 ≤ Module.finrank F P ∧
    annihilator B = lieCenter B ∧ Module.finrank F (annihilator B) + 3 = Module.finrank F P ∧
    beta F B + 3 = Module.finrank F P ∧ ¬ LieAlgebra.IsSolvable hB.LieAlg ∧ ∃ γ : F, Nonempty
    (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F γ (Module.finrank F P - 3)) ∧ ((∀ x y : P, x * y = 0) ∨
    (4 ≤ Module.finrank F P ∧ Nonempty (PoissonEquiv F B (PnBracket F γ (Module.finrank F P -
    4)))))) ∨ ((2 : F) = 0 ∧ 4 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧
    Module.finrank F (annihilator B) + 4 = Module.finrank F P ∧ beta F B + 4 = Module.finrank F P
    ∧ ¬ LieAlgebra.IsSolvable hB.LieAlg ∧ ∃ (γ : F) (htr₁ : Matrix.trace (!![1, 0; γ, 1] : Matrix
    (Fin 2) (Fin 2) F) = 0) (htr₂ : Matrix.trace (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) F) = 0)
    (hcomm : (!![1, 0; γ, 1] : Matrix (Fin 2) (Fin 2) F) * !![0, 0; 1, 0] = !![0, 0; 1, 0] *
    !![1, 0; γ, 1]),
          let _ := LieAlgebra.Q4Lie.instLieRing htr₁ htr₂ hcomm
          let _ := LieAlgebra.Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
          Nonempty (hB.LieAlg ≃ₗ⁅F⁆
            LieAlgebra.Q4Prod F !![1, 0; γ, 1] !![0, 0; 1, 0] (Module.finrank F P - 4))) := by
  obtain ⟨A, hA, hA_dim⟩ := exists_isAbelian_finrank_eq_alpha F B
  have hcodimA : Module.finrank F A + 2 = Module.finrank F P := by omega
  have hA_ne_top : A ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hcodimA; omega
  have hnot_max : ¬ IsMaximalSubalgebra B A := fun hmax ↦ by
    have h1 := finrank_add_one_eq_of_isMaximalSubalgebra_of_isAbelian hB hmax hA; omega
  have hex_B : ∃ B_sub : Submodule F P, IsSubalgebra B B_sub ∧ A ≤ B_sub ∧ B_sub ≠ A ∧ B_sub ≠ ⊤
    := by
    by_contra! hall; exact hnot_max ⟨hA.isSubalgebra, hA_ne_top,
      fun S hS hAS ↦ or_iff_not_imp_left.mpr (hall S hS hAS)⟩
  obtain ⟨B_sub, hB_sub, hAB, hBA_ne, hB_ne_top⟩ := hex_B
  have hlt₁ := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hAB hBA_ne.symm)
  have hlt₂ := Submodule.finrank_lt hB_ne_top
  have hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P := by omega
  by_cases hLI : IsLieIdeal B B_sub
  · exact Or.inl
      (beta_add_two_eq_of_codimOne_isLieIdeal_algClosed hB hα hA hcodimA hB_sub hcodimB hAB hLI)
  · exact codimTwo_of_codimOne_not_isLieIdeal hB hα hA hcodimA hB_sub hcodimB hAB hLI
/-- Classification of Poisson algebras with `alpha F B + 2 = Module.finrank F P` over an
algebraically closed field of characteristic `≠ 2`. -/
theorem codimTwo_algClosed_of_two_ne_zero (hchar : (2 : F) ≠ 0) {B : P →ₗ[F] P →ₗ[F] P} (hB :
    IsPoissonBracket B) (hα : alpha F B + 2 = Module.finrank F P) : beta F B + 2 = Module.finrank
    F P ∨ (3 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧ Module.finrank F (annihilator
    B) + 3 = Module.finrank F P ∧ beta F B + 3 = Module.finrank F P ∧ ¬ LieAlgebra.IsSolvable
    hB.LieAlg ∧ ∃ γ : F, Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F γ (Module.finrank F P -
    3)) ∧ ((∀ x y : P, x * y = 0) ∨ (4 ≤ Module.finrank F P ∧ Nonempty (PoissonEquiv F B
    (PnBracket F γ (Module.finrank F P - 4)))))) := by
  exact (codimTwo_algClosed hB hα).elim Or.inl fun h ↦ h.elim Or.inr fun hQ4 ↦ absurd hQ4.1 hchar
/-- Subtracted-dimension form of `codimTwo_algClosed_of_two_ne_zero`. -/
theorem codimTwo_algClosed_of_two_ne_zero_sub (hchar : (2 : F) ≠ 0) {B : P →ₗ[F] P →ₗ[F] P} (hB :
    IsPoissonBracket B) (hα : alpha F B = Module.finrank F P - 2) : beta F B = Module.finrank F P
    - 2 ∨ (3 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧ Module.finrank F (annihilator
    B) = Module.finrank F P - 3 ∧ beta F B = Module.finrank F P - 3 ∧ ¬ LieAlgebra.IsSolvable
    hB.LieAlg ∧ ∃ γ : F, Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.L1Prod F γ (Module.finrank F P -
    3)) ∧ ((∀ x y : P, x * y = 0) ∨ (4 ≤ Module.finrank F P ∧ Nonempty (PoissonEquiv F B
    (PnBracket F γ (Module.finrank F P - 4)))))) := by
  by_cases hge2 : 2 ≤ Module.finrank F P
  · rcases codimTwo_algClosed_of_two_ne_zero hchar hB (by omega) with hβ2 | hL1
    · exact Or.inl (by omega)
    · obtain ⟨h3, hann, hdim, hβ3, hns, hrest⟩ := hL1
      exact Or.inr ⟨h3, hann, by omega, by omega, hns, hrest⟩
  · have hle := beta_le_alpha F B; exact Or.inl (by omega)
/-- Over an algebraically closed field of arbitrary characteristic, if `alpha F B + 2 =
Module.finrank F P` and `hB.LieAlg` is solvable, then `beta = n - 2`. -/
theorem beta_add_two_eq_of_alpha_add_two_eq_of_lieIsSolvable {B : P →ₗ[F] P →ₗ[F] P} (hB :
    IsPoissonBracket B) (hsol : LieAlgebra.IsSolvable hB.LieAlg) (hα : alpha F B + 2 =
    Module.finrank F P) : beta F B + 2 = Module.finrank F P := by
  exact (codimTwo_algClosed hB hα).elim id fun h ↦ h.elim (fun hL1 ↦ absurd hsol hL1.2.2.2.2.1)
    fun hQ4 ↦ absurd hsol hQ4.2.2.2.2.2.1
/-- Subtracted-dimension form of `beta_add_two_eq_of_alpha_add_two_eq_of_lieIsSolvable`. -/
theorem beta_eq_sub_two_of_alpha_eq_sub_two_of_lieIsSolvable {B : P →ₗ[F] P →ₗ[F] P} (hB :
    IsPoissonBracket B) (hsol : LieAlgebra.IsSolvable hB.LieAlg) (hα : alpha F B = Module.finrank
    F P - 2) : beta F B = Module.finrank F P - 2 := by
  by_cases hge2 : 2 ≤ Module.finrank F P
  · have hβ := beta_add_two_eq_of_alpha_add_two_eq_of_lieIsSolvable hB hsol (by omega); omega
  · have hle := beta_le_alpha F B; omega
end AlgClosedCodimTwo
section PropAcod2
private lemma map_lieDerivedSeries_succ_le' {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B) {k : ℕ} {U W : Submodule R P}
    (hk : (LieAlgebra.derivedSeries R hB.LieAlg k).toSubmodule.map
    LiePart.toLinearEquiv.toLinearMap ≤ U) (hUW : ∀ u ∈ U, ∀ v ∈ U, B u v ∈ W) :
    (LieAlgebra.derivedSeries R hB.LieAlg (k + 1)).toSubmodule.map
    LiePart.toLinearEquiv.toLinearMap ≤ W := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  exact hUW x.val (hk (Submodule.mem_map_of_mem hx)) y.val (hk (Submodule.mem_map_of_mem hy))
private lemma lieIsSolvable_of_isLieIdeal_codim_two {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [FiniteDimensional F P] {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B) {I :
    Submodule F P} (hLI : IsLieIdeal B I) (hLAb : IsLieAbelian B I) (hcodim : Module.finrank F I
    + 2 = Module.finrank F P) : LieAlgebra.IsSolvable hB.LieAlg := by
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hcodim; omega
  obtain ⟨u, -, hu_notI⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hI_ne_top)
  have hu_ne : u ≠ 0 := fun h0 ↦ hu_notI (h0 ▸ I.zero_mem); let S := I ⊔ Submodule.span F {u}
  have hS_dim : Module.finrank F S + 1 = Module.finrank F P := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq I (Submodule.span F {u})
    rw [show I ⊔ Submodule.span F {u} = S from rfl, (disjoint_span_of_notMem hu_notI).eq_bot,
      finrank_bot, add_zero, finrank_span_singleton hu_ne] at hgrass; omega
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hS_dim; omega
  obtain ⟨v, -, hv_notS⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hS_ne_top)
  have htopP := sup_span_eq_top_of_codim_one hS_dim hv_notS; let W := I ⊔ Submodule.span F {B u v}
  have hSS_I : ∀ s₁ ∈ S, ∀ s₂ ∈ S, B s₁ s₂ ∈ I := fun s₁ hs₁ s₂ hs₂ ↦ bilin_sup_span_mem B (fun
    a₁ ha₁ a₂ _ ↦ (hLI a₁ ha₁ a₂).1) (fun a ha ↦ hLI a ha u) ((hB.apply_self u) ▸ I.zero_mem) hs₁
    hs₂
  have hSv_W : ∀ s ∈ S, B s v ∈ W ∧ B v s ∈ W := fun s hs ↦ by
    have hsv : B s v ∈ W := by
      rcases exists_mem_add_smul rfl hs with ⟨a, ha, cu, rfl⟩
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      exact W.add_mem (Submodule.mem_sup_left (hLI a ha v).1) (Submodule.mem_sup_right
        (Submodule.mem_span_singleton.mpr ⟨cu, rfl⟩))
    exact ⟨hsv, by rw [hB.skew v s]; exact W.neg_mem hsv⟩
  have hPP_W : ∀ x y : P, B x y ∈ W := fun x y ↦ bilin_sup_span_mem B (fun s₁ hs₁ s₂ hs₂ ↦
    Submodule.mem_sup_left (hSS_I s₁ hs₁ s₂ hs₂)) hSv_W ((hB.apply_self v) ▸ W.zero_mem) (htopP ▸
    Submodule.mem_top) (htopP ▸ Submodule.mem_top)
  have hWW_I : ∀ w₁ ∈ W, ∀ w₂ ∈ W, B w₁ w₂ ∈ I := fun w₁ hw₁ w₂ hw₂ ↦ bilin_sup_span_mem B (fun
    a₁ ha₁ a₂ _ ↦ (hLI a₁ ha₁ a₂).1) (fun a ha ↦ hLI a ha (B u v)) ((hB.apply_self (B u v)) ▸
    I.zero_mem) hw₁ hw₂
  have h0 : (LieAlgebra.derivedSeries F hB.LieAlg 0).toSubmodule.map
    LiePart.toLinearEquiv.toLinearMap ≤ ⊤ := le_top
  have h1 := map_lieDerivedSeries_succ_le' hB h0 (W := W) fun x _ y _ ↦ hPP_W x y
  have h2 := map_lieDerivedSeries_succ_le' hB h1 (W := I) hWW_I
  have h3 := map_lieDerivedSeries_succ_le' hB h2 (W := ⊥) fun a₁ ha₁ a₂ ha₂ ↦ (Submodule.mem_bot
    F).mpr (hLAb a₁ ha₁ a₂ ha₂)
  refine (LieAlgebra.isSolvable_iff F hB.LieAlg).mpr ⟨3, ?_⟩
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule, eq_bot_iff]; intro z hz
  exact LiePart.ext ((Submodule.mem_bot F).mp (h3 (Submodule.mem_map_of_mem (f :=
    LiePart.toLinearEquiv.toLinearMap) hz)))
private noncomputable def lieEquivProdFst {R L₁ L₂ M : Type*} [CommRing R] [LieRing L₁]
    [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [LieRing M] [LieAlgebra R M] (e : L₁ ≃ₗ⁅R⁆
    L₂) : (L₁ × M) ≃ₗ⁅R⁆ (L₂ × M) where
  toFun p := (e p.1, p.2); invFun q := (e.symm q.1, q.2)
  left_inv p := Prod.ext (e.symm_apply_apply p.1) rfl
  right_inv q := Prod.ext (e.apply_symm_apply q.1) rfl
  map_add' p q := Prod.ext (e.map_add p.1 q.1) rfl
  map_smul' r p := Prod.ext (e.map_smul r p.1) rfl
  map_lie' {p q} := Prod.ext (e.map_lie (x := p.1) (y := q.1)) rfl
/-- Over an algebraically closed field of characteristic `≠ 2`, every non-trivial
finite-dimensional Poisson algebra with a codimension-two abelian subalgebra either has solvable
underlying Lie algebra or satisfies `P_L ≃ 𝔰𝔩₂(F) ⊕ F^{n-3}` and `P ≅ 𝔭ₙ(0)`. -/
theorem acod2_of_isAlgClosed {F P : Type*} [Field F] [IsAlgClosed F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [FiniteDimensional F P] (hchar : (2 : F) ≠ 0) {B : P →ₗ[F]
    P →ₗ[F] P} (hB : IsPoissonBracket B) (hnt : IsNonTrivial B) {A : Submodule F P} (hA :
    IsAbelian B A) (hcodim : Module.finrank F A + 2 = Module.finrank F P) : LieAlgebra.IsSolvable
    hB.LieAlg ∨ (4 ≤ Module.finrank F P ∧ Nonempty (hB.LieAlg ≃ₗ⁅F⁆ (LieAlgebra.SpecialLinear.sl
    (Fin 2) F × LieAlgebra.AbelianLie F (Module.finrank F P - 3))) ∧ Nonempty (PoissonEquiv F B
    (PnBracket F 0 (Module.finrank F P - 4)))) := by
  have hle₁ := finrank_le_alpha F hA; have hle₂ := alpha_le_finrank F B
  have hcases : alpha F B = Module.finrank F P ∨ alpha F B + 1 = Module.finrank F P ∨ alpha F B +
    2 = Module.finrank F P := by omega
  rcases hcases with hα0 | hα1 | hα2
  · obtain ⟨M, hM_ab, hM_dim⟩ := exists_isAbelian_finrank_eq_alpha F B
    have hM_top : M = ⊤ := Submodule.eq_top_of_finrank_eq (hM_dim.trans hα0)
    obtain ⟨⟨x, y, hxy⟩, -⟩ := hnt
    exact absurd (hM_ab.isAssocAbelian x (hM_top ▸ Submodule.mem_top) y (hM_top ▸
      Submodule.mem_top)) hxy
  · obtain ⟨M, hM_ab, hM_dim⟩ := exists_isAbelian_finrank_eq_alpha F B
    exact Or.inl (lieIsSolvable_of_isSolvable hB
      (isSolvable_of_isNonTrivial_of_isAbelian_codim_one hB hnt hM_ab (by omega)))
  · rcases codimTwo_algClosed_of_two_ne_zero hchar hB hα2 with hβ2 | hL1
    · obtain ⟨I, hI_ideal, hI_ab, hI_dim⟩ := exists_isIdeal_finrank_eq_beta F B
      exact Or.inl (lieIsSolvable_of_isLieIdeal_codim_two hB hI_ideal.isLieIdeal
        hI_ab.isLieAbelian (by omega))
    · obtain ⟨-, -, -, -, -, γ, ⟨eL⟩, hmul0 | ⟨h4, ⟨eP⟩⟩⟩ := hL1
      · obtain ⟨⟨x, y, hxy⟩, -⟩ := hnt; exact absurd (hmul0 x y) hxy
      · exact Or.inr ⟨h4, ⟨eL.trans (lieEquivProdFst (LieAlgebra.L1.equivSl2 γ hchar))⟩,
          ⟨eP.trans (Pn.equivZero γ (Module.finrank F P - 4) hchar)⟩⟩
/-- Every non-trivial finite-dimensional complex Poisson algebra with a codimension-two abelian
subalgebra either has solvable Lie part or satisfies `P_L ≃ 𝔰𝔩₂(ℂ) ⊕ ℂ^{n-3}` and `P ≅ 𝔭ₙ(0)`. -/
theorem acod2_complex {P : Type*} [NonUnitalCommRing P] [Module ℂ P] [IsScalarTower ℂ P P]
    [FiniteDimensional ℂ P] {B : P →ₗ[ℂ] P →ₗ[ℂ] P} (hB : IsPoissonBracket B) (hnt : IsNonTrivial
    B) {A : Submodule ℂ P} (hA : IsAbelian B A) (hcodim : Module.finrank ℂ A + 2 = Module.finrank
    ℂ P) : LieAlgebra.IsSolvable hB.LieAlg ∨ (4 ≤ Module.finrank ℂ P ∧ Nonempty (hB.LieAlg ≃ₗ⁅ℂ⁆
    (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ × LieAlgebra.AbelianLie ℂ (Module.finrank ℂ P - 3))) ∧
    Nonempty (PoissonEquiv ℂ B (PnBracket ℂ 0 (Module.finrank ℂ P - 4)))) :=
  acod2_of_isAlgClosed two_ne_zero hB hnt hA hcodim
end PropAcod2
end PoissonAlgebra
namespace LieAlgebra
/-- Over an algebraically closed field of arbitrary characteristic, every finite-dimensional
solvable Lie algebra `L` with `alpha F L + 2 = Module.finrank F L` has `beta = n - 2`. -/
theorem beta_add_two_eq_of_alpha_add_two_eq_of_isSolvable (F : Type*) [Field F] [IsAlgClosed F]
    {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsSolvable L]
    (hα : alpha F L + 2 = Module.finrank F L) : beta F L + 2 = Module.finrank F L := by
  have hB := isPoissonBracket_bracketOnZeroMul F (L := L)
  have hsolL := PoissonAlgebra.lieIsSolvable_of_isSolvable hB ((isSolvable_zeroMul_iff F (L :=
    L)).mpr inferInstance)
  have hβ := PoissonAlgebra.beta_add_two_eq_of_alpha_add_two_eq_of_lieIsSolvable hB hsolL
    (by rw [alpha_zeroMul_eq F (L := L), PoissonAlgebra.ZeroMul.finrank_eq]; exact hα)
  rwa [beta_zeroMul_eq F (L := L), PoissonAlgebra.ZeroMul.finrank_eq] at hβ
/-- Subtracted-dimension variant for solvable Lie algebras with `alpha = finrank - 2`. -/
theorem beta_eq_sub_two_of_alpha_eq_sub_two_of_isSolvable (F : Type*) [Field F] [IsAlgClosed F]
    {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsSolvable L]
    (hα : alpha F L = Module.finrank F L - 2) : beta F L = Module.finrank F L - 2 := by
  have hB := isPoissonBracket_bracketOnZeroMul F (L := L)
  have hsolL := PoissonAlgebra.lieIsSolvable_of_isSolvable hB ((isSolvable_zeroMul_iff F (L :=
    L)).mpr inferInstance)
  have hβ := PoissonAlgebra.beta_eq_sub_two_of_alpha_eq_sub_two_of_lieIsSolvable hB hsolL
    (by rw [alpha_zeroMul_eq F (L := L), PoissonAlgebra.ZeroMul.finrank_eq]; exact hα)
  rwa [beta_zeroMul_eq F (L := L), PoissonAlgebra.ZeroMul.finrank_eq] at hβ
end LieAlgebra
end Papers.arxiv_2405_05859
