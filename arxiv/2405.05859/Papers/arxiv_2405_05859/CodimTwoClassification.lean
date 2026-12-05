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

public import Papers.arxiv_2405_05859.CharTwoCounterexamples
public import Papers.arxiv_2405_05859.CodimTwoMaximal
public import Papers.arxiv_2405_05859.CodimTwoSubalgebraCase2

/-!
# General Codimension-Two Classification for Poisson and Lie Algebras

Synthesis of the codimension-one-subalgebra classification and the maximal-subalgebra classification
for finite-dimensional Poisson algebras and Lie algebras over arbitrary fields with
`alpha = finrank - 2`, proved under standard Lean axioms.

## Main declarations

- `PoissonAlgebra.codimTwo_classification`, `PoissonAlgebra.codimTwo_classification_sub`:
  general codimension-two classification for Poisson algebras over arbitrary fields of any
  characteristic.
- `PoissonAlgebra.codimTwo_classification_of_two_ne_zero`,
  `PoissonAlgebra.codimTwo_classification_of_two_ne_zero_sub`:
  general codimension-two classification for Poisson algebras over fields of characteristic `≠ 2`.
- `LieAlgebra.codimTwo_classification`, `LieAlgebra.codimTwo_classification_sub`,
  `LieAlgebra.codimTwo_classification_of_two_ne_zero`,
  `LieAlgebra.codimTwo_classification_of_two_ne_zero_sub`:
  corresponding codimension-two classification corollaries for finite-dimensional Lie algebras.

## Source correspondence

- Section 4.2, General Codimension-Two Theorem (`main.tex` L599–609):
  `PoissonAlgebra.codimTwo_classification`, `PoissonAlgebra.codimTwo_classification_sub`,
  `PoissonAlgebra.codimTwo_classification_of_two_ne_zero`,
  `PoissonAlgebra.codimTwo_classification_of_two_ne_zero_sub`.
- Section 4.2, Lie Algebra Codimension-Two Corollary (`main.tex` L615–622):
  `LieAlgebra.codimTwo_classification`, `LieAlgebra.codimTwo_classification_sub`,
  `LieAlgebra.codimTwo_classification_of_two_ne_zero`,
  `LieAlgebra.codimTwo_classification_of_two_ne_zero_sub`.

## Formalization notes

- In characteristic `2`, when the codimension-two abelian subalgebra `A` is contained in a
  codimension-one subalgebra `B` that is not a Lie ideal (`main.tex` L472–473), the Lie algebra can
  be `𝔮₄(I₂ + γ E₂₁, E₂₁) ⊕ F^{n-4}` (`beta = n - 4`), where `m = E₂₁` has reducible characteristic
  polynomial `X²`. Over `ZMod 2`, no traceless `2 × 2` matrix has irreducible characteristic
  polynomial (`PoissonAlgebra.counterexample_lPACODIM2a_and_general_zmod2`). Case (3) of
  `PoissonAlgebra.codimTwo_classification` and `LieAlgebra.codimTwo_classification` includes both
  the irreducible-`charpoly` maximal-subalgebra branch and this reducible outer-derivation branch,
  while away from characteristic `2` Case (3) is vacuous.
-/

public section

namespace Papers.arxiv_2405_05859

private noncomputable def prodFstLieEquiv {R L₁ L₂ M : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    [LieRing M] [LieAlgebra R M] (e : L₁ ≃ₗ⁅R⁆ L₂) : (L₁ × M) ≃ₗ⁅R⁆ (L₂ × M) where
  toFun p := (e p.1, p.2)
  invFun q := (e.symm q.1, q.2)
  left_inv p := Prod.ext (e.symm_apply_apply p.1) rfl
  right_inv q := Prod.ext (e.apply_symm_apply q.1) rfl
  map_add' p q := Prod.ext (e.map_add p.1 q.1) rfl
  map_smul' r p := Prod.ext (e.map_smul r p.1) rfl
  map_lie' {p q} := Prod.ext (e.map_lie (x := p.1) (y := q.1)) rfl

private lemma map_derivedSeries_lieEquiv {F L₁ L₂ : Type*} [Field F]
    [LieRing L₁] [LieAlgebra F L₁] [LieRing L₂] [LieAlgebra F L₂]
    (e : L₁ ≃ₗ⁅F⁆ L₂) (k : ℕ) :
    (_root_.LieAlgebra.derivedSeries F L₁ k).toSubmodule.map e.toLinearEquiv.toLinearMap =
      (_root_.LieAlgebra.derivedSeries F L₂ k).toSubmodule := by
  induction k with
  | zero =>
    change (⊤ : Submodule F L₁).map e.toLinearEquiv.toLinearMap = ⊤
    rw [Submodule.map_top, LinearEquiv.range]
  | succ k ih =>
    rw [_root_.LieAlgebra.derivedSeries_def, _root_.LieAlgebra.derivedSeriesOfIdeal_succ,
      _root_.LieAlgebra.derivedSeries_def, _root_.LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span', LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.map_span]
    congr 1; ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      have hx0 : x ∈ (_root_.LieAlgebra.derivedSeries F L₁ k).toSubmodule := hx
      have hy0 : y ∈ (_root_.LieAlgebra.derivedSeries F L₁ k).toSubmodule := hy
      have hx' : e x ∈ (_root_.LieAlgebra.derivedSeries F L₂ k).toSubmodule :=
        ih ▸ Submodule.mem_map_of_mem hx0
      have hy' : e y ∈ (_root_.LieAlgebra.derivedSeries F L₂ k).toSubmodule :=
        ih ▸ Submodule.mem_map_of_mem hy0
      exact ⟨e x, hx', e y, hy', (e.map_lie (x := x) (y := y)).symm⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      have hu0 : u ∈ (_root_.LieAlgebra.derivedSeries F L₂ k).toSubmodule := hu
      have hv0 : v ∈ (_root_.LieAlgebra.derivedSeries F L₂ k).toSubmodule := hv
      rcases Submodule.mem_map.mp (ih.symm ▸ hu0) with ⟨x, hx, rfl⟩
      rcases Submodule.mem_map.mp (ih.symm ▸ hv0) with ⟨y, hy, rfl⟩
      exact ⟨⁅x, y⁆, ⟨x, hx, y, hy, rfl⟩, e.map_lie (x := x) (y := y)⟩

private lemma derivedSeries_eq_bot_of_lieEquiv {F L₁ L₂ : Type*} [Field F]
    [LieRing L₁] [LieAlgebra F L₁] [LieRing L₂] [LieAlgebra F L₂]
    (e : L₁ ≃ₗ⁅F⁆ L₂) {k : ℕ}
    (h : _root_.LieAlgebra.derivedSeries F L₁ k = ⊥) :
    _root_.LieAlgebra.derivedSeries F L₂ k = ⊥ := by
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule,
    ← map_derivedSeries_lieEquiv e k, h, LieSubmodule.bot_toSubmodule, Submodule.map_bot]

private noncomputable def centerLinearEquiv {F L₁ L₂ : Type*} [Field F]
    [LieRing L₁] [LieAlgebra F L₁] [LieRing L₂] [LieAlgebra F L₂]
    (e : L₁ ≃ₗ⁅F⁆ L₂) :
    _root_.LieAlgebra.center F L₁ ≃ₗ[F] _root_.LieAlgebra.center F L₂ where
  toFun u := ⟨e u.1, fun z ↦ by
    have h := congrArg e (u.2 (e.symm z))
    rwa [map_zero, e.map_lie, e.apply_symm_apply] at h⟩
  invFun v := ⟨e.symm v.1, fun x ↦ by
    have h := congrArg e.symm (v.2 (e x))
    rwa [map_zero, e.symm.map_lie, e.symm_apply_apply] at h⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.apply_symm_apply v.1)
  map_add' u v := Subtype.ext (e.map_add u.1 v.1)
  map_smul' r u := Subtype.ext (e.map_smul r u.1)

private lemma finrank_center_congr {F L₁ L₂ : Type*} [Field F]
    [LieRing L₁] [LieAlgebra F L₁] [LieRing L₂] [LieAlgebra F L₂]
    (e : L₁ ≃ₗ⁅F⁆ L₂) :
    Module.finrank F (_root_.LieAlgebra.center F L₁) =
      Module.finrank F (_root_.LieAlgebra.center F L₂) :=
  (centerLinearEquiv e).finrank_eq

namespace PoissonAlgebra

/-- General codimension-two classification for finite-dimensional non-unital Poisson algebras over
an arbitrary field `F` of any characteristic when `alpha F B + 2 = Module.finrank F P`. -/
theorem codimTwo_classification {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [FiniteDimensional F P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B + 2 = Module.finrank F P) :
    beta F B + 2 = Module.finrank F P ∨
      (LieAlgebra.derivedSeries F hB.LieAlg 3 = ⊥ ∧ beta F B + 3 ≤ Module.finrank F P) ∨
      (3 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧
        IsIdeal B (annihilator B) ∧ IsAbelian B (annihilator B) ∧
        Module.finrank F (annihilator B) + 3 = Module.finrank F P ∧
        beta F B + 3 = Module.finrank F P ∧
        ∃ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
          Matrix.det lam ≠ 0 ∧
          (let _ := LieAlgebra.Q3Lie.instLieRing htr
           let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
           Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q3Prod F lam (Module.finrank F P - 3)))) ∨
      ((2 : F) = 0 ∧ 4 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧
        IsIdeal B (annihilator B) ∧ IsAbelian B (annihilator B) ∧
        Module.finrank F (annihilator B) + 4 = Module.finrank F P ∧
        beta F B + 4 = Module.finrank F P ∧
        ∃ (m lam mu : Matrix (Fin 2) (Fin 2) F) (htr₁ : Matrix.trace lam = 0)
            (htr₂ : Matrix.trace mu = 0) (hcomm : lam * mu = mu * lam),
          Matrix.trace m = 0 ∧
          m ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} ∧
          Matrix.det lam ≠ 0 ∧ LinearIndependent F ![lam, mu] ∧
          lam ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          mu ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          (Irreducible m.charpoly ∨
            (∃ γ : F, lam = LieAlgebra.Q4Lie.charTwoOuterLam F γ ∧
              mu = LieAlgebra.Q4Lie.charTwoOuterMu F ∧
              m = LieAlgebra.Q4Lie.charTwoOuterMu F)) ∧
          (let _ := LieAlgebra.Q4Lie.instLieRing htr₁ htr₂ hcomm
           let _ := LieAlgebra.Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
           Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q4Prod F lam mu (Module.finrank F P - 4)))) := by
  obtain ⟨A, hA, hA_dim⟩ := exists_isAbelian_finrank_eq_alpha F B
  have hcodimA : Module.finrank F A + 2 = Module.finrank F P := by omega
  by_cases hmax : IsMaximalSubalgebra B A
  · rcases codimTwo_of_isMaximalSubalgebra hB hα hmax hA hcodimA with
      hβ2 | ⟨hds, hβ3⟩ | ⟨h3, hann, hdimA, hβ3, lam, htr, _, hdet, heqv⟩ |
      ⟨hc2, h4, hann, hdimA, hβ4, m, lam, mu, htr₁, htr₂, hcomm,
        htr_m, hirr_m, hm_not_one, hdet, hlin, hlam_sp, hmu_sp, heqv⟩
    · exact Or.inl hβ2
    · exact Or.inr (Or.inl ⟨hds, hβ3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h3, hann, isIdeal_annihilator hB, isAbelian_annihilator B,
        hdimA, hβ3, lam, htr, hdet, heqv⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hc2, h4, hann, isIdeal_annihilator hB,
        isAbelian_annihilator B, hdimA, hβ4, m, lam, mu, htr₁, htr₂, hcomm, htr_m, hm_not_one,
        hdet, hlin, hlam_sp, hmu_sp, Or.inl hirr_m, heqv⟩))
  · have hA_ne_top : A ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hcodimA; omega
    have hex_B : ∃ B_sub : Submodule F P,
        IsSubalgebra B B_sub ∧ A ≤ B_sub ∧ B_sub ≠ A ∧ B_sub ≠ ⊤ := by
      by_contra! hall
      exact hmax ⟨hA.isSubalgebra, hA_ne_top,
        fun S hS hAS ↦ or_iff_not_imp_left.mpr (hall S hS hAS)⟩
    obtain ⟨B_sub, hB_sub, hAB, hBA_ne, hB_ne_top⟩ := hex_B
    have hlt₁ := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hAB hBA_ne.symm)
    have hlt₂ := Submodule.finrank_lt hB_ne_top
    have hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P := by omega
    rcases codimTwo_of_exists_codimOne_isSubalgebra hB hα hA hcodimA hB_sub hcodimB hAB with
      ⟨_, hds, hβ2 | ⟨_, _, _, _, hβ3⟩⟩ |
      ⟨_, hβ2 | ⟨h3, hann, hdimA, hβ3, _, γ, ⟨eL1⟩, _⟩ |
        ⟨hc2, h4, hann, hdimA, hβ4, _, γ, htr₁, htr₂, hcomm, ⟨eQ4⟩⟩⟩
    · exact Or.inl hβ2
    · exact Or.inr (Or.inl ⟨hds, by omega⟩)
    · exact Or.inl hβ2
    · let lam := LieAlgebra.L1.q3Mat γ
      have htr : Matrix.trace lam = 0 := LieAlgebra.L1.trace_q3Mat γ
      have hdet : Matrix.det lam ≠ 0 := by
        rw [LieAlgebra.L1.det_q3Mat]; exact neg_ne_zero.mpr one_ne_zero
      let _ := LieAlgebra.Q3Lie.instLieRing htr
      let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
      let eqvQ3 : hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q3Prod F lam (Module.finrank F P - 3) :=
        eL1.trans (prodFstLieEquiv (LieAlgebra.L1.equivQ3Lie γ))
      exact Or.inr (Or.inr (Or.inl ⟨h3, hann, isIdeal_annihilator hB, isAbelian_annihilator B,
        hdimA, hβ3, lam, htr, hdet, ⟨eqvQ3⟩⟩))
    · let m := LieAlgebra.Q4Lie.charTwoOuterMu F
      let lam := LieAlgebra.Q4Lie.charTwoOuterLam F γ
      have hmu_sp : m ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) :=
        Submodule.subset_span (by simp)
      refine Or.inr (Or.inr (Or.inr ⟨hc2, h4, hann, isIdeal_annihilator hB,
        isAbelian_annihilator B, hdimA, hβ4, m, lam, m, htr₁, htr₂, hcomm,
        LieAlgebra.Q4Lie.trace_charTwoOuterMu F,
        LieAlgebra.Q4Lie.charTwoOuterMu_notMem_span_one,
        by rw [LieAlgebra.Q4Lie.det_charTwoOuterLam]; exact one_ne_zero,
        LieAlgebra.Q4Lie.linearIndependent_charTwoOuter γ,
        LieAlgebra.Q4Lie.charTwoOuterLam_mem_span γ, hmu_sp,
        Or.inr ⟨γ, rfl, rfl, rfl⟩, ⟨eQ4⟩⟩))

/-- Subtracted-dimension form of `PoissonAlgebra.codimTwo_classification` when
`alpha F B = Module.finrank F P - 2`. -/
theorem codimTwo_classification_sub {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [FiniteDimensional F P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B = Module.finrank F P - 2) :
    beta F B = Module.finrank F P - 2 ∨
      (3 ≤ Module.finrank F P ∧ LieAlgebra.derivedSeries F hB.LieAlg 3 = ⊥ ∧
        beta F B ≤ Module.finrank F P - 3) ∨
      (3 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧
        IsIdeal B (annihilator B) ∧ IsAbelian B (annihilator B) ∧
        Module.finrank F (annihilator B) = Module.finrank F P - 3 ∧
        beta F B = Module.finrank F P - 3 ∧
        ∃ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
          Matrix.det lam ≠ 0 ∧
          (let _ := LieAlgebra.Q3Lie.instLieRing htr
           let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
           Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q3Prod F lam (Module.finrank F P - 3)))) ∨
      ((2 : F) = 0 ∧ 4 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧
        IsIdeal B (annihilator B) ∧ IsAbelian B (annihilator B) ∧
        Module.finrank F (annihilator B) = Module.finrank F P - 4 ∧
        beta F B = Module.finrank F P - 4 ∧
        ∃ (m lam mu : Matrix (Fin 2) (Fin 2) F) (htr₁ : Matrix.trace lam = 0)
            (htr₂ : Matrix.trace mu = 0) (hcomm : lam * mu = mu * lam),
          Matrix.trace m = 0 ∧
          m ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} ∧
          Matrix.det lam ≠ 0 ∧ LinearIndependent F ![lam, mu] ∧
          lam ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          mu ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          (Irreducible m.charpoly ∨
            (∃ γ : F, lam = LieAlgebra.Q4Lie.charTwoOuterLam F γ ∧
              mu = LieAlgebra.Q4Lie.charTwoOuterMu F ∧
              m = LieAlgebra.Q4Lie.charTwoOuterMu F)) ∧
          (let _ := LieAlgebra.Q4Lie.instLieRing htr₁ htr₂ hcomm
           let _ := LieAlgebra.Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
           Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q4Prod F lam mu (Module.finrank F P - 4)))) := by
  by_cases hge2 : 2 ≤ Module.finrank F P
  · rcases codimTwo_classification hB (by omega) with
      hβ2 | ⟨hds, hβ3⟩ | ⟨h3, hann, hId, hAb, hdim, hβ3, hex⟩ |
      ⟨hc2, h4, hann, hId, hAb, hdim, hβ4, hex⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, hds, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h3, hann, hId, hAb, by omega, by omega, hex⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hc2, h4, hann, hId, hAb, by omega, by omega, hex⟩))
  · have hle := beta_le_alpha F B; exact Or.inl (by omega)

/-- Over any field `F` of characteristic `≠ 2`, every finite-dimensional Poisson algebra with
`alpha F B + 2 = Module.finrank F P` satisfies `beta = n - 2`, or has `3`-step solvable Lie part
with `beta ≤ n - 3`, or has `P_L ≃ 𝔮₃(λ) ⊕ F^{n-3}` (`det λ ≠ 0`) with `annihilator = lieCenter` of
dimension `beta = n - 3`. -/
theorem codimTwo_classification_of_two_ne_zero {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [FiniteDimensional F P] (hchar : (2 : F) ≠ 0)
    {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    (hα : alpha F B + 2 = Module.finrank F P) :
    beta F B + 2 = Module.finrank F P ∨
      (LieAlgebra.derivedSeries F hB.LieAlg 3 = ⊥ ∧ beta F B + 3 ≤ Module.finrank F P) ∨
      (3 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧
        IsIdeal B (annihilator B) ∧ IsAbelian B (annihilator B) ∧
        Module.finrank F (annihilator B) + 3 = Module.finrank F P ∧
        beta F B + 3 = Module.finrank F P ∧
        ∃ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
          Matrix.det lam ≠ 0 ∧
          (let _ := LieAlgebra.Q3Lie.instLieRing htr
           let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
           Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q3Prod F lam (Module.finrank F P - 3)))) := by
  rcases codimTwo_classification hB hα with hβ2 | hsol | hQ3 | hQ4
  · exact Or.inl hβ2
  · exact Or.inr (Or.inl hsol)
  · exact Or.inr (Or.inr hQ3)
  · exact absurd hQ4.1 hchar

/-- Subtracted-dimension form of `PoissonAlgebra.codimTwo_classification_of_two_ne_zero`. -/
theorem codimTwo_classification_of_two_ne_zero_sub {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [FiniteDimensional F P] (hchar : (2 : F) ≠ 0)
    {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    (hα : alpha F B = Module.finrank F P - 2) :
    beta F B = Module.finrank F P - 2 ∨
      (3 ≤ Module.finrank F P ∧ LieAlgebra.derivedSeries F hB.LieAlg 3 = ⊥ ∧
        beta F B ≤ Module.finrank F P - 3) ∨
      (3 ≤ Module.finrank F P ∧ annihilator B = lieCenter B ∧
        IsIdeal B (annihilator B) ∧ IsAbelian B (annihilator B) ∧
        Module.finrank F (annihilator B) = Module.finrank F P - 3 ∧
        beta F B = Module.finrank F P - 3 ∧
        ∃ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
          Matrix.det lam ≠ 0 ∧
          (let _ := LieAlgebra.Q3Lie.instLieRing htr
           let _ := LieAlgebra.Q3Lie.instLieAlgebra htr
           Nonempty (hB.LieAlg ≃ₗ⁅F⁆ LieAlgebra.Q3Prod F lam (Module.finrank F P - 3)))) := by
  rcases codimTwo_classification_sub hB hα with hβ2 | hsol | hQ3 | hQ4
  · exact Or.inl hβ2
  · exact Or.inr (Or.inl hsol)
  · exact Or.inr (Or.inr hQ3)
  · exact absurd hQ4.1 hchar

end PoissonAlgebra

namespace LieAlgebra

/-- Codimension-two classification for finite-dimensional Lie algebras over an arbitrary field `F`
of any characteristic when `alpha F L + 2 = Module.finrank F L`. -/
theorem codimTwo_classification (F : Type*) [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] (hα : alpha F L + 2 = Module.finrank F L) :
    beta F L + 2 = Module.finrank F L ∨
      (_root_.LieAlgebra.derivedSeries F L 3 = ⊥ ∧ beta F L + 3 ≤ Module.finrank F L) ∨
      (3 ≤ Module.finrank F L ∧ _root_.IsLieAbelian (_root_.LieAlgebra.center F L) ∧
        Module.finrank F (_root_.LieAlgebra.center F L) + 3 = Module.finrank F L ∧
        beta F L + 3 = Module.finrank F L ∧
        ∃ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
          Matrix.det lam ≠ 0 ∧
          (let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
           Nonempty (L ≃ₗ⁅F⁆ Q3Prod F lam (Module.finrank F L - 3)))) ∨
      ((2 : F) = 0 ∧ 4 ≤ Module.finrank F L ∧ _root_.IsLieAbelian (_root_.LieAlgebra.center F L) ∧
        Module.finrank F (_root_.LieAlgebra.center F L) + 4 = Module.finrank F L ∧
        beta F L + 4 = Module.finrank F L ∧
        ∃ (m lam mu : Matrix (Fin 2) (Fin 2) F) (htr₁ : Matrix.trace lam = 0)
            (htr₂ : Matrix.trace mu = 0) (hcomm : lam * mu = mu * lam),
          Matrix.trace m = 0 ∧
          m ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} ∧
          Matrix.det lam ≠ 0 ∧ LinearIndependent F ![lam, mu] ∧
          lam ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          mu ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          (Irreducible m.charpoly ∨
            (∃ γ : F, lam = Q4Lie.charTwoOuterLam F γ ∧
              mu = Q4Lie.charTwoOuterMu F ∧ m = Q4Lie.charTwoOuterMu F)) ∧
          (let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm
           let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
           Nonempty (L ≃ₗ⁅F⁆ Q4Prod F lam mu (Module.finrank F L - 4)))) := by
  have hB := isPoissonBracket_bracketOnZeroMul F (L := L)
  have hdimP : Module.finrank F (PoissonAlgebra.ZeroMul L) = Module.finrank F L :=
    PoissonAlgebra.ZeroMul.finrank_eq
  have hα_P : PoissonAlgebra.alpha F (bracketOnZeroMul F (L := L)) + 2 =
      Module.finrank F (PoissonAlgebra.ZeroMul L) := by
    rw [alpha_zeroMul_eq F (L := L), hdimP]; exact hα
  let eZ : hB.LieAlg ≃ₗ⁅F⁆ L := zeroMulEquiv F
  rcases PoissonAlgebra.codimTwo_classification hB hα_P with
    hβ2 | ⟨hds, hβ3⟩ | ⟨h3, _, _, _, _, hβ3, lam, htr, hdet, ⟨eQ3⟩⟩ |
    ⟨hc2, h4, _, _, _, _, hβ4, m, lam, mu, htr₁, htr₂, hcomm,
      htr_m, hm_not, hdet, hlin, hlam_sp, hmu_sp, hor, ⟨eQ4⟩⟩
  · rw [beta_zeroMul_eq F (L := L), hdimP] at hβ2; exact Or.inl hβ2
  · rw [beta_zeroMul_eq F (L := L), hdimP] at hβ3
    exact Or.inr (Or.inl ⟨derivedSeries_eq_bot_of_lieEquiv eZ hds, hβ3⟩)
  · rw [beta_zeroMul_eq F (L := L), hdimP] at hβ3; rw [hdimP] at h3 eQ3
    let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
    let eL : L ≃ₗ⁅F⁆ Q3Prod F lam (Module.finrank F L - 3) := eZ.symm.trans eQ3
    have hfinC : Module.finrank F (_root_.LieAlgebra.center F L) = Module.finrank F L - 3 :=
      (finrank_center_congr eL).trans (Q3Prod.finrank_center htr hdet _)
    exact Or.inr (Or.inr (Or.inl ⟨h3, inferInstance, by omega, hβ3, lam, htr, hdet, ⟨eL⟩⟩))
  · rw [beta_zeroMul_eq F (L := L), hdimP] at hβ4; rw [hdimP] at h4 eQ4
    let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
    let eL : L ≃ₗ⁅F⁆ Q4Prod F lam mu (Module.finrank F L - 4) := eZ.symm.trans eQ4
    have hfinC : Module.finrank F (_root_.LieAlgebra.center F L) = Module.finrank F L - 4 :=
      (finrank_center_congr eL).trans (Q4Prod.finrank_center htr₁ htr₂ hcomm hdet hlin _)
    exact Or.inr (Or.inr (Or.inr ⟨hc2, h4, inferInstance, by omega, hβ4,
      m, lam, mu, htr₁, htr₂, hcomm, htr_m, hm_not, hdet, hlin, hlam_sp, hmu_sp, hor, ⟨eL⟩⟩))

/-- Subtracted-dimension form of `LieAlgebra.codimTwo_classification` when
`alpha F L = Module.finrank F L - 2`. -/
theorem codimTwo_classification_sub (F : Type*) [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] (hα : alpha F L = Module.finrank F L - 2) :
    beta F L = Module.finrank F L - 2 ∨
      (3 ≤ Module.finrank F L ∧ _root_.LieAlgebra.derivedSeries F L 3 = ⊥ ∧
        beta F L ≤ Module.finrank F L - 3) ∨
      (3 ≤ Module.finrank F L ∧ _root_.IsLieAbelian (_root_.LieAlgebra.center F L) ∧
        Module.finrank F (_root_.LieAlgebra.center F L) = Module.finrank F L - 3 ∧
        beta F L = Module.finrank F L - 3 ∧
        ∃ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
          Matrix.det lam ≠ 0 ∧
          (let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
           Nonempty (L ≃ₗ⁅F⁆ Q3Prod F lam (Module.finrank F L - 3)))) ∨
      ((2 : F) = 0 ∧ 4 ≤ Module.finrank F L ∧ _root_.IsLieAbelian (_root_.LieAlgebra.center F L) ∧
        Module.finrank F (_root_.LieAlgebra.center F L) = Module.finrank F L - 4 ∧
        beta F L = Module.finrank F L - 4 ∧
        ∃ (m lam mu : Matrix (Fin 2) (Fin 2) F) (htr₁ : Matrix.trace lam = 0)
            (htr₂ : Matrix.trace mu = 0) (hcomm : lam * mu = mu * lam),
          Matrix.trace m = 0 ∧
          m ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} ∧
          Matrix.det lam ≠ 0 ∧ LinearIndependent F ![lam, mu] ∧
          lam ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          mu ∈ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) ∧
          (Irreducible m.charpoly ∨
            (∃ γ : F, lam = Q4Lie.charTwoOuterLam F γ ∧
              mu = Q4Lie.charTwoOuterMu F ∧ m = Q4Lie.charTwoOuterMu F)) ∧
          (let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm
           let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
           Nonempty (L ≃ₗ⁅F⁆ Q4Prod F lam mu (Module.finrank F L - 4)))) := by
  by_cases hge2 : 2 ≤ Module.finrank F L
  · rcases codimTwo_classification F (L := L) (by omega) with
      hβ2 | ⟨hds, hβ3⟩ | ⟨h3, hAb, hdim, hβ3, hex⟩ | ⟨hc2, h4, hAb, hdim, hβ4, hex⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, hds, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h3, hAb, by omega, by omega, hex⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hc2, h4, hAb, by omega, by omega, hex⟩))
  · have hle := beta_le_alpha (F := F) (L := L); exact Or.inl (by omega)

/-- Over any field `F` of characteristic `≠ 2`, every finite-dimensional Lie algebra with
`alpha F L + 2 = Module.finrank F L` satisfies `beta = n - 2`, or is `3`-step solvable with
`beta ≤ n - 3`, or is isomorphic to `𝔮₃(λ) ⊕ F^{n-3}` (`det λ ≠ 0`) with center of dimension
`beta = n - 3`. -/
theorem codimTwo_classification_of_two_ne_zero (F : Type*) [Field F] (hchar : (2 : F) ≠ 0)
    {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (hα : alpha F L + 2 = Module.finrank F L) :
    beta F L + 2 = Module.finrank F L ∨
      (_root_.LieAlgebra.derivedSeries F L 3 = ⊥ ∧ beta F L + 3 ≤ Module.finrank F L) ∨
      (3 ≤ Module.finrank F L ∧ _root_.IsLieAbelian (_root_.LieAlgebra.center F L) ∧
        Module.finrank F (_root_.LieAlgebra.center F L) + 3 = Module.finrank F L ∧
        beta F L + 3 = Module.finrank F L ∧
        ∃ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
          Matrix.det lam ≠ 0 ∧
          (let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
           Nonempty (L ≃ₗ⁅F⁆ Q3Prod F lam (Module.finrank F L - 3)))) := by
  rcases codimTwo_classification F hα with hβ2 | hsol | hQ3 | hQ4
  · exact Or.inl hβ2
  · exact Or.inr (Or.inl hsol)
  · exact Or.inr (Or.inr hQ3)
  · exact absurd hQ4.1 hchar

/-- Subtracted-dimension form of `LieAlgebra.codimTwo_classification_of_two_ne_zero`. -/
theorem codimTwo_classification_of_two_ne_zero_sub (F : Type*) [Field F] (hchar : (2 : F) ≠ 0)
    {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (hα : alpha F L = Module.finrank F L - 2) :
    beta F L = Module.finrank F L - 2 ∨
      (3 ≤ Module.finrank F L ∧ _root_.LieAlgebra.derivedSeries F L 3 = ⊥ ∧
        beta F L ≤ Module.finrank F L - 3) ∨
      (3 ≤ Module.finrank F L ∧ _root_.IsLieAbelian (_root_.LieAlgebra.center F L) ∧
        Module.finrank F (_root_.LieAlgebra.center F L) = Module.finrank F L - 3 ∧
        beta F L = Module.finrank F L - 3 ∧
        ∃ (lam : Matrix (Fin 2) (Fin 2) F) (htr : Matrix.trace lam = 0),
          Matrix.det lam ≠ 0 ∧
          (let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
           Nonempty (L ≃ₗ⁅F⁆ Q3Prod F lam (Module.finrank F L - 3)))) := by
  rcases codimTwo_classification_sub F hα with hβ2 | hsol | hQ3 | hQ4
  · exact Or.inl hβ2
  · exact Or.inr (Or.inl hsol)
  · exact Or.inr (Or.inr hQ3)
  · exact absurd hQ4.1 hchar

end LieAlgebra

end Papers.arxiv_2405_05859
