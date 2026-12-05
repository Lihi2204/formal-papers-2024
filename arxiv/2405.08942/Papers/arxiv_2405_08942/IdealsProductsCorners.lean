module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugce Pekacar Calci, Serhat Emirhan Soycan,
   "Reversibility of rings with respect to the Zhou Radical", arXiv:2405.08942,
   https://arxiv.org/abs/2405.08942v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08942/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2405_08942.Basic
public import Papers.arxiv_2405_08942.Characterizations
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.LinearAlgebra.Projection

/-!
# Ideals, Direct Products, and Corners of $\delta$-Reversible Rings

This module formalizes Propositions 2.13, 2.14, and 2.15 of Tugce Pekacar Calci and
Serhat Emirhan Soycan, *"Reversibility of rings with respect to the Zhou Radical"*
(`arXiv:2405.08942v1`), including counterexamples to the unconditioned ideal and infinite-product
claims together with their sharp repairs, and a counterexample to the intermediate equality
$e\delta(R)e = \delta(eRe)$ in the proof of Proposition 2.15:

1. **Proposition 2.13 (`main.tex:273-284`, ideals)**:
   - Always $\delta(I_R) \subseteq I \cap \delta(R)$ (`moduleZhouRadical_rightIdeal_le_inf`).
   - Counterexample to $\delta(I_R) = I \cap \delta(R)$ over $\mathbb{Z}/4\mathbb{Z}$
     (`not_moduleZhouRadical_ideal_eq_inf_zmod_four`).
   - Counterexample to literal Proposition 2.13 in $T_2(\mathbb{Z}/4\mathbb{Z})$
     (`not_prop_2_13_upperTriangular_zmod_four`).
   - Sharp repairs: $ba \in I \cap \delta(R)$ for any ideal $I$
     (`mul_mem_inf_zhouRadical_of_isDeltaReversible`), $\delta(I_R) = I \cap \delta(R)$ and
     $\delta$-reversibility of $I$ whenever $I_R$ is a direct summand of $R_R$
     (`moduleZhouRadical_eq_inf_of_isCompl`, `isDeltaReversibleIdeal_of_isCompl`).
2. **Proposition 2.14 (`main.tex:286-301`, direct products)**:
   - Arbitrary index sets: every factor of a $\delta$-reversible product is $\delta$-reversible
     (`isDeltaReversible_of_pi`).
   - Finite index sets (sharp repair): $\delta(\prod_i R_i) = \prod_i \delta(R_i)$
     (`mem_zhouRadical_pi_iff`, `mem_zhouRadical_prod_iff`) and $\delta$-reversibility passes both
     ways (`isDeltaReversible_pi_iff`, `isDeltaReversible_prod_iff`).
   - Infinite index set counterexample: $\prod_{n \in \mathbb{N}} M_2(\mathbb{Z}/2\mathbb{Z})$ is
     not $\delta$-reversible although every factor is semisimple and hence $\delta$-reversible
     (`not_isDeltaReversible_pi_nat_matrix_fin_two_zmod_two`).
3. **Proposition 2.15 (`\label{ere}`, `main.tex:304-314`, corners $eRe$)**:
   - $e\delta(R)e \subseteq \delta(eRe)$ (`compress_mem_zhouRadical_corner`), yielding the full
     characterization $R$ is $\delta$-reversible $\iff$ $eRe$ is $\delta$-reversible for every
     idempotent $e \in R$ (`isDeltaReversible_corner_of_isDeltaReversible`,
     `isDeltaReversible_iff_forall_corner`).
   - Strictness of the inclusion $e\delta(R)e \subsetneq \delta(eRe)$ in
     $T_2(\mathbb{Z}/2\mathbb{Z})$ (`exists_corner_zhouRadical_strict_inclusion`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_08942

open MulOpposite

variable {R : Type*} [Ring R]

/-! ### 1. Ideals of $\delta$-Reversible Rings (Proposition 2.13) -/

/-- A two-sided ideal `I : Ideal R` viewed as a right ideal `Submodule Rᵐᵒᵖ R`, so that its module
Zhou radical `moduleZhouRadical Rᵐᵒᵖ (rightIdealOfTwoSided I)` is $\delta(I_R)$. -/
def rightIdealOfTwoSided (I : Ideal R) [I.IsTwoSided] : Submodule Rᵐᵒᵖ R where
  carrier := (I : Set R)
  add_mem' := I.add_mem
  zero_mem' := I.zero_mem
  smul_mem' r _ hx := Ideal.mul_mem_right (unop r) I hx

/-- Definitional carrier equality for `rightIdealOfTwoSided`. -/
@[simp]
theorem coe_rightIdealOfTwoSided (I : Ideal R) [I.IsTwoSided] :
    (rightIdealOfTwoSided I : Set R) = (I : Set R) := by
  rfl

/-- Membership in `rightIdealOfTwoSided I` coincides with membership in `I`. -/
@[simp]
theorem mem_rightIdealOfTwoSided_iff {I : Ideal R} [I.IsTwoSided] {x : R} :
    x ∈ rightIdealOfTwoSided I ↔ x ∈ I := by
  rfl

/-- Definition before Proposition 2.13 (`main.tex:273`): a two-sided ideal `I` of a ring `R` is
*$\delta$-reversible* if for all `a, b ∈ I`, `a * b = 0` implies `b * a ∈ δ(I_R)`. -/
def IsDeltaReversibleIdeal (I : Ideal R) [I.IsTwoSided] : Prop :=
  ∀ ⦃a b : R⦄, a ∈ I → b ∈ I → a * b = 0 →
    b * a ∈ (moduleZhouRadical Rᵐᵒᵖ (rightIdealOfTwoSided I)).map
      (rightIdealOfTwoSided I).subtype

/-- Definitional unfolding of `IsDeltaReversibleIdeal`. -/
theorem isDeltaReversibleIdeal_def (I : Ideal R) [I.IsTwoSided] :
    IsDeltaReversibleIdeal I =
      (∀ ⦃a b : R⦄, a ∈ I → b ∈ I → a * b = 0 →
        b * a ∈ (moduleZhouRadical Rᵐᵒᵖ (rightIdealOfTwoSided I)).map
          (rightIdealOfTwoSided I).subtype) := by
  rfl

/-- Characterization of `IsDeltaReversibleIdeal I`. -/
@[simp]
theorem isDeltaReversibleIdeal_iff {I : Ideal R} [I.IsTwoSided] :
    IsDeltaReversibleIdeal I ↔
      ∀ ⦃a b : R⦄, a ∈ I → b ∈ I → a * b = 0 →
        b * a ∈ (moduleZhouRadical Rᵐᵒᵖ (rightIdealOfTwoSided I)).map
          (rightIdealOfTwoSided I).subtype := by
  rfl

/-- Equivalent subtype formulation of `IsDeltaReversibleIdeal I` directly inside
`moduleZhouRadical Rᵐᵒᵖ (rightIdealOfTwoSided I)`. -/
theorem isDeltaReversibleIdeal_iff_subtype {I : Ideal R} [I.IsTwoSided] :
    IsDeltaReversibleIdeal I ↔
      ∀ ⦃a b : rightIdealOfTwoSided I⦄, (a : R) * (b : R) = 0 →
        (⟨(b : R) * (a : R), (rightIdealOfTwoSided I).smul_mem (op (a : R)) b.2⟩ :
          rightIdealOfTwoSided I) ∈ moduleZhouRadical Rᵐᵒᵖ (rightIdealOfTwoSided I) := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b ha hb hab ↦ ?_⟩
  · rcases h a.2 b.2 hab with ⟨y, hy, hy_eq⟩
    have hy' : y = ⟨(b : R) * (a : R), (rightIdealOfTwoSided I).smul_mem (op (a : R)) b.2⟩ :=
      Subtype.ext hy_eq
    rwa [← hy']
  · exact ⟨⟨b * a, (rightIdealOfTwoSided I).smul_mem (op a) hb⟩,
      h (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab, rfl⟩

private theorem isDeltaSmall_map {R₀ M N : Type*} [Ring R₀]
    [AddCommGroup M] [Module R₀ M] [AddCommGroup N] [Module R₀ N]
    (f : M →ₗ[R₀] N) {K : Submodule R₀ M} (hK : IsDeltaSmall K) :
    IsDeltaSmall (K.map f) := by
  rw [isDeltaSmall_iff] at hK ⊢
  intro L hKL hSing
  let L' : Submodule R₀ M := L.comap f
  have hsup : K ⊔ L' = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro m
    have hfm : f m ∈ K.map f ⊔ L := by rw [hKL]; trivial
    rw [Submodule.mem_sup] at hfm
    rcases hfm with ⟨y, ⟨k, hk, rfl⟩, l, hl, hkl⟩
    have hmk : m - k ∈ L' := by
      change f (m - k) ∈ L
      have : f (m - k) = l := by rw [map_sub, ← hkl, add_sub_cancel_left]
      rwa [this]
    have hsum : k + (m - k) = m := add_sub_cancel k m
    exact hsum ▸ Submodule.add_mem_sup hk hmk
  have hSing' : Module.IsSingular R₀ (M ⧸ L') := by
    let g : (M ⧸ L') →ₗ[R₀] (N ⧸ L) := Submodule.mapQ L' L f le_rfl
    have hg_inj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective L' q
      have hfm : f m ∈ L := by
        have h0 : Submodule.Quotient.mk (p := L) (f m) = 0 := hq
        exact (Submodule.Quotient.mk_eq_zero L).mp h0
      exact (Submodule.Quotient.mk_eq_zero L').mpr hfm
    exact hSing.of_injective hg_inj
  have hL'_top : L' = ⊤ := hK L' hsup hSing'
  have hKf_le : K.map f ≤ L := by
    rw [Submodule.map_le_iff_le_comap]
    change K ≤ L'
    rw [hL'_top]
    exact le_top
  rw [← hKL, sup_eq_right.mpr hKf_le]

/-- Functoriality of the module Zhou radical: for any linear map `f : M →ₗ[R₀] N`,
`f(δ(M)) ≤ δ(N)`. -/
theorem moduleZhouRadical_map_le {R₀ M N : Type*} [Ring R₀]
    [AddCommGroup M] [Module R₀ M] [AddCommGroup N] [Module R₀ N]
    (f : M →ₗ[R₀] N) :
    (moduleZhouRadical R₀ M).map f ≤ moduleZhouRadical R₀ N := by
  rw [moduleZhouRadical_def, Submodule.map_le_iff_le_comap, sSup_le_iff]
  intro K hK
  rw [← Submodule.map_le_iff_le_comap]
  exact le_moduleZhouRadical_of_isDeltaSmall (isDeltaSmall_map f hK)

/-- For any right ideal `I : Submodule Rᵐᵒᵖ R`, $\delta(I_R) \subseteq I \cap \delta(R)$. -/
theorem moduleZhouRadical_rightIdeal_le_inf (I : Submodule Rᵐᵒᵖ R) :
    (moduleZhouRadical Rᵐᵒᵖ I).map I.subtype ≤ I ⊓ moduleZhouRadical Rᵐᵒᵖ R :=
  le_inf (Submodule.map_subtype_le I _) (moduleZhouRadical_map_le I.subtype)

/-- Counterexample to the claimed identity $\delta(I_R) = I \cap \delta(R)$ (`main.tex:282-283`):
for `R = ZMod 4` and `I = Ideal.span {2}`, `2 ∈ I ∩ δ(R)`, whereas `δ(I_R) = ⊥` and
`⟨2, _⟩ ∉ δ(I_R)`. -/
theorem not_moduleZhouRadical_ideal_eq_inf_zmod_four :
    let I : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
    (2 : ZMod 4) ∈ I ⊓ zhouRadical (ZMod 4) ∧
      moduleZhouRadical (ZMod 4)ᵐᵒᵖ (rightIdealOfTwoSided I) = ⊥ ∧
      (⟨(2 : ZMod 4), mem_rightIdealOfTwoSided_iff.mpr
          (Ideal.subset_span (Set.mem_singleton _))⟩ :
        rightIdealOfTwoSided I) ∉ moduleZhouRadical (ZMod 4)ᵐᵒᵖ (rightIdealOfTwoSided I) := by
  intro I
  have h2I_ideal : (2 : ZMod 4) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have h2I : (2 : ZMod 4) ∈ rightIdealOfTwoSided I := mem_rightIdealOfTwoSided_iff.mpr h2I_ideal
  have h2rad : (2 : ZMod 4) ∈ zhouRadical (ZMod 4) := by
    apply mem_zhouRadical_of_mem_jacobson
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro y
    refine ⟨⟨1 + 2 * y, 1 - 2 * y, ?_, ?_⟩, rfl⟩ <;>
      (fin_cases y <;> decide)
  have hbot : moduleZhouRadical (ZMod 4)ᵐᵒᵖ (rightIdealOfTwoSided I) = ⊥ := by
    rw [moduleZhouRadical_def, sSup_eq_bot]
    intro N hN
    by_contra hN_ne
    have h2_mem : (⟨(2 : ZMod 4), h2I⟩ : rightIdealOfTwoSided I) ∈ N := by
      rw [← ne_eq, Submodule.ne_bot_iff] at hN_ne
      rcases hN_ne with ⟨x, hxN, hx0⟩
      have hx_eq : x.1 = 2 := by
        have hxI : x.1 ∈ I := mem_rightIdealOfTwoSided_iff.mp x.2
        rw [Ideal.mem_span_singleton] at hxI
        rcases hxI with ⟨k, hk⟩
        have hx0' : x.1 ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
        rw [hk] at hx0' ⊢
        fin_cases k
        · exact absurd (by decide : (2 : ZMod 4) * 0 = 0) hx0'
        · decide
        · exact absurd (by decide : (2 : ZMod 4) * 2 = 0) hx0'
        · decide
      have : x = ⟨2, h2I⟩ := Subtype.ext hx_eq
      rwa [← this]
    have hN_top : N = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro x
      have hxI : x.1 ∈ I := mem_rightIdealOfTwoSided_iff.mp x.2
      rw [Ideal.mem_span_singleton] at hxI
      rcases hxI with ⟨k, hk⟩
      have hx_eq : x = op k • (⟨2, h2I⟩ : rightIdealOfTwoSided I) := by
        apply Subtype.ext
        exact hk
      rw [hx_eq]
      exact N.smul_mem (op k) h2_mem
    have hSing : Module.IsSingular (ZMod 4)ᵐᵒᵖ
        (rightIdealOfTwoSided I ⧸ (⊥ : Submodule (ZMod 4)ᵐᵒᵖ (rightIdealOfTwoSided I))) := by
      rw [Module.isSingular_iff_forall]
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [TauCeti.isEssential_iff_forall_exists_smul]
      intro r hr
      have hr0 : r.unop ≠ 0 := fun h ↦ hr (unop_injective h)
      have hx2 : x.1 * 2 = 0 := by
        have hxI : x.1 ∈ I := mem_rightIdealOfTwoSided_iff.mp x.2
        rw [Ideal.mem_span_singleton] at hxI
        rcases hxI with ⟨k, hk⟩
        rw [hk]
        fin_cases k <;> (dsimp; decide)
      by_cases hr2 : r.unop = 2
      · refine ⟨op (1 : ZMod 4), ?_, ?_⟩
        · rw [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul,
            Submodule.Quotient.mk_eq_zero, Submodule.mem_bot]
          change op (r.unop * 1) • x = 0
          apply Subtype.ext
          change x.1 * (r.unop * 1) = 0
          rw [hr2, mul_one, hx2]
        · intro h0
          have : r.unop * 1 = 0 := congrArg unop h0
          rw [hr2, mul_one] at this
          exact hr0 (hr2.trans this)
      · refine ⟨op (2 : ZMod 4), ?_, ?_⟩
        · rw [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul,
            Submodule.Quotient.mk_eq_zero, Submodule.mem_bot]
          change op (r.unop * 2) • x = 0
          apply Subtype.ext
          change x.1 * (r.unop * 2) = 0
          rw [← mul_assoc, mul_comm x.1 r.unop, mul_assoc, hx2, mul_zero]
        · intro h0
          have hmul : r.unop * 2 = 0 := congrArg unop h0
          generalize r.unop = c at hr0 hr2 hmul
          fin_cases c
          · exact hr0 rfl
          · exact (by decide : (1 : ZMod 4) * 2 ≠ 0) hmul
          · exact hr2 rfl
          · exact (by decide : (3 : ZMod 4) * 2 ≠ 0) hmul
    have htop_bot : (⊥ : Submodule (ZMod 4)ᵐᵒᵖ (rightIdealOfTwoSided I)) = ⊤ :=
      (isDeltaSmall_iff.mp hN) ⊥ (by rw [hN_top, top_sup_eq]) hSing
    have h20 : (⟨(2 : ZMod 4), h2I⟩ : rightIdealOfTwoSided I) = 0 := by
      have : (⟨(2 : ZMod 4), h2I⟩ : rightIdealOfTwoSided I) ∈
          (⊥ : Submodule (ZMod 4)ᵐᵒᵖ (rightIdealOfTwoSided I)) := by
        rw [htop_bot]; trivial
      simpa using this
    exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg Subtype.val h20)
  refine ⟨⟨h2I_ideal, h2rad⟩, hbot, ?_⟩
  rw [hbot]
  intro h0
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg Subtype.val ((Submodule.mem_bot _).mp h0))

/-- For any commutative ring `C`, the $2 \times 2$ upper triangular matrix ring
`Matrix.upperTriangularSubring (Fin 2) C` is $J$-reversible. -/
theorem isJReversible_upperTriangular2_commRing {C : Type*} [CommRing C] :
    IsJReversible (Matrix.upperTriangularSubring (Fin 2) C) := by
  rw [isJReversible_iff]
  intro A B hab
  have hmul_diag : ∀ (X Y : Matrix.upperTriangularSubring (Fin 2) C),
      (X * Y).1 0 0 = X.1 0 0 * Y.1 0 0 ∧ (X * Y).1 1 1 = X.1 1 1 * Y.1 1 1 := fun X Y ↦ by
    have hX10 : X.1 1 0 = 0 :=
      Matrix.mem_upperTriangularSubring.mp X.2 (by decide : (0 : Fin 2) < 1)
    have hY10 : Y.1 1 0 = 0 :=
      Matrix.mem_upperTriangularSubring.mp Y.2 (by decide : (0 : Fin 2) < 1)
    constructor <;>
      simp [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hX10, hY10]
  have hAB0 : (A * B).1 0 0 = 0 := by rw [hab]; rfl
  have hAB1 : (A * B).1 1 1 = 0 := by rw [hab]; rfl
  have hBA_mem : B * A ∈ Matrix.strictUpperIdeal2 C := by
    rw [Matrix.mem_strictUpperIdeal2]
    refine ⟨?_, ?_⟩
    · rw [(hmul_diag B A).1, mul_comm, ← (hmul_diag A B).1, hAB0]
    · rw [(hmul_diag B A).2, mul_comm, ← (hmul_diag A B).2, hAB1]
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro Y
  have hBY : B * A * Y ∈ Matrix.strictUpperIdeal2 C :=
    (Matrix.strictUpperIdeal2 C).mul_mem_right _ _ hBA_mem
  have hsq : (B * A * Y) * (B * A * Y) = 0 :=
    Matrix.mul_eq_zero_of_mem_strictUpperIdeal2 hBY hBY
  refine ⟨⟨1 + B * A * Y, 1 - B * A * Y, ?_, ?_⟩, rfl⟩
  · calc (1 + B * A * Y) * (1 - B * A * Y)
        = 1 - (B * A * Y) * (B * A * Y) := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]
  · calc (1 - B * A * Y) * (1 + B * A * Y)
        = 1 - (B * A * Y) * (B * A * Y) := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]

/-- Disproof of literal Proposition 2.13 (`main.tex:275-278`): the upper triangular matrix ring
$T_2(\mathbb{Z}/4\mathbb{Z})$ is $\delta$-reversible (indeed $J$-reversible), yet its two-sided
ideal `I = secondColIdeal2 (ZMod 4)` of matrices with `(0, 0)`-entry zero is not a
$\delta$-reversible ideal. -/
theorem not_prop_2_13_upperTriangular_zmod_four :
    IsDeltaReversible (Matrix.upperTriangularSubring (Fin 2) (ZMod 4)) ∧
      ¬ IsDeltaReversibleIdeal (Matrix.secondColIdeal2 (ZMod 4)).asIdeal := by
  let T := Matrix.upperTriangularSubring (Fin 2) (ZMod 4)
  let I : Ideal T := (Matrix.secondColIdeal2 (ZMod 4)).asIdeal
  let J : Submodule Tᵐᵒᵖ T := rightIdealOfTwoSided I
  refine ⟨isDeltaReversible_of_isJReversible isJReversible_upperTriangular2_commRing, fun hI ↦ ?_⟩
  let e11 : T := ⟨Matrix.single (1 : Fin 2) 1 (1 : ZMod 4),
    Matrix.single_mem_upperTriangularSubring (by decide) 1⟩
  let e01 : T := ⟨Matrix.single (0 : Fin 2) 1 (1 : ZMod 4),
    Matrix.single_mem_upperTriangularSubring (by decide) 1⟩
  have he11_I : e11 ∈ I := by
    change e11 ∈ Matrix.secondColIdeal2 (ZMod 4)
    rw [Matrix.mem_secondColIdeal2]
    simp [e11]
  have he01_I : e01 ∈ I := by
    change e01 ∈ Matrix.secondColIdeal2 (ZMod 4)
    rw [Matrix.mem_secondColIdeal2]
    simp [e01]
  have hprod0 : e11 * e01 = 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e11, e01]
  have hba_eq : e01 * e11 = e01 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e11, e01]
  have hmul01 : ∀ (M : J) (X : T), (M.1 * X).1 0 1 = M.1.1 0 1 * X.1 1 1 := fun M X ↦ by
    have hM00 : M.1.1 0 0 = 0 := (Matrix.mem_secondColIdeal2).mp M.2
    simp [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hM00]
  let L : Submodule Tᵐᵒᵖ J :=
    { carrier := {M : J | (2 : ZMod 4) * M.1.1 0 1 = 0}
      add_mem' := fun {M N} hM hN ↦ by
        change (2 : ZMod 4) * (M.1.1 0 1 + N.1.1 0 1) = 0
        rw [mul_add, hM, hN, add_zero]
      zero_mem' := by change (2 : ZMod 4) * 0 = 0; simp
      smul_mem' := fun r M hM ↦ by
        change (2 : ZMod 4) * (M.1 * unop r).1 0 1 = 0
        rw [hmul01 M (unop r), ← mul_assoc, hM, zero_mul] }
  have he01_not_L : (⟨e01, he01_I⟩ : J) ∉ L := by
    change ¬ (2 : ZMod 4) * e01.1 0 1 = 0
    have h1 : e01.1 0 1 = 1 := by simp [e01]
    rw [h1]
    decide
  have hL_coatom : IsCoatom L := by
    refine ⟨fun htop ↦ he01_not_L (by rw [htop]; trivial), fun K hLK ↦ ?_⟩
    rw [Submodule.eq_top_iff']
    have hnot : ¬ K ≤ L := not_le_of_gt hLK
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    rcases hnot with ⟨M, hMK, hML⟩
    have hM01_sq : M.1.1 0 1 * M.1.1 0 1 = 1 := by
      change ¬ (2 : ZMod 4) * M.1.1 0 1 = 0 at hML
      revert hML
      generalize M.1.1 0 1 = u
      fin_cases u <;> decide
    intro N
    let c : ZMod 4 := M.1.1 0 1 * N.1.1 0 1
    let X : T := ⟨Matrix.single (1 : Fin 2) 1 c,
      Matrix.single_mem_upperTriangularSubring (by decide) c⟩
    have hMX : (op X • M).1.1 0 1 = N.1.1 0 1 := by
      change (M.1 * X).1 0 1 = N.1.1 0 1
      rw [hmul01 M X]
      have hX11 : X.1 1 1 = c := by simp [X]
      rw [hX11, ← mul_assoc, hM01_sq, one_mul]
    have hdiff_L : N - op X • M ∈ L := by
      change (2 : ZMod 4) * (N.1.1 0 1 - (op X • M).1.1 0 1) = 0
      rw [hMX, sub_self, mul_zero]
    have hdiff_K : N - op X • M ∈ K := hLK.le hdiff_L
    have hsum : (N - op X • M) + op X • M = N := sub_add_cancel N (op X • M)
    exact hsum ▸ K.add_mem hdiff_K (K.smul_mem (op X) hMK)
  have hL_sing : Module.IsSingular Tᵐᵒᵖ (J ⧸ L) := by
    rw [Module.isSingular_iff_forall]
    intro q
    obtain ⟨M, rfl⟩ := Submodule.Quotient.mk_surjective L q
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro r hr
    let A : T := unop r
    have hA0 : A ≠ 0 := fun h ↦ hr (unop_injective h)
    have hA10 : A.1 1 0 = 0 :=
      Matrix.mem_upperTriangularSubring.mp A.2 (by decide : (0 : Fin 2) < 1)
    by_cases hA11 : (2 : ZMod 4) * A.1 1 1 = 0
    · refine ⟨op (1 : T), ?_, ?_⟩
      · rw [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        change (2 : ZMod 4) * (M.1 * (A * 1)).1 0 1 = 0
        rw [mul_one, hmul01 M A]
        calc (2 : ZMod 4) * (M.1.1 0 1 * A.1 1 1)
            = M.1.1 0 1 * ((2 : ZMod 4) * A.1 1 1) := by ring
          _ = 0 := by rw [hA11, mul_zero]
      · intro h0
        have : A * 1 = 0 := congrArg unop h0
        rw [mul_one] at this
        exact hA0 this
    · let B : T := ⟨Matrix.single (1 : Fin 2) 1 (2 : ZMod 4),
        Matrix.single_mem_upperTriangularSubring (by decide) 2⟩
      have hAB11 : (A * B).1 1 1 = A.1 1 1 * 2 := by
        simp [B, Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA10]
      refine ⟨op B, ?_, ?_⟩
      · rw [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        change (2 : ZMod 4) * (M.1 * (A * B)).1 0 1 = 0
        rw [hmul01 M (A * B), hAB11]
        have h4 : (2 : ZMod 4) * (M.1.1 0 1 * (A.1 1 1 * 2)) =
            (2 * 2) * (M.1.1 0 1 * A.1 1 1) := by ring
        rw [h4]
        have h22 : (2 : ZMod 4) * 2 = 0 := by decide
        rw [h22, zero_mul]
      · intro h0
        have hAB0 : A * B = 0 := congrArg unop h0
        have h11_zero : (A * B).1 1 1 = 0 := by rw [hAB0]; rfl
        rw [hAB11, mul_comm] at h11_zero
        exact hA11 h11_zero
  have hrad_le_L : moduleZhouRadical Tᵐᵒᵖ J ≤ L := by
    rw [moduleZhouRadical_def, sSup_le_iff]
    intro N hN
    by_contra hNL
    have hsup : N ⊔ L = ⊤ :=
      hL_coatom.2 (N ⊔ L) (lt_of_le_of_ne le_sup_right fun h ↦ hNL (h ▸ le_sup_left))
    exact hL_coatom.1 ((isDeltaSmall_iff.mp hN) L hsup hL_sing)
  have hmem := isDeltaReversibleIdeal_iff.mp hI he11_I he01_I hprod0
  rw [hba_eq] at hmem
  rcases hmem with ⟨x, hx_rad, hx_eq⟩
  have hx_e01 : x = ⟨e01, he01_I⟩ := Subtype.ext hx_eq
  exact he01_not_L (hrad_le_L (hx_e01 ▸ hx_rad))

/-- Sharp repair 1 of Proposition 2.13: if `R` is $\delta$-reversible and `I` is any ideal of `R`,
then `a, b ∈ I` and `a * b = 0` imply `b * a ∈ I ⊓ zhouRadical R`. -/
theorem mul_mem_inf_zhouRadical_of_isDeltaReversible (hR : IsDeltaReversible R)
    (I : Ideal R) {a b : R} (ha : a ∈ I) (_hb : b ∈ I) (hab : a * b = 0) :
    b * a ∈ I ⊓ zhouRadical R :=
  ⟨I.mul_mem_left b ha, isDeltaReversible_iff.mp hR hab⟩

/-- Sharp repair 2 of Proposition 2.13: if `I : Submodule Rᵐᵒᵖ R` is a direct summand of `R_R`,
then $\delta(I_R) = I \cap \delta(R)$. -/
theorem moduleZhouRadical_eq_inf_of_isCompl (I : Submodule Rᵐᵒᵖ R)
    (hI : ∃ K : Submodule Rᵐᵒᵖ R, IsCompl I K) :
    (moduleZhouRadical Rᵐᵒᵖ I).map I.subtype = I ⊓ moduleZhouRadical Rᵐᵒᵖ R := by
  refine le_antisymm (moduleZhouRadical_rightIdeal_le_inf I) ?_
  rcases hI with ⟨K, hIK⟩
  have hrange : IsCompl (LinearMap.range I.subtype) K := by
    rwa [Submodule.range_subtype]
  let p : R →ₗ[Rᵐᵒᵖ] I := LinearMap.linearProjOfIsCompl K I.subtype Subtype.val_injective hrange
  intro x ⟨hxI, hxRad⟩
  have hp_mem : p x ∈ moduleZhouRadical Rᵐᵒᵖ I :=
    moduleZhouRadical_map_le p ⟨x, hxRad, rfl⟩
  have hpx : p x = ⟨x, hxI⟩ := LinearMap.linearProjOfIsCompl_apply_left K I.subtype
    Subtype.val_injective hrange ⟨x, hxI⟩
  exact ⟨⟨x, hxI⟩, hpx ▸ hp_mem, rfl⟩

/-- Sharp repair 3 of Proposition 2.13: if `R` is $\delta$-reversible and `I` is a two-sided ideal
whose right ideal `rightIdealOfTwoSided I` is a direct summand of `R_R`, then `I` is a
$\delta$-reversible ideal. -/
theorem isDeltaReversibleIdeal_of_isCompl (hR : IsDeltaReversible R)
    (I : Ideal R) [I.IsTwoSided]
    (hI : ∃ K : Submodule Rᵐᵒᵖ R, IsCompl (rightIdealOfTwoSided I) K) :
    IsDeltaReversibleIdeal I := by
  rw [isDeltaReversibleIdeal_iff]
  intro a b ha _hb hab
  rw [moduleZhouRadical_eq_inf_of_isCompl (rightIdealOfTwoSided I) hI]
  exact ⟨mem_rightIdealOfTwoSided_iff.mpr (I.mul_mem_left b ha),
    mem_moduleZhouRadical_iff.mpr (isDeltaReversible_iff.mp hR hab)⟩

/-! ### 2. Direct Products of $\delta$-Reversible Rings (Proposition 2.14) -/

/-- Proposition 2.14 (`main.tex:286-291`, forward direction for arbitrary index sets): if a direct
product `∀ i, R i` is $\delta$-reversible, then every factor `R i` is $\delta$-reversible. -/
theorem isDeltaReversible_of_pi {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)]
    (h : IsDeltaReversible (∀ i, R i)) (i : ι) :
    IsDeltaReversible (R i) := by
  classical
  refine isDeltaReversible_of_retract (Pi.evalRingHom R i)
    (fun r ↦ ⟨Function.update (0 : ∀ j, R j) i r, by simp⟩)
    (Function.update (0 : ∀ j, R j) i) ?_ ?_ ?_ h
  · funext j
    by_cases hj : j = i <;> simp [hj]
  · intro a b
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · intro a
    simp

/-- Sharp repair of the product radical formula (`main.tex:298-299`) for finite index sets:
`x ∈ δ(∏ i, R i)` if and only if `∀ i, x i ∈ δ(R i)`. -/
theorem mem_zhouRadical_pi_iff {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, Ring (R i)]
    {x : ∀ i, R i} :
    x ∈ zhouRadical (∀ i, R i) ↔ ∀ i, x i ∈ zhouRadical (R i) := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun hx i ↦ mem_zhouRadical_of_surjective (Pi.evalRingHom R i)
    (fun r ↦ ⟨Function.update 0 i r, by simp⟩) hx, fun hx ↦ ?_⟩
  rw [mem_zhouRadical_iff_forall_isCoatom_isEssential]
  intro M hM hE
  let e : ι → (∀ i, R i) := fun i ↦ Pi.single i (1 : R i)
  have hsum_e : ∑ i : ι, e i = 1 := by
    funext j
    simp [e]
  have hex : ∃ i₀ : ι, e i₀ ∉ M := by
    by_contra hall
    push Not at hall
    have h1M : (1 : ∀ i, R i) ∈ M := hsum_e ▸ M.sum_mem fun i _ ↦ hall i
    have hM_top : M = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      simpa using M.smul_mem (op y) h1M
    exact hM.1 hM_top
  rcases hex with ⟨i₀, hi₀⟩
  have he_other : ∀ j : ι, j ≠ i₀ → e j ∈ M := by
    intro j hj
    by_contra hjM
    have hsup : Submodule.span (∀ i, R i)ᵐᵒᵖ ({e j} : Set (∀ i, R i)) ⊔ M = ⊤ := by
      refine hM.2 _ (lt_of_le_of_ne le_sup_right fun h ↦ hjM ?_)
      rw [← Submodule.span_singleton_le_iff_mem]
      exact h ▸ le_sup_left
    have h1 : (1 : ∀ i, R i) ∈ Submodule.span (∀ i, R i)ᵐᵒᵖ ({e j} : Set (∀ i, R i)) ⊔ M := by
      rw [hsup]; trivial
    rw [Submodule.mem_sup] at h1
    rcases h1 with ⟨a, ha, m, hm, ham⟩
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨⟨r⟩, rfl⟩
    change e j * r + m = 1 at ham
    have hzero : e j * r * e i₀ = 0 := by
      funext k
      by_cases hkj : k = j
      · subst hkj
        simp [e, hj]
      · simp [e, hkj]
    have hei₀_eq : e i₀ = m * e i₀ := by
      calc e i₀ = (e j * r + m) * e i₀ := by rw [ham, one_mul]
        _ = e j * r * e i₀ + m * e i₀ := add_mul _ _ _
        _ = m * e i₀ := by rw [hzero, zero_add]
    exact hi₀ (hei₀_eq ▸ M.smul_mem (op (e i₀)) hm)
  let M₀ : Submodule (R i₀)ᵐᵒᵖ (R i₀) :=
    { carrier := {r : R i₀ | Pi.single i₀ r ∈ M}
      add_mem' := fun {a b} ha hb ↦ by
        change Pi.single i₀ (a + b) ∈ M
        rw [Pi.single_add]
        exact M.add_mem ha hb
      zero_mem' := by change Pi.single i₀ 0 ∈ M; simp
      smul_mem' := fun s a ha ↦ by
        change Pi.single i₀ (a * unop s) ∈ M
        have hmul : Pi.single i₀ (a * unop s) =
            op (Pi.single i₀ (unop s)) • Pi.single i₀ a := by
          funext k
          by_cases hk : k = i₀
          · subst hk; simp
          · simp [hk]
        rw [hmul]
        exact M.smul_mem _ ha }
  have hmem_M_iff : ∀ y : ∀ i, R i, y ∈ M ↔ y i₀ ∈ M₀ := fun y ↦ by
    have hy_decomp : y = Pi.single i₀ (y i₀) + ∑ j ∈ Finset.univ.erase i₀, y * e j := by
      have h1 : y = ∑ j : ι, y * e j := by
        calc y = y * 1 := (mul_one y).symm
          _ = y * ∑ j : ι, e j := by rw [hsum_e]
          _ = ∑ j : ι, y * e j := Finset.mul_sum _ _ _
      have h2 : y * e i₀ = Pi.single i₀ (y i₀) := by
        funext k
        by_cases hk : k = i₀
        · subst hk; simp [e]
        · simp [e, hk]
      calc y = ∑ j : ι, y * e j := h1
        _ = y * e i₀ + ∑ j ∈ Finset.univ.erase i₀, y * e j :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        _ = Pi.single i₀ (y i₀) + ∑ j ∈ Finset.univ.erase i₀, y * e j := by rw [h2]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, y * e j ∈ M := by
      refine M.sum_mem fun j hj ↦ ?_
      have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have hcomm : y * e j = op y • e j := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [e]
        · simp [e, hk]
      rw [hcomm]
      exact M.smul_mem (op y) (he_other j hne)
    constructor
    · intro hyM
      change Pi.single i₀ (y i₀) ∈ M
      have hsub : Pi.single i₀ (y i₀) = y - ∑ j ∈ Finset.univ.erase i₀, y * e j :=
        eq_sub_of_add_eq hy_decomp.symm
      rw [hsub]
      exact M.sub_mem hyM hrest
    · intro hy0
      exact hy_decomp ▸ M.add_mem hy0 hrest
  have hM₀_coatom : IsCoatom M₀ := by
    refine ⟨fun htop ↦ hi₀ ?_, fun K hMK ↦ ?_⟩
    · have : (1 : R i₀) ∈ M₀ := by rw [htop]; trivial
      exact this
    · rw [Submodule.eq_top_iff']
      have hnot : ¬ K ≤ M₀ := not_le_of_gt hMK
      rw [IsConcreteLE.not_le_iff_exists] at hnot
      rcases hnot with ⟨r, hrK, hrM₀⟩
      have hsup : Submodule.span (∀ i, R i)ᵐᵒᵖ ({Pi.single i₀ r} : Set (∀ i, R i)) ⊔ M = ⊤ := by
        refine hM.2 _ (lt_of_le_of_ne le_sup_right fun h ↦ hrM₀ ?_)
        change Pi.single i₀ r ∈ M
        rw [← Submodule.span_singleton_le_iff_mem]
        exact h ▸ le_sup_left
      have h1 : (1 : ∀ i, R i) ∈
          Submodule.span (∀ i, R i)ᵐᵒᵖ ({Pi.single i₀ r} : Set (∀ i, R i)) ⊔ M := by
        rw [hsup]; trivial
      rw [Submodule.mem_sup] at h1
      rcases h1 with ⟨a, ha, m, hm, ham⟩
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨⟨s⟩, rfl⟩
      change Pi.single i₀ r * s + m = 1 at ham
      have h1K : (1 : R i₀) ∈ K := by
        have heval : r * s i₀ + m i₀ = 1 := by
          have := congr_fun ham i₀
          simpa using this
        have hrm : r * s i₀ ∈ K := K.smul_mem (op (s i₀)) hrK
        have hmK : m i₀ ∈ K := hMK.le ((hmem_M_iff m).mp hm)
        exact heval ▸ K.add_mem hrm hmK
      intro y
      simpa using K.smul_mem (op y) h1K
  have hM₀_ess : TauCeti.IsEssential M₀ := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro r hr
    have hr_single : Pi.single i₀ r ≠ (0 : ∀ i, R i) := by
      intro h0
      exact hr (by simpa using congr_fun h0 i₀)
    obtain ⟨s, hsM, hs0⟩ :=
      (TauCeti.isEssential_iff_forall_exists_smul.mp hE) (Pi.single i₀ r) hr_single
    have hmul_eq : s • Pi.single i₀ r = Pi.single i₀ (r * (unop s) i₀) := by
      funext k
      by_cases hk : k = i₀
      · subst hk; simp
      · simp [hk]
    rw [hmul_eq] at hsM hs0
    refine ⟨op ((unop s) i₀), hsM, fun h0 ↦ hs0 ?_⟩
    have h0' : r * (unop s) i₀ = 0 := h0
    rw [h0', Pi.single_zero]
  have hxi₀ : x i₀ ∈ M₀ :=
    mem_zhouRadical_iff_forall_isCoatom_isEssential.mp (hx i₀) M₀ hM₀_coatom hM₀_ess
  exact (hmem_M_iff x).mpr hxi₀

/-- Sharp repair of Proposition 2.14 (`main.tex:286-291`) for finite index sets: a finite direct
product `∀ i, R i` is $\delta$-reversible if and only if each factor `R i` is
$\delta$-reversible. -/
theorem isDeltaReversible_pi_iff {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, Ring (R i)] :
    IsDeltaReversible (∀ i, R i) ↔ ∀ i, IsDeltaReversible (R i) := by
  refine ⟨fun h i ↦ isDeltaReversible_of_pi h i, fun h ↦ isDeltaReversible_iff.mpr fun a b hab ↦ ?_⟩
  rw [mem_zhouRadical_pi_iff]
  intro i
  exact isDeltaReversible_iff.mp (h i) (congr_fun hab i)

private def boolFamily.{u, v} (A : Type u) (B : Type v) : Bool → Type (max u v)
  | false => ULift.{u} B
  | true => ULift.{v} A

private instance instRingBoolFamily.{u, v} (A : Type u) (B : Type v) [Ring A] [Ring B] :
    ∀ b : Bool, Ring (boolFamily A B b)
  | false => inferInstanceAs (Ring (ULift.{u} B))
  | true => inferInstanceAs (Ring (ULift.{v} A))

private def prodEquivPiBool.{u, v} (A : Type u) (B : Type v) [Ring A] [Ring B] :
    A × B ≃+* ∀ b : Bool, boolFamily A B b where
  toFun p := fun
    | false => ULift.up p.2
    | true => ULift.up p.1
  invFun f := ((f true).down, (f false).down)
  left_inv _ := rfl
  right_inv f := funext fun b ↦ by cases b <;> rfl
  map_mul' _ _ := funext fun b ↦ by cases b <;> rfl
  map_add' _ _ := funext fun b ↦ by cases b <;> rfl

private def uliftRingEquiv.{u, v} (A : Type u) [Ring A] : ULift.{v} A ≃+* A where
  toFun x := x.down
  invFun x := ULift.up x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Binary product radical formula: `(a, b) ∈ δ(R × S) ↔ a ∈ δ(R) ∧ b ∈ δ(S)`. -/
theorem mem_zhouRadical_prod_iff {S : Type*} [Ring S] {x : R × S} :
    x ∈ zhouRadical (R × S) ↔ x.1 ∈ zhouRadical R ∧ x.2 ∈ zhouRadical S := by
  rw [← mem_zhouRadical_equiv_iff (prodEquivPiBool R S), mem_zhouRadical_pi_iff, Bool.forall_bool]
  constructor
  · rintro ⟨hf, ht⟩
    exact ⟨(mem_zhouRadical_equiv_iff (uliftRingEquiv R)).mpr ht,
      (mem_zhouRadical_equiv_iff (uliftRingEquiv S)).mpr hf⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_zhouRadical_equiv_iff (uliftRingEquiv S)).mp h2,
      (mem_zhouRadical_equiv_iff (uliftRingEquiv R)).mp h1⟩

/-- Binary product specialization of Proposition 2.14: `R × S` is $\delta$-reversible if and only if
both `R` and `S` are $\delta$-reversible. -/
theorem isDeltaReversible_prod_iff {S : Type*} [Ring S] :
    IsDeltaReversible (R × S) ↔ IsDeltaReversible R ∧ IsDeltaReversible S := by
  rw [isDeltaReversible_equiv_iff (prodEquivPiBool R S), isDeltaReversible_pi_iff, Bool.forall_bool]
  constructor
  · rintro ⟨hf, ht⟩
    exact ⟨(isDeltaReversible_equiv_iff (uliftRingEquiv R)).mp ht,
      (isDeltaReversible_equiv_iff (uliftRingEquiv S)).mp hf⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(isDeltaReversible_equiv_iff (uliftRingEquiv S)).mpr h2,
      (isDeltaReversible_equiv_iff (uliftRingEquiv R)).mpr h1⟩

private theorem socle_pi_subset_finite_support {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] :
    ∀ x ∈ rightSocleIdeal (∀ i, R i), {i : ι | x i ≠ 0}.Finite := by
  classical
  let P := ∀ i, R i
  let F : Submodule Pᵐᵒᵖ P :=
    { carrier := {x : P | {i : ι | x i ≠ 0}.Finite}
      add_mem' := fun {x y} hx hy ↦
        (hx.union hy).subset fun i hi ↦ by
          by_contra hxy
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hxy
          exact hi (by change x i + y i = 0; rw [hxy.1, hxy.2, add_zero])
      zero_mem' := by
        have h0 : {i : ι | (0 : P) i ≠ 0} = ∅ := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
          rfl
        change {i : ι | (0 : P) i ≠ 0}.Finite
        rw [h0]
        exact Set.finite_empty
      smul_mem' := fun r x hx ↦
        hx.subset fun i hi ↦ by
          by_contra hxi
          simp only [Set.mem_ofPred_eq, not_not] at hxi
          exact hi (by change x i * (unop r) i = 0; rw [hxi, zero_mul]) }
  have hle : TauCeti.socle Pᵐᵒᵖ P ≤ F := by
    refine TauCeti.socle_le fun K hK ↦ ?_
    have hK_ne : K ≠ ⊥ := by
      intro hbot
      have hbt : (⊥ : Submodule Pᵐᵒᵖ K) = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro ⟨x, hx⟩
        have hx0 : x = 0 := by rw [hbot] at hx; exact (Submodule.mem_bot _).mp hx
        have hx_zero : (⟨x, hx⟩ : K) = 0 := Subtype.ext hx0
        rw [hx_zero]
        exact Submodule.zero_mem _
      exact hK.bot_ne_top hbt
    rw [Submodule.ne_bot_iff] at hK_ne
    rcases hK_ne with ⟨x₀, hx₀K, hx₀_ne⟩
    have hex : ∃ i₀ : ι, x₀ i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx₀_ne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    let K' : Submodule Pᵐᵒᵖ K :=
      { carrier := {y : K | ∀ j : ι, j ≠ i₀ → y.1 j = 0}
        add_mem' := fun {y z} hy hz j hj ↦ by
          change y.1 j + z.1 j = 0
          rw [hy j hj, hz j hj, add_zero]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun r y hy j hj ↦ by
          change y.1 j * (unop r) j = 0
          rw [hy j hj, zero_mul] }
    have hK'_ne : K' ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨op (Pi.single i₀ (1 : R i₀)) • ⟨x₀, hx₀K⟩, ?_, ?_⟩
      · intro j hj
        change x₀ j * Pi.single i₀ (1 : R i₀) j = 0
        simp [hj]
      · intro h0
        have hval : x₀ i₀ * Pi.single i₀ (1 : R i₀) i₀ = 0 :=
          congr_fun (congrArg Subtype.val h0) i₀
        simp [hi₀] at hval
    have hK'_top : K' = ⊤ := (hK.eq_bot_or_eq_top K').resolve_left hK'_ne
    intro x hx
    have hx' : (⟨x, hx⟩ : K) ∈ K' := by rw [hK'_top]; trivial
    exact (Set.finite_singleton i₀).subset fun j hj ↦ by
      by_contra hne
      exact hj (hx' j hne)
  intro x hx
  exact hle ((mem_rightSocleIdeal_iff).mp hx)

private theorem exists_vonNeumann_inv_matrix_fin_two_zmod_two
    (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    ∃ N : Matrix (Fin 2) (Fin 2) (ZMod 2), M * N * M = M := by
  decide +revert

private theorem zhouRadical_matrix_fin_two_zmod_two_eq_top :
    zhouRadical (Matrix (Fin 2) (Fin 2) (ZMod 2)) = ⊤ := by
  have hrow_simple : ∀ r : Fin 2,
      IsSimpleModule (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ
        (Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ
          ({Matrix.single r (0 : Fin 2) (1 : ZMod 2)} :
            Set (Matrix (Fin 2) (Fin 2) (ZMod 2)))) := by
    intro r
    let e : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single r (0 : Fin 2) (1 : ZMod 2)
    let S : Submodule (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ
        (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
      Submodule.span (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ ({e} : Set _)
    have hmem_S : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
        M ∈ S ↔ ∀ i : Fin 2, i ≠ r → ∀ j : Fin 2, M i j = 0 := by
      intro M
      constructor
      · intro hM
        rw [Submodule.mem_span_singleton] at hM
        rcases hM with ⟨⟨B⟩, rfl⟩
        intro i hi j
        change (e * B) i j = 0
        simp [e, Matrix.mul_apply, hi.symm]
      · intro hM
        rw [Submodule.mem_span_singleton]
        let B : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
          Matrix.of fun i j ↦ if i = 0 then M r j else 0
        refine ⟨op B, ?_⟩
        ext i j
        change (e * B) i j = M i j
        by_cases hir : i = r
        · subst hir
          simp [e, B, Matrix.mul_apply]
        · rw [hM i hir j]
          simp [e, B, Matrix.mul_apply, Ne.symm hir]
    have hS_nontriv : Nontrivial S := by
      refine ⟨⟨e, Submodule.subset_span (Set.mem_singleton e)⟩, 0, fun h ↦ ?_⟩
      have h0 : e r 0 = 0 := congrArg (fun x : S ↦ x.1 r 0) h
      simp [e] at h0
    rw [isSimpleModule_iff]
    refine ⟨fun K ↦ ?_⟩
    by_cases hK : K = ⊥
    · exact Or.inl hK
    · refine Or.inr ?_
      rw [Submodule.eq_top_iff']
      rw [← ne_eq, Submodule.ne_bot_iff] at hK
      rcases hK with ⟨X, hXK, hX0⟩
      have hex : ∃ j : Fin 2, X.1 r j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hX0
        apply Subtype.ext
        ext i j
        by_cases hir : i = r
        · subst hir; exact hall j
        · exact (hmem_S X.1).mp X.2 i hir j
      rcases hex with ⟨j₀, hj₀⟩
      have hj₀_one : X.1 r j₀ = 1 := by
        generalize X.1 r j₀ = u at hj₀ ⊢
        fin_cases u
        · exact absurd rfl hj₀
        · rfl
      have he_K : (⟨e, Submodule.subset_span (Set.mem_singleton e)⟩ : S) ∈ K := by
        let C : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single j₀ (0 : Fin 2) (1 : ZMod 2)
        have hXC : op C • X = ⟨e, Submodule.subset_span (Set.mem_singleton e)⟩ := by
          apply Subtype.ext
          ext i j
          change (X.1 * C) i j = e i j
          by_cases hir : i = r
          · subst hir
            fin_cases j <;> fin_cases j₀ <;>
              simp_all [e, C, Matrix.mul_apply, Fin.sum_univ_two]
          · have hXi0 := (hmem_S X.1).mp X.2 i hir 0
            have hXi1 := (hmem_S X.1).mp X.2 i hir 1
            fin_cases j <;>
              simp [e, C, Matrix.mul_apply, Fin.sum_univ_two, Ne.symm hir, hXi0, hXi1]
        exact hXC ▸ K.smul_mem (op C) hXK
      intro Y
      have hY := Y.2
      rw [Submodule.mem_span_singleton] at hY
      rcases hY with ⟨⟨B⟩, hB⟩
      have hY_eq : Y = op B • ⟨e, Submodule.subset_span (Set.mem_singleton e)⟩ :=
        Subtype.ext hB.symm
      rw [hY_eq]
      exact K.smul_mem (op B) he_K
  have h1_socle : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
      rightSocleIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
    rw [mem_rightSocleIdeal_iff]
    have h0_mem : Matrix.single (0 : Fin 2) 0 (1 : ZMod 2) ∈
        TauCeti.socle (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
      TauCeti.le_socle (hrow_simple 0) (Submodule.subset_span (Set.mem_singleton _))
    have h1_mem : Matrix.single (1 : Fin 2) 1 (1 : ZMod 2) ∈
        TauCeti.socle (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
      refine TauCeti.le_socle (hrow_simple 1) ?_
      rw [Submodule.mem_span_singleton]
      refine ⟨op (Matrix.single (0 : Fin 2) 1 (1 : ZMod 2)), ?_⟩
      change Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ZMod 2) *
          Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2) =
        Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ZMod 2)
      decide
    have hsum : Matrix.single (0 : Fin 2) 0 (1 : ZMod 2) +
        Matrix.single (1 : Fin 2) 1 (1 : ZMod 2) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
      decide
    exact hsum ▸ (TauCeti.socle _ _).add_mem h0_mem h1_mem
  exact Ideal.eq_top_of_isUnit_mem _ (rightSocleIdeal_le_zhouRadical h1_socle) isUnit_one

/-- Counterexample to Proposition 2.14 (`main.tex:286-301`) for infinite index sets: every factor
$M_2(\mathbb{Z}/2\mathbb{Z})$ is semisimple and hence $\delta$-reversible, yet the countable direct
product $\prod_{n \in \mathbb{N}} M_2(\mathbb{Z}/2\mathbb{Z})$ is neither $\delta$-reversible nor
has $\delta = \top$. -/
theorem not_isDeltaReversible_pi_nat_matrix_fin_two_zmod_two :
    (∀ _ : ℕ, IsDeltaReversible (Matrix (Fin 2) (Fin 2) (ZMod 2))) ∧
      ¬ IsDeltaReversible (ℕ → Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      zhouRadical (ℕ → Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ ⊤ := by
  let P := ℕ → Matrix (Fin 2) (Fin 2) (ZMod 2)
  have hA_rev : IsDeltaReversible (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    isDeltaReversible_iff.mpr fun _ _ _ ↦ by
      rw [zhouRadical_matrix_fin_two_zmod_two_eq_top]
      trivial
  have hJ_bot : Ring.jacobson (P ⧸ rightSocleIdeal P) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    let y : P := fun n ↦ Classical.choose (exists_vonNeumann_inv_matrix_fin_two_zmod_two (x n))
    have hxyx : x * y * x = x :=
      funext fun n ↦ Classical.choose_spec (exists_vonNeumann_inv_matrix_fin_two_zmod_two (x n))
    let qx : P ⧸ rightSocleIdeal P := Ideal.Quotient.mk (rightSocleIdeal P) x
    let qy : P ⧸ rightSocleIdeal P := Ideal.Quotient.mk (rightSocleIdeal P) y
    have hq_vnr : qx * qy * qx = qx := by
      change Ideal.Quotient.mk (rightSocleIdeal P) x *
          Ideal.Quotient.mk (rightSocleIdeal P) y *
          Ideal.Quotient.mk (rightSocleIdeal P) x =
        Ideal.Quotient.mk (rightSocleIdeal P) x
      rw [← map_mul, ← map_mul, hxyx]
    have hu : IsUnit (1 + qx * (-qy)) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hq (-qy)
    obtain ⟨u, hu_eq⟩ := hu
    have hmul0 : (1 + qx * (-qy)) * qx = 0 := by
      calc (1 + qx * (-qy)) * qx = qx - qx * qy * qx := by noncomm_ring
        _ = 0 := by rw [hq_vnr, sub_self]
    calc qx = ↑u⁻¹ * (↑u * qx) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * ((1 + qx * (-qy)) * qx) := by rw [hu_eq]
      _ = 0 := by rw [hmul0, mul_zero]
  have hrad_eq_soc : zhouRadical P = rightSocleIdeal P := by
    ext x
    rw [mem_zhouRadical_iff_mk_mem_jacobson_quotient_rightSocleIdeal, hJ_bot,
      Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  let a : P := fun _ ↦ Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ZMod 2)
  let b : P := fun _ ↦ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2)
  have hab : a * b = 0 := by
    funext _
    change Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ZMod 2) *
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2) = 0
    decide
  have hba_eq : b * a = b := by
    funext _
    change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2) *
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ZMod 2) =
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2)
    decide
  have hba_not_rad : b * a ∉ zhouRadical P := by
    rw [hrad_eq_soc, hba_eq]
    intro hmem
    have hfin : {n : ℕ | b n ≠ 0}.Finite := socle_pi_subset_finite_support b hmem
    have huniv : {n : ℕ | b n ≠ 0} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h0
      have h01 : b n 0 1 = 0 := by rw [h0]; rfl
      simp [b] at h01
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  refine ⟨fun _ ↦ hA_rev, fun hP ↦ hba_not_rad (isDeltaReversible_iff.mp hP hab),
    fun htop ↦ hba_not_rad ?_⟩
  rw [htop]
  trivial

/-! ### 3. Corners $eRe$ of $\delta$-Reversible Rings (Proposition 2.15) -/

/-- For any idempotent `e ∈ R`, compression maps $\delta(R)$ into $\delta(eRe)$, i.e.
$e\delta(R)e \subseteq \delta(eRe)$. -/
theorem compress_mem_zhouRadical_corner {e : R} (he : IsIdempotentElem e)
    {x : R} (hx : x ∈ zhouRadical R) :
    he.compress x ∈ zhouRadical he.Corner := by
  rw [mem_zhouRadical_iff_forall_sup_eq_top_isCompl]
  intro K hK
  let L : Submodule Rᵐᵒᵖ R :=
    { carrier := {l : R | ∀ r : R, he.compress (l * r) ∈ K}
      add_mem' := fun {a b} ha hb r ↦ by
        change he.compress ((a + b) * r) ∈ K
        rw [add_mul, he.compress_add]
        exact K.add_mem (ha r) (hb r)
      zero_mem' := fun r ↦ by
        rw [zero_mul, he.compress_zero]
        exact K.zero_mem
      smul_mem' := fun s a ha r ↦ by
        change he.compress (a * unop s * r) ∈ K
        rw [mul_assoc]
        exact ha (unop s * r) }
  have h1e_L : 1 - e ∈ L := by
    intro r
    have hzero : he.compress ((1 - e) * r) = 0 := by
      apply Subtype.ext
      rw [he.val_compress, IsIdempotentElem.Corner.val_zero]
      calc e * ((1 - e) * r) * e = (e - e * e) * r * e := by noncomm_ring
        _ = 0 := by rw [he.eq, sub_self, zero_mul, zero_mul]
    rw [hzero]
    exact K.zero_mem
  have hK_L : ∀ k ∈ K, k.1 ∈ L := by
    intro k hk r
    have heq : he.compress (k.1 * r) = op (he.compress r) • k := by
      apply Subtype.ext
      rw [he.val_compress]
      change e * (k.1 * r) * e = (k * he.compress r).1
      calc e * (k.1 * r) * e = (e * k.1) * r * e := by simp only [mul_assoc]
        _ = k.1 * r * e := by rw [he.mul_corner_val k]
        _ = (k.1 * e) * r * e := by rw [he.corner_val_mul k]
        _ = k.1 * (e * r * e) := by simp only [mul_assoc]
        _ = (k * he.compress r).1 := by
          rw [IsIdempotentElem.Corner.val_mul, he.val_compress]
    rw [heq]
    exact K.smul_mem (op (he.compress r)) hk
  have hL_compress : ∀ l ∈ L, he.compress l ∈ K := fun l hl ↦ by
    simpa [mul_one] using hl 1
  have hsup : Submodule.span Rᵐᵒᵖ ({e * x * e} : Set R) ⊔ L = ⊤ := by
    have h1K : (1 : he.Corner) ∈
        Submodule.span he.Cornerᵐᵒᵖ ({he.compress x} : Set he.Corner) ⊔ K := by
      rw [hK]; trivial
    rw [Submodule.mem_sup] at h1K
    rcases h1K with ⟨a, ha, k, hk, hak⟩
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨⟨c⟩, rfl⟩
    change he.compress x * c + k = 1 at hak
    have he_eq : (e * x * e) * c.1 + k.1 = e := by
      have hval := congrArg Subtype.val hak
      rw [IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_mul,
        he.val_compress, IsIdempotentElem.Corner.val_one] at hval
      exact hval
    have h1_mem : (1 : R) ∈ Submodule.span Rᵐᵒᵖ ({e * x * e} : Set R) ⊔ L := by
      have hleft : (e * x * e) * c.1 ∈ Submodule.span Rᵐᵒᵖ ({e * x * e} : Set R) := by
        change op c.1 • (e * x * e) ∈ Submodule.span Rᵐᵒᵖ ({e * x * e} : Set R)
        exact Submodule.smul_mem _ (op c.1) (Submodule.subset_span (Set.mem_singleton _))
      have hright : k.1 + (1 - e) ∈ L := L.add_mem (hK_L k hk) h1e_L
      have hsum : (e * x * e) * c.1 + (k.1 + (1 - e)) = 1 := by
        rw [← add_assoc, he_eq, add_sub_cancel]
      exact hsum ▸ Submodule.add_mem_sup hleft hright
    rw [Submodule.eq_top_iff']
    intro r
    simpa using (Submodule.span Rᵐᵒᵖ ({e * x * e} : Set R) ⊔ L).smul_mem (op r) h1_mem
  have hexe_rad : e * x * e ∈ zhouRadical R :=
    Ideal.mul_mem_right e (zhouRadical R) ((zhouRadical R).mul_mem_left e hx)
  obtain ⟨Y, hY⟩ := mem_zhouRadical_iff_forall_sup_eq_top_isCompl.mp hexe_rad L hsup
  have h1LY : (1 : R) ∈ L ⊔ Y := by
    rw [codisjoint_iff.mp hY.2]; trivial
  rw [Submodule.mem_sup] at h1LY
  rcases h1LY with ⟨f, hfL, y, hyY, hfy⟩
  have hf_mul : ∀ l ∈ L, f * l = l := fun l hl ↦ by
    have hsum : f * l + y * l = l := by rw [← add_mul, hfy, one_mul]
    have hyl_L : y * l ∈ L := by
      have : y * l = l - f * l := eq_sub_of_add_eq' hsum
      rw [this]
      exact L.sub_mem hl (L.smul_mem (op l) hfL)
    have hyl_Y : y * l ∈ Y := Y.smul_mem (op l) hyY
    have hyl0 : y * l = 0 := by
      have hbot : L ⊓ Y = ⊥ := disjoint_iff.mp hY.1
      have : y * l ∈ (⊥ : Submodule Rᵐᵒᵖ R) := hbot ▸ ⟨hyl_L, hyl_Y⟩
      simpa using this
    rwa [hyl0, add_zero] at hsum
  have hff : f * f = f := hf_mul f hfL
  have hf1e : f * (1 - e) = 1 - e := hf_mul (1 - e) h1e_L
  have hfe : f * e = f - 1 + e := by
    have : f - f * e = 1 - e := by rwa [mul_sub, mul_one] at hf1e
    calc f * e = f - (f - f * e) := by abel
      _ = f - (1 - e) := by rw [this]
      _ = f - 1 + e := by abel
  let g : he.Corner := he.compress f
  have hgK : g ∈ K := hL_compress f hfL
  have hgg : g * g = g := by
    apply Subtype.ext
    rw [IsIdempotentElem.Corner.val_mul, he.val_compress]
    have h1 : e * (f * e) = e * f := by
      rw [hfe]
      calc e * (f - 1 + e) = e * f - e + e * e := by noncomm_ring
        _ = e * f := by rw [he.eq, sub_add_cancel]
    calc (e * f * e) * (e * f * e) = e * (f * e) * e * f * e := by simp only [mul_assoc]
      _ = (e * f) * e * f * e := by rw [h1]
      _ = e * (f * e) * f * e := by simp only [mul_assoc]
      _ = (e * f) * f * e := by rw [h1]
      _ = e * (f * f) * e := by simp only [mul_assoc]
      _ = e * f * e := by rw [hff]
  have hgk : ∀ k ∈ K, g * k = k := fun k hk ↦ by
    apply Subtype.ext
    rw [IsIdempotentElem.Corner.val_mul, he.val_compress]
    calc e * f * e * k.1 = e * f * (e * k.1) := by simp only [mul_assoc]
      _ = e * f * k.1 := by rw [he.mul_corner_val k]
      _ = e * (f * k.1) := by rw [mul_assoc]
      _ = e * k.1 := by rw [hf_mul k.1 (hK_L k hk)]
      _ = k.1 := he.mul_corner_val k
  refine ⟨Submodule.span he.Cornerᵐᵒᵖ ({1 - g} : Set he.Corner),
    disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro z ⟨hzK, hzY⟩
    change z ∈ Submodule.span he.Cornerᵐᵒᵖ ({1 - g} : Set he.Corner) at hzY
    rw [Submodule.mem_span_singleton] at hzY
    rcases hzY with ⟨⟨c⟩, rfl⟩
    change (1 - g) * c ∈ K at hzK
    have hmul := hgk ((1 - g) * c) hzK
    have h0 : g * ((1 - g) * c) = 0 := by
      rw [← mul_assoc, mul_sub, mul_one, hgg, sub_self, zero_mul]
    exact hmul.symm.trans h0
  · rw [Submodule.eq_top_iff']
    intro z
    have hleft : g * z ∈ K := K.smul_mem (op z) hgK
    have hright : (1 - g) * z ∈ Submodule.span he.Cornerᵐᵒᵖ ({1 - g} : Set he.Corner) :=
      Submodule.smul_mem _ (op z) (Submodule.subset_span (Set.mem_singleton _))
    have hsum : g * z + (1 - g) * z = z := by rw [← add_mul, add_sub_cancel, one_mul]
    exact hsum ▸ Submodule.add_mem_sup hleft hright

/-- Proposition 2.15 (`\label{ere}`, `main.tex:304-307`, forward direction): if `R` is
$\delta$-reversible, then every corner ring `eRe` is $\delta$-reversible. -/
theorem isDeltaReversible_corner_of_isDeltaReversible (hR : IsDeltaReversible R)
    {e : R} (he : IsIdempotentElem e) :
    IsDeltaReversible he.Corner := by
  rw [isDeltaReversible_iff]
  intro a b hab
  have hab' : a.1 * b.1 = 0 := by
    rw [← IsIdempotentElem.Corner.val_mul, hab, IsIdempotentElem.Corner.val_zero]
  have hba : he.compress (b.1 * a.1) ∈ zhouRadical he.Corner :=
    compress_mem_zhouRadical_corner he (isDeltaReversible_iff.mp hR hab')
  rwa [← IsIdempotentElem.Corner.val_mul, he.compress_val] at hba

/-- Proposition 2.15 (`\label{ere}`, `main.tex:304-307`): a ring `R` is $\delta$-reversible if and
only if `eRe` is $\delta$-reversible for every idempotent `e ∈ R`. -/
theorem isDeltaReversible_iff_forall_corner :
    IsDeltaReversible R ↔
      ∀ (e : R) (he : IsIdempotentElem e), IsDeltaReversible he.Corner := by
  refine ⟨fun hR _ he ↦ isDeltaReversible_corner_of_isDeltaReversible hR he, fun h ↦ ?_⟩
  have h1 : IsIdempotentElem (1 : R) := IsIdempotentElem.one
  let equiv1 : h1.Corner ≃+* R :=
    { toFun := Subtype.val
      invFun := h1.compress
      left_inv := h1.compress_val
      right_inv := fun r ↦ by rw [h1.val_compress, one_mul, mul_one]
      map_mul' := fun a b ↦ IsIdempotentElem.Corner.val_mul a b
      map_add' := fun a b ↦ IsIdempotentElem.Corner.val_add a b }
  exact (isDeltaReversible_equiv_iff equiv1).mp (h 1 h1)

/-- Counterexample to the proof-step equality $e\delta(R)e = \delta(eRe)$ (`main.tex:312`): in
$T_2(\mathbb{Z}/2\mathbb{Z})$ with $e = E_{00}$, we have $1 \in \delta(eRe)$ while
$e \notin \delta(R)$ (so $1 \notin e\delta(R)e$). -/
theorem exists_corner_zhouRadical_strict_inclusion :
    ∃ (e : Matrix.upperTriangularSubring (Fin 2) (ZMod 2)) (he : IsIdempotentElem e),
      (1 : he.Corner) ∈ zhouRadical he.Corner ∧
        ∀ x ∈ zhouRadical (Matrix.upperTriangularSubring (Fin 2) (ZMod 2)),
          he.compress x ≠ 1 := by
  let T := Matrix.upperTriangularSubring (Fin 2) (ZMod 2)
  let e : T := ⟨Matrix.single (0 : Fin 2) 0 (1 : ZMod 2),
    Matrix.single_mem_upperTriangularSubring (by decide) 1⟩
  have he : IsIdempotentElem e := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e]
  have h1_corner : (1 : he.Corner) ∈ zhouRadical he.Corner := by
    let equivZ2 : he.Corner ≃+* ZMod 2 :=
      { toFun := fun a ↦ a.1.1 0 0
        invFun := fun r ↦ he.compress ⟨Matrix.single (0 : Fin 2) 0 r,
          Matrix.single_mem_upperTriangularSubring (by decide) r⟩
        left_inv := fun a ↦ by
          apply Subtype.ext
          apply Subtype.ext
          ext i j
          have ha : a.1 = e * a.1 * e := by
            rw [he.mul_corner_val a, he.corner_val_mul a]
          rw [he.val_compress]
          have hmul : ∀ X : T, (e * X * e).1 i j = if i = 0 ∧ j = 0 then X.1 0 0 else 0 :=
            fun X ↦ by
              fin_cases i <;> fin_cases j <;>
                simp [e, Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
          rw [hmul, ha, hmul]
          by_cases h00 : i = 0 ∧ j = 0 <;> simp [h00]
        right_inv := fun r ↦ by
          dsimp only
          rw [he.val_compress]
          simp [e]
        map_mul' := fun a b ↦ by
          have hb10 : b.1.1 1 0 = 0 :=
            Matrix.mem_upperTriangularSubring.mp b.1.2 (by decide : (0 : Fin 2) < 1)
          simp [IsIdempotentElem.Corner.val_mul, Subring.coe_mul, Matrix.mul_apply,
            Fin.sum_univ_two, hb10]
        map_add' := fun a b ↦ by
          simp [IsIdempotentElem.Corner.val_add] }
    rw [← mem_zhouRadical_equiv_iff equivZ2, map_one,
      mem_zhouRadical_iff_forall_isCoatom_isEssential]
    intro M hM hE
    have hM_bot : M = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      by_contra hz0
      have hz1 : z = 1 := by
        fin_cases z
        · exact absurd rfl hz0
        · rfl
      have hM_top : M = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro y
        have : (1 : ZMod 2) ∈ M := hz1 ▸ hz
        simpa using M.smul_mem (op y) this
      exact hM.1 hM_top
    exact absurd (hM_bot ▸ hE) TauCeti.not_isEssential_bot
  let M : Submodule Tᵐᵒᵖ T := rightIdealOfTwoSided (Matrix.secondColIdeal2 (ZMod 2)).asIdeal
  have hmem_M : ∀ X : T, X ∈ M ↔ X.1 0 0 = 0 := fun X ↦ by
    rw [mem_rightIdealOfTwoSided_iff]
    exact Matrix.mem_secondColIdeal2
  have he_not_M : e ∉ M := by
    rw [hmem_M]
    simp [e]
  have hM_coatom : IsCoatom M := by
    refine ⟨fun htop ↦ he_not_M (by rw [htop]; trivial), fun K hMK ↦ ?_⟩
    rw [Submodule.eq_top_iff']
    have hnot : ¬ K ≤ M := not_le_of_gt hMK
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    rcases hnot with ⟨A, hAK, hAM⟩
    have hA00 : A.1 0 0 = 1 := by
      rw [hmem_M] at hAM
      generalize A.1 0 0 = u at hAM ⊢
      fin_cases u
      · exact absurd rfl hAM
      · rfl
    intro B
    by_cases hB00 : B.1 0 0 = 0
    · exact hMK.le ((hmem_M B).mpr hB00)
    · have hB00_one : B.1 0 0 = 1 := by
        generalize B.1 0 0 = u at hB00 ⊢
        fin_cases u
        · exact absurd rfl hB00
        · rfl
      have hdiff_M : B - A ∈ M := by
        rw [hmem_M]
        change B.1 0 0 - A.1 0 0 = 0
        rw [hB00_one, hA00, sub_self]
      have hsum : (B - A) + A = B := sub_add_cancel B A
      exact hsum ▸ K.add_mem (hMK.le hdiff_M) hAK
  have hM_ess : TauCeti.IsEssential M := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro A hA0
    by_cases hA00 : A.1 0 0 = 0
    · exact ⟨op (1 : T), by simpa using (hmem_M A).mpr hA00, by simpa using hA0⟩
    · have hA00_one : A.1 0 0 = 1 := by
        generalize A.1 0 0 = u at hA00 ⊢
        fin_cases u
        · exact absurd rfl hA00
        · rfl
      let e01 : T := ⟨Matrix.single (0 : Fin 2) 1 (1 : ZMod 2),
        Matrix.single_mem_upperTriangularSubring (by decide) 1⟩
      refine ⟨op e01, ?_, ?_⟩
      · change A * e01 ∈ M
        rw [hmem_M]
        simp [e01, Subring.coe_mul, Matrix.mul_apply]
      · intro h0
        have h0' : A * e01 = 0 := h0
        have h01 : (A * e01).1 0 1 = 0 := by rw [h0']; rfl
        have hcalc : (A * e01).1 0 1 = 1 := by
          simp [e01, Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA00_one]
        rw [hcalc] at h01
        exact (by decide : (1 : ZMod 2) ≠ 0) h01
  have he_not_rad : e ∉ zhouRadical T := fun hrad ↦
    he_not_M (mem_zhouRadical_iff_forall_isCoatom_isEssential.mp hrad M hM_coatom hM_ess)
  refine ⟨e, he, h1_corner, fun x hx hcomp ↦ he_not_rad ?_⟩
  have hval : e * x * e = e := by
    have := congrArg Subtype.val hcomp
    rwa [he.val_compress, IsIdempotentElem.Corner.val_one] at this
  exact hval ▸ Ideal.mul_mem_right e (zhouRadical T) ((zhouRadical T).mul_mem_left e hx)

end Papers.arxiv_2405_08942
