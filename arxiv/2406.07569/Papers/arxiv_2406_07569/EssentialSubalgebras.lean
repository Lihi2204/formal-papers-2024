module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Etale.DifferentialOperator
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2406_07569.CanonicalForm
public import TauCeti.Algebra.Module.Submodule.Essential

import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.TFAE

/-!
# Bimodule Filtration, Finiteness, and Essential Subalgebras of $\mathcal{D}(\mathcal{A})$

This module formalizes the bimodule filtration, quotient annihilator ideals $\mathfrak{b}_i,
\mathfrak{c}_i$, Noetherian finiteness, and essentiality criteria of Section 3 of V. V. Bavula,
arXiv:2406.07569v1, in Lean under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_07569

open scoped OreLocalization TensorProduct nonZeroDivisors

/-! ### 1. Bimodule filtration, quotient annihilators, and Noetherian finiteness -/

section BimoduleFiltrationAndNoetherian

section GeneralBimodule

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

variable (K A) in
/-- Order-`i` filtration piece $\mathcal{D}(A)_i$ viewed as a right $A$-submodule (`Module Aᵐᵒᵖ`)
of $\mathcal{D}(A)$ under $P \cdot a = P \circ l_a$. -/
def diffOpFiltrationRight (i : ℕ) : Submodule Aᵐᵒᵖ (diffOpSubalgebra K A) where
  carrier := {P : diffOpSubalgebra K A | (P : Module.End K A) ∈ diffOpFiltration K A i}
  add_mem' hP hQ := add_mem hP hQ
  zero_mem' := zero_mem _
  smul_mem' c {P} hP := by
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective c
    exact DifferentialOperator.comp_lsmul_mem hP a

@[simp, grind =]
theorem mem_diffOpFiltrationRight_iff {i : ℕ} {P : diffOpSubalgebra K A} :
    P ∈ diffOpFiltrationRight K A i ↔ (P : Module.End K A) ∈ diffOpFiltration K A i := Iff.rfl

/-- Left $A$-submodule $R_i = R \cap \mathcal{D}(A)_i$ of $\mathcal{D}(A)_i$. -/
def subalgFiltrationLeft {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) : Submodule A (diffOpFiltration K A i) where
  carrier := {P : diffOpFiltration K A i | (P : Module.End K A) ∈ R}
  add_mem' hP hQ := R.add_mem hP hQ
  zero_mem' := R.zero_mem
  smul_mem' a _ hP := R.mul_mem (hAR ⟨a, rfl⟩) hP

@[simp, grind =]
theorem mem_subalgFiltrationLeft_iff {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) {i : ℕ} {P : diffOpFiltration K A i} :
    P ∈ subalgFiltrationLeft hAR i ↔ (P : Module.End K A) ∈ R := Iff.rfl

/-- Right $A$-submodule $R_i = R \cap \mathcal{D}(A)_i$ of `diffOpFiltrationRight K A i`. -/
def subalgFiltrationRight {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) :
    Submodule Aᵐᵒᵖ (diffOpFiltrationRight K A i) where
  carrier := {P : diffOpFiltrationRight K A i | ((P : diffOpSubalgebra K A) : Module.End K A) ∈ R}
  add_mem' hP hQ := R.add_mem hP hQ
  zero_mem' := R.zero_mem
  smul_mem' c _ hP := by
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective c
    exact R.mul_mem hP (hAR ⟨a, rfl⟩)

@[simp, grind =]
theorem mem_subalgFiltrationRight_iff {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) {i : ℕ} {P : diffOpFiltrationRight K A i} :
    P ∈ subalgFiltrationRight hAR i ↔ ((P : diffOpSubalgebra K A) : Module.End K A) ∈ R := Iff.rfl

/-- Subalgebra $R$ viewed as a left $A$-submodule of $\mathcal{D}(A)$. -/
def subalgLeftSubmodule {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A) :
    Submodule A (diffOpSubalgebra K A) where
  carrier := Set.range (Subalgebra.inclusion hRD)
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' a := by rintro _ ⟨x, rfl⟩; exact ⟨diffOpSubalgebraMap hAR a * x, Subtype.ext rfl⟩

@[simp, grind =]
theorem mem_subalgLeftSubmodule_iff {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    {P : diffOpSubalgebra K A} :
    P ∈ subalgLeftSubmodule hAR hRD ↔ (P : Module.End K A) ∈ R :=
  ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hP ↦ ⟨⟨P.1, hP⟩, Subtype.ext rfl⟩⟩

/-- Subalgebra $R$ viewed as a right $A$-submodule (`Module Aᵐᵒᵖ`) of $\mathcal{D}(A)$. -/
def subalgRightSubmodule {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A) :
    Submodule Aᵐᵒᵖ (diffOpSubalgebra K A) where
  carrier := Set.range (Subalgebra.inclusion hRD)
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' c := by
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective c
    rintro _ ⟨x, rfl⟩; exact ⟨x * diffOpSubalgebraMap hAR a, Subtype.ext rfl⟩

@[simp, grind =]
theorem mem_subalgRightSubmodule_iff {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    {P : diffOpSubalgebra K A} :
    P ∈ subalgRightSubmodule hAR hRD ↔ (P : Module.End K A) ∈ R :=
  ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hP ↦ ⟨⟨P.1, hP⟩, Subtype.ext rfl⟩⟩

/-- Left $R$-module structure on $\mathcal{D}(A)$ for $R \le \mathcal{D}(A)$. -/
@[instance_reducible]
def moduleSubalgLeft {R : Subalgebra K (Module.End K A)} (hRD : R ≤ diffOpSubalgebra K A) :
    Module R (diffOpSubalgebra K A) :=
  Module.compHom (diffOpSubalgebra K A) (Subalgebra.inclusion hRD).toRingHom

/-- Right $R$-module structure on $\mathcal{D}(A)$ for $R \le \mathcal{D}(A)$. -/
@[instance_reducible]
def moduleSubalgRight {R : Subalgebra K (Module.End K A)} (hRD : R ≤ diffOpSubalgebra K A) :
    Module Rᵐᵒᵖ (diffOpSubalgebra K A) :=
  Module.compHom (diffOpSubalgebra K A) (Subalgebra.inclusion hRD).toRingHom.op

/-- $R$ viewed as a left $R$-submodule of $\mathcal{D}(A)$. -/
def subalgLeftRSubmodule {R : Subalgebra K (Module.End K A)} (hRD : R ≤ diffOpSubalgebra K A) :
    @Submodule R (diffOpSubalgebra K A) _ _ (moduleSubalgLeft hRD) :=
  let := moduleSubalgLeft hRD
  { carrier := Set.range (Subalgebra.inclusion hRD)
    add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
    zero_mem' := ⟨0, map_zero _⟩
    smul_mem' r := by rintro _ ⟨x, rfl⟩; exact ⟨r * x, map_mul _ r x⟩ }

/-- $R$ viewed as a right $R$-submodule of $\mathcal{D}(A)$. -/
def subalgRightRSubmodule {R : Subalgebra K (Module.End K A)} (hRD : R ≤ diffOpSubalgebra K A) :
    @Submodule Rᵐᵒᵖ (diffOpSubalgebra K A) _ _ (moduleSubalgRight hRD) :=
  let := moduleSubalgRight hRD
  { carrier := Set.range (Subalgebra.inclusion hRD)
    add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
    zero_mem' := ⟨0, map_zero _⟩
    smul_mem' r := by
      obtain ⟨r, rfl⟩ := MulOpposite.op_surjective r
      rintro _ ⟨x, rfl⟩; exact ⟨x * r, map_mul _ x r⟩ }

/-- Left quotient annihilator ideal $\mathfrak{b}_i = \mathrm{ann}_A(\mathcal{D}(A)_i / R_i) =
\{a \in A \mid l_a \mathcal{D}(A)_i \subseteq R\}$. -/
def leftQuotAnn {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) : Ideal A where
  carrier := {a : A | ∀ P ∈ diffOpFiltration K A i, Algebra.lmul K A a ∘ₗ P ∈ R}
  add_mem' ha hb P hP := by rw [map_add, LinearMap.add_comp]; exact R.add_mem (ha P hP) (hb P hP)
  zero_mem' _ _ := by simp
  smul_mem' c a ha P hP := by
    change Algebra.lmul K A (c * a) * P ∈ R
    rw [map_mul, mul_assoc]
    exact R.mul_mem (hAR ⟨c, rfl⟩) (ha P hP)

@[simp, grind =]
theorem mem_leftQuotAnn_iff {R : Subalgebra K (Module.End K A)}
    {hAR : (Algebra.lmul K A).range ≤ R} {i : ℕ} {a : A} :
    a ∈ leftQuotAnn hAR i ↔ ∀ P ∈ diffOpFiltration K A i, Algebra.lmul K A a ∘ₗ P ∈ R := Iff.rfl

/-- Identification $\mathfrak{b}_i = \mathrm{ann}_A(\mathcal{D}(A)_i / R_i)$. -/
theorem leftQuotAnn_eq_annihilator {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) :
    leftQuotAnn hAR i =
      Module.annihilator A (diffOpFiltration K A i ⧸ subalgFiltrationLeft hAR i) := by
  ext a
  rw [Module.mem_annihilator, mem_leftQuotAnn_iff]
  simp only [Submodule.Quotient.forall, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, mem_subalgFiltrationLeft_iff]
  exact ⟨fun h P ↦ h P.1 P.2, fun h P hP ↦ h ⟨P, hP⟩⟩

/-- Right quotient annihilator ideal
$\mathfrak{c}_i = \{a \in A \mid \mathcal{D}(A)_i l_a \subseteq R\}$. -/
def rightQuotAnn {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) : Ideal A where
  carrier := {a : A | ∀ P ∈ diffOpFiltration K A i, P ∘ₗ Algebra.lmul K A a ∈ R}
  add_mem' ha hb P hP := by rw [map_add, LinearMap.comp_add]; exact R.add_mem (ha P hP) (hb P hP)
  zero_mem' _ _ := by simp
  smul_mem' c a ha P hP := by
    change P * Algebra.lmul K A (c * a) ∈ R
    rw [mul_comm c a, map_mul, ← mul_assoc]
    exact R.mul_mem (ha P hP) (hAR ⟨c, rfl⟩)

@[simp, grind =]
theorem mem_rightQuotAnn_iff {R : Subalgebra K (Module.End K A)}
    {hAR : (Algebra.lmul K A).range ≤ R} {i : ℕ} {a : A} :
    a ∈ rightQuotAnn hAR i ↔ ∀ P ∈ diffOpFiltration K A i, P ∘ₗ Algebra.lmul K A a ∈ R := Iff.rfl

/-- Identification of $\mathfrak{c}_i$ with
$\mathrm{ann}_{A^{\mathrm{op}}}(\mathcal{D}(A)_i / R_i)$. -/
theorem mem_annihilator_subalgFiltrationRight_iff {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) (a : A) :
    MulOpposite.op a ∈
        Module.annihilator Aᵐᵒᵖ (diffOpFiltrationRight K A i ⧸ subalgFiltrationRight hAR i) ↔
      a ∈ rightQuotAnn hAR i := by
  rw [Module.mem_annihilator, mem_rightQuotAnn_iff]
  simp only [Submodule.Quotient.forall, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, mem_subalgFiltrationRight_iff]
  exact ⟨fun h P hP ↦ h ⟨⟨P, (mem_diffOpSubalgebra_iff K A).mpr ⟨i, hP⟩⟩, hP⟩,
    fun h P ↦ h P.1.1 P.2⟩

@[simp, grind =]
theorem leftQuotAnn_zero {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) : leftQuotAnn hAR 0 = ⊤ :=
  eq_top_iff.mpr fun a _ _ hP ↦ by
    rw [diffOpFiltration_zero_eq_range_lmul] at hP; exact R.mul_mem (hAR ⟨a, rfl⟩) (hAR hP)

@[simp, grind =]
theorem rightQuotAnn_zero {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) : rightQuotAnn hAR 0 = ⊤ :=
  eq_top_iff.mpr fun a _ _ hP ↦ by
    rw [diffOpFiltration_zero_eq_range_lmul] at hP; exact R.mul_mem (hAR hP) (hAR ⟨a, rfl⟩)

/-- Commutator descent $\mathfrak{b}_1 \cdots \mathfrak{b}_i \subseteq \mathfrak{c}_i$. -/
theorem prod_leftQuotAnn_le_rightQuotAnn {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) :
    ∏ k ∈ Finset.Icc 1 i, leftQuotAnn hAR k ≤ rightQuotAnn hAR i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hins : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.prod_insert (by simp)]
    refine Submodule.mul_le.mpr fun u hu v hv P hP ↦ ?_
    have hcomm : P ∘ₗ Algebra.lmul K A (u * v) =
        Algebra.lmul K A u ∘ₗ (P ∘ₗ Algebra.lmul K A v) +
          TauCeti.smulCommutator K u P ∘ₗ Algebra.lmul K A v := by
      ext x; simp only [LinearMap.comp_apply, LinearMap.add_apply,
        TauCeti.smulCommutator_apply_apply, smul_eq_mul]
      change P ((u * v) * x) = u * P (v * x) + (P (u * (v * x)) - u * P (v * x))
      rw [mul_assoc]; abel
    rw [hcomm]
    exact R.add_mem (hu _ (DifferentialOperator.comp_lsmul_mem hP v))
      (ih hv _ (TauCeti.smulCommutator_mem_differentialOperators hP u))

/-- Symmetric commutator descent
$\mathfrak{c}_1 \cdots \mathfrak{c}_i \subseteq \mathfrak{b}_i$. -/
theorem prod_rightQuotAnn_le_leftQuotAnn {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) :
    ∏ k ∈ Finset.Icc 1 i, rightQuotAnn hAR k ≤ leftQuotAnn hAR i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hins : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.prod_insert (by simp)]
    refine Submodule.mul_le.mpr fun u hu v hv P hP ↦ ?_
    have hcomm : Algebra.lmul K A (u * v) ∘ₗ P =
        (Algebra.lmul K A v ∘ₗ P) ∘ₗ Algebra.lmul K A u -
          Algebra.lmul K A v ∘ₗ TauCeti.smulCommutator K u P := by
      ext x; simp only [LinearMap.comp_apply, LinearMap.sub_apply,
        TauCeti.smulCommutator_apply_apply, smul_eq_mul]
      change (u * v) * P x = v * P (u * x) - v * (P (u * x) - u * P x)
      rw [mul_sub, ← mul_assoc, mul_comm v u]; abel
    rw [hcomm]
    exact R.sub_mem (hu _ (TauCeti.smul_mem_differentialOperators v hP))
      (ih hv _ (TauCeti.smulCommutator_mem_differentialOperators hP u))

end GeneralBimodule

section EssFiniteTypeNoetherian

private lemma subalgebra_eq_top_of_essFiniteType {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] (T : Subalgebra K A)
    (hfin : (Algebra.EssFiniteType.finset K A : Set A) ⊆ T)
    (hinv : ∀ u : Aˣ, (u : A) ∈ T → (↑u⁻¹ : A) ∈ T) : T = ⊤ := by
  rw [eq_top_iff]; intro a _
  obtain ⟨t, ht, hu, hat⟩ := (Algebra.essFiniteType_cond_iff K A
    (Algebra.EssFiniteType.finset K A)).mp (Algebra.EssFiniteType.isLocalization K A) a
  have hadj := Algebra.adjoin_le hfin
  exact (show a * t * (↑hu.unit⁻¹ : A) = a by rw [mul_assoc, hu.mul_val_inv, mul_one]) ▸
    T.mul_mem (hadj hat) (hinv hu.unit (hadj ht))

private lemma smulCommutator_eq_zero_of_essFiniteType {K A N : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] [AddCommGroup N] [Module A N] [Module K N]
    [IsScalarTower K A N] (D : A →ₗ[K] N)
    (hfin : ∀ x ∈ Algebra.EssFiniteType.finset K A, TauCeti.smulCommutator K x D = 0) (a : A) :
    TauCeti.smulCommutator K a D = 0 := by
  let T : Subalgebra K A :=
    { carrier := {x : A | TauCeti.smulCommutator K x D = 0}
      mul_mem' := fun {x y} hx hy ↦ by
        change TauCeti.smulCommutator K (x * y) D = 0
        rw [TauCeti.smulCommutator_mul, hx, hy, smul_zero, smul_zero, map_zero, add_zero,
          add_zero]
      one_mem' := LinearMap.congr_fun TauCeti.smulCommutator_one D
      add_mem' := fun {x y} hx hy ↦ by
        change TauCeti.smulCommutator K (x + y) D = 0
        rw [TauCeti.smulCommutator_add, LinearMap.add_apply, hx, hy, add_zero]
      algebraMap_mem' := fun r ↦ LinearMap.congr_fun (TauCeti.smulCommutator_algebraMap r) D }
  have htop : T = ⊤ := subalgebra_eq_top_of_essFiniteType T (fun x hx ↦ hfin x hx) fun u hu ↦ by
    have h1 : TauCeti.smulCommutator K (1 : A) D = 0 :=
      LinearMap.congr_fun TauCeti.smulCommutator_one D
    rw [← Units.mul_inv u, TauCeti.smulCommutator_mul, show TauCeti.smulCommutator K u.1 D = 0
      from hu, smul_zero, map_zero, add_zero, add_zero] at h1
    change TauCeti.smulCommutator K (↑u⁻¹ : A) D = 0
    rw [← one_smul A (TauCeti.smulCommutator K (↑u⁻¹ : A) D), ← Units.inv_mul u, mul_smul, h1,
      smul_zero]
  exact show a ∈ T from htop ▸ Algebra.mem_top

/-- An algebra essentially of finite type over a Noetherian commutative ring is Noetherian. -/
theorem isNoetherianRing_of_essFiniteType (K A : Type*) [CommRing K] [IsNoetherianRing K]
    [CommRing A] [Algebra K A] [Algebra.EssFiniteType K A] : IsNoetherianRing A := by
  obtain ⟨A₀, S, _, _⟩ := (Algebra.essFiniteType_iff_exists_subalgebra K A).mp ‹_›
  have : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing K A₀
  exact IsLocalization.isNoetherianRing S A this

variable {K A : Type*} [CommRing K] [IsNoetherianRing K] [CommRing A] [Algebra K A]
  [Algebra.EssFiniteType K A]

/-- Each filtration piece $\mathcal{D}(A)_i$ is a Noetherian left $A$-module when $A$ is
essentially of finite type over a Noetherian commutative ring $K$. -/
theorem isNoetherian_diffOpFiltration (i : ℕ) : IsNoetherian A (diffOpFiltration K A i) := by
  have := isNoetherianRing_of_essFiniteType K A
  induction i with
  | zero =>
    exact isNoetherian_of_linearEquiv ((DifferentialOperator.zeroLinearEquiv K A A A).trans
      (LinearMap.ringLmapEquivSelf A A A)).symm
  | succ i ih =>
    have : Module.Finite A (diffOpFiltration K A i) := Module.IsNoetherian.finite A _
    let σ := Algebra.EssFiniteType.finset K A
    let Φ : diffOpFiltration K A (i + 1) →ₗ[A] A × (σ → diffOpFiltration K A i) :=
      { toFun := fun P ↦ (P.1 1, fun x ↦ ⟨TauCeti.smulCommutator K x.1 P.1,
          TauCeti.smulCommutator_mem_differentialOperators P.2 x.1⟩)
        map_add' := fun P Q ↦ Prod.ext rfl (funext fun x ↦ Subtype.ext (map_add _ P.1 Q.1))
        map_smul' := fun a P ↦ Prod.ext rfl (funext fun x ↦ Subtype.ext <|
          TauCeti.smulCommutator_apply_smul x.1 a P.1) }
    refine isNoetherian_of_ker_bot Φ (LinearMap.ker_eq_bot.mpr (injective_iff_map_eq_zero Φ |>.mpr
      fun P hP ↦ ?_))
    obtain ⟨h1, hcomm⟩ := Prod.mk.inj hP
    have h0 := TauCeti.mem_differentialOperators_zero_iff_smulCommutator.mpr <|
      smulCommutator_eq_zero_of_essFiniteType P.1
        (fun x hx ↦ congrArg Subtype.val (congrFun hcomm ⟨x, hx⟩))
    apply Subtype.ext; ext y
    rw [DifferentialOperator.apply_eq_smul_one_of_mem_zero h0 y, h1, smul_zero]; rfl

/-- Each filtration piece $\mathcal{D}(A)_i$ is a finitely generated left $A$-module. -/
theorem moduleFinite_diffOpFiltration (i : ℕ) : Module.Finite A (diffOpFiltration K A i) :=
  have := isNoetherian_diffOpFiltration (K := K) (A := A) i; Module.IsNoetherian.finite A _

/-- Each filtration piece $\mathcal{D}(A)_i$ is a finitely generated right $A$-module. -/
theorem moduleFinite_diffOpFiltrationRight (i : ℕ) :
    Module.Finite Aᵐᵒᵖ (diffOpFiltrationRight K A i) := by
  induction i with
  | zero =>
    let e0 : diffOpFiltrationRight K A 0 :=
      ⟨1, mem_diffOpFiltrationRight_iff.mpr (SetLike.one_mem_graded (diffOpFiltration K A))⟩
    refine ⟨⟨{e0}, eq_top_iff.mpr fun P _ ↦ ?_⟩⟩
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    refine ⟨MulOpposite.op ((P : diffOpSubalgebra K A).1 1), Subtype.ext <| Subtype.ext <| ?_⟩
    ext x; simpa [e0, smul_eq_mul, mul_comm] using
      (DifferentialOperator.apply_eq_smul_one_of_mem_zero P.2 x).symm
  | succ i ih =>
    classical
    obtain ⟨s, hs⟩ := (moduleFinite_diffOpFiltration (K := K) (A := A) (i + 1)).fg_top
    let lift (Q : diffOpFiltration K A (i + 1)) : diffOpFiltrationRight K A (i + 1) :=
      ⟨⟨Q.1, (mem_diffOpSubalgebra_iff K A).mpr ⟨i + 1, Q.2⟩⟩, Q.2⟩
    let inc : diffOpFiltrationRight K A i →ₗ[Aᵐᵒᵖ] diffOpFiltrationRight K A (i + 1) :=
      { toFun := fun Q ↦ ⟨Q.1, TauCeti.differentialOperators_mono (Nat.le_succ i) Q.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have htop : Submodule.span Aᵐᵒᵖ (s.image lift : Set _) ⊔ LinearMap.range inc = ⊤ := by
      refine eq_top_iff.mpr fun P _ ↦ ?_
      have hmem : (⟨(P : diffOpSubalgebra K A).1, P.2⟩ : diffOpFiltration K A (i + 1)) ∈
          Submodule.span A (s : Set _) := hs ▸ Submodule.mem_top
      suffices ∀ Q ∈ Submodule.span A (s : Set (diffOpFiltration K A (i + 1))),
          lift Q ∈ Submodule.span Aᵐᵒᵖ (s.image lift : Set _) ⊔ LinearMap.range inc from
        this ⟨P.1.1, P.2⟩ hmem
      intro Q hQ
      refine Submodule.span_induction (fun g hg ↦ Submodule.mem_sup_left <| Submodule.subset_span
        <| Finset.mem_image_of_mem _ hg) (zero_mem _) (fun _ _ _ _ hx hy ↦ add_mem hx hy)
        (fun a g _ hg ↦ ?_) hQ
      rcases Submodule.mem_sup.mp hg with ⟨u, hu, _, ⟨v, rfl⟩, huv⟩
      have hcomm : a • u.1.1 = u.1.1 ∘ₗ Algebra.lmul K A a -
          TauCeti.smulCommutator K a u.1.1 := by
        ext x; simp [TauCeti.smulCommutator_apply_apply, smul_eq_mul]
      let w : diffOpFiltrationRight K A i :=
        ⟨⟨a • v.1.1 - TauCeti.smulCommutator K a u.1.1, (mem_diffOpSubalgebra_iff K A).mpr ⟨i,
          sub_mem (TauCeti.smul_mem_differentialOperators a v.2)
            (TauCeti.smulCommutator_mem_differentialOperators u.2 a)⟩⟩,
          sub_mem (TauCeti.smul_mem_differentialOperators a v.2)
            (TauCeti.smulCommutator_mem_differentialOperators u.2 a)⟩
      have hsplit : lift (a • g) = MulOpposite.op a • u + inc w := by
        apply Subtype.ext; apply Subtype.ext
        have hg_eq : g.1 = u.1.1 + v.1.1 := congrArg (fun z ↦ z.1.1) huv.symm
        change a • g.1 =
          u.1.1 ∘ₗ Algebra.lmul K A a + (a • v.1.1 - TauCeti.smulCommutator K a u.1.1)
        rw [hg_eq, smul_add, hcomm]; abel
      exact hsplit ▸ Submodule.add_mem_sup (Submodule.smul_mem _ _ hu) ⟨w, rfl⟩
    exact ⟨htop ▸
      Submodule.FG.sup ⟨s.image lift, rfl⟩ (Submodule.map_top inc ▸ ih.fg_top.map inc)⟩

/-- Each filtration piece $\mathcal{D}(A)_i$ is a Noetherian right $A$-module. -/
theorem isNoetherian_diffOpFiltrationRight (i : ℕ) :
    IsNoetherian Aᵐᵒᵖ (diffOpFiltrationRight K A i) := by
  have : IsNoetherianRing A := isNoetherianRing_of_essFiniteType K A
  have : IsNoetherianRing Aᵐᵒᵖ := isNoetherianRing_of_ringEquiv A
    { MulOpposite.opEquiv with
      map_mul' := fun x y ↦ by rw [mul_comm]; rfl, map_add' := fun _ _ ↦ rfl }
  have := moduleFinite_diffOpFiltrationRight (K := K) (A := A) i
  exact isNoetherian_of_isNoetherianRing_of_finite Aᵐᵒᵖ (diffOpFiltrationRight K A i)

/-- For any subalgebra $A \subseteq R$, $R_i = R \cap \mathcal{D}(A)_i$ is a Noetherian left
$A$-module. -/
theorem isNoetherian_subalgFiltrationLeft {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) :
    IsNoetherian A (subalgFiltrationLeft hAR i) :=
  have := isNoetherian_diffOpFiltration (K := K) (A := A) i
  isNoetherian_submodule' (subalgFiltrationLeft hAR i)

/-- For any subalgebra $A \subseteq R$, $R_i = R \cap \mathcal{D}(A)_i$ is a finitely generated
left $A$-module. -/
theorem moduleFinite_subalgFiltrationLeft {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) :
    Module.Finite A (subalgFiltrationLeft hAR i) :=
  have := isNoetherian_subalgFiltrationLeft hAR i; Module.IsNoetherian.finite A _

/-- For any subalgebra $A \subseteq R$, $R_i = R \cap \mathcal{D}(A)_i$ is a Noetherian right
$A$-module. -/
theorem isNoetherian_subalgFiltrationRight {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) :
    IsNoetherian Aᵐᵒᵖ (subalgFiltrationRight hAR i) :=
  have := isNoetherian_diffOpFiltrationRight (K := K) (A := A) i
  isNoetherian_submodule' (subalgFiltrationRight hAR i)

/-- For any subalgebra $A \subseteq R$, $R_i = R \cap \mathcal{D}(A)_i$ is a finitely generated
right $A$-module. -/
theorem moduleFinite_subalgFiltrationRight {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) :
    Module.Finite Aᵐᵒᵖ (subalgFiltrationRight hAR i) :=
  have := isNoetherian_subalgFiltrationRight hAR i; Module.IsNoetherian.finite Aᵐᵒᵖ _

end EssFiniteTypeNoetherian

section EssentialAnnihilator

private lemma annihilator_quotient_ne_bot_of_isEssential {B M : Type*} [CommRing B] [IsDomain B]
    [AddCommGroup M] [Module B M] [Module.Finite B M] {N : Submodule B M}
    (hN : TauCeti.IsEssential N) : Module.annihilator B (M ⧸ N) ≠ ⊥ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := M)
  have hex : ∀ x : s, ∃ b : B, b ≠ 0 ∧ b • x.1 ∈ N := fun x ↦ by
    by_cases hxN : x.1 ∈ N
    · exact ⟨1, one_ne_zero, by simpa using hxN⟩
    · obtain ⟨b, hbN, hbx0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hN x.1
        (fun h0 ↦ hxN (h0 ▸ N.zero_mem))
      exact ⟨b, fun hb0 ↦ hbx0 (hb0 ▸ zero_smul B x.1), hbN⟩
  choose b hb0 hbN using hex
  have hc0 : (∏ x : s, b x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hb0 x
  have hmem : (∏ x : s, b x) ∈ Module.annihilator B (M ⧸ N) := by
    rw [Module.mem_annihilator]; intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine Submodule.span_induction (p := fun z _ ↦ (∏ x : s, b x) • z ∈ N)
      (fun x hx ↦ ?_) (by simp) (fun _ _ _ _ hx hy ↦ by rw [smul_add]; exact N.add_mem hx hy)
      (fun r x _ hx ↦ by rw [smul_comm]; exact N.smul_mem r hx) (hs ▸ Submodule.mem_top)
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ (⟨x, hx⟩ : s))
    rw [hd, mul_comm (b ⟨x, hx⟩) d, mul_smul]; exact N.smul_mem d (hbN ⟨x, hx⟩)
  exact fun hbot ↦ hc0 ((Submodule.mem_bot B).mp (hbot ▸ hmem))

private lemma ideal_prod_ne_bot {B ι : Type*} [CommRing B] [IsDomain B] (s : Finset ι)
    (I : ι → Ideal B) (hI : ∀ k ∈ s, I k ≠ ⊥) : ∏ k ∈ s, I k ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk]
    exact mul_ne_zero (hI k (Finset.mem_insert_self k s))
      (ih fun m hm ↦ hI m (Finset.mem_insert_of_mem hm))

private lemma adLeft_lmul_pow_eq_innerDer_pow {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (a : A) (k : ℕ) (P : Module.End K A) :
    (adLeft (Algebra.lmul K A a) ^ k) P = (innerDer (K := K) (Algebra.lmul K A a) ^ k) P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' (adLeft _), mul_apply_eq_comp, adLeft_apply, ih,
      pow_succ' (innerDer _), mul_apply_eq_comp]
    rfl

/-- Left multiplication by a nonzero element $a \in A$ of a domain $A$ is injective on
$\mathrm{End}_K(A)$. -/
theorem lmul_mul_eq_zero_iff {K A : Type*} [CommRing K] [CommRing A] [IsDomain A] [Algebra K A]
    {a : A} (ha : a ≠ 0) {P : Module.End K A} :
    Algebra.lmul K A a * P = 0 ↔ P = 0 :=
  ⟨fun h ↦ LinearMap.ext fun x ↦
    (mul_eq_zero.mp (show a * P x = 0 from LinearMap.congr_fun h x)).resolve_left ha,
   fun h ↦ by rw [h, mul_zero]⟩

/-- Right composition with $l_a$ ($a \ne 0$ in a domain $A$) is injective on $\mathcal{D}(A)_i$ in
arbitrary characteristic. -/
theorem mul_lmul_eq_zero_iff_of_mem_diffOpFiltration {K A : Type*} [CommRing K] [CommRing A]
    [IsDomain A] [Algebra K A] {a : A} (ha : a ≠ 0) {i : ℕ} {P : Module.End K A}
    (hP : P ∈ diffOpFiltration K A i) :
    P * Algebra.lmul K A a = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_mul]⟩
  have had := pow_mul_eq_adLeft_pow_of_mul_eq_zero h (i + 1)
  rw [adLeft_lmul_pow_eq_innerDer_pow, innerDer_lmul_pow_eq_zero_of_lt a hP (Nat.lt_succ_self i),
    ← map_pow] at had
  exact (lmul_mul_eq_zero_iff (pow_ne_zero (i + 1) ha)).mp had

variable {K A : Type*} [CommRing K] [IsNoetherianRing K] [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.EssFiniteType K A]

/-- Essentiality of $R_i$ as a left $A$-submodule of $\mathcal{D}(A)_i$ forces both quotient
annihilators $\mathfrak{b}_i$ and $\mathfrak{c}_i$ to be nonzero. -/
theorem leftQuotAnn_and_rightQuotAnn_ne_bot_of_isEssential {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) {i : ℕ}
    (hEss : TauCeti.IsEssential (subalgFiltrationLeft hAR i)) :
    leftQuotAnn hAR i ≠ ⊥ ∧ rightQuotAnn hAR i ≠ ⊥ := by
  have hle : ∀ k ≤ i, leftQuotAnn hAR k ≠ ⊥ := fun k hki ↦ by
    let inc : diffOpFiltration K A k →ₗ[A] diffOpFiltration K A i :=
      { toFun := fun P ↦ ⟨P.1, TauCeti.differentialOperators_mono hki P.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have := moduleFinite_diffOpFiltration (K := K) (A := A) k
    rw [leftQuotAnn_eq_annihilator]
    exact annihilator_quotient_ne_bot_of_isEssential (hEss.comap inc)
  refine ⟨hle i le_rfl, fun hbot ↦ ideal_prod_ne_bot (Finset.Icc 1 i) (leftQuotAnn hAR)
    (fun k hk ↦ hle k (Finset.mem_Icc.mp hk).2)
    (le_bot_iff.mp ((prod_leftQuotAnn_le_rightQuotAnn hAR i).trans (le_of_eq hbot)))⟩

/-- Essentiality of $R$ as a left $A$-submodule of $\mathcal{D}(A)$ implies essentiality of $R_i$
in $\mathcal{D}(A)_i$ and $\mathfrak{b}_i \ne 0$, $\mathfrak{c}_i \ne 0$ for every $i \ge 0$. -/
theorem leftQuotAnn_and_rightQuotAnn_ne_bot_of_isEssential_subalg
    {R : Subalgebra K (Module.End K A)} (hAR : (Algebra.lmul K A).range ≤ R)
    (hRD : R ≤ diffOpSubalgebra K A) (hEss : TauCeti.IsEssential (subalgLeftSubmodule hAR hRD))
    (i : ℕ) :
    TauCeti.IsEssential (subalgFiltrationLeft hAR i) ∧
      leftQuotAnn hAR i ≠ ⊥ ∧ rightQuotAnn hAR i ≠ ⊥ := by
  let inc : diffOpFiltration K A i →ₗ[A] diffOpSubalgebra K A :=
    { toFun := fun P ↦ ⟨P.1, (mem_diffOpSubalgebra_iff K A).mpr ⟨i, P.2⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hi : TauCeti.IsEssential (subalgFiltrationLeft hAR i) := by
    have heq : (subalgLeftSubmodule hAR hRD).comap inc = subalgFiltrationLeft hAR i :=
      Submodule.ext fun P ↦ by
        simp only [Submodule.mem_comap, mem_subalgLeftSubmodule_iff, mem_subalgFiltrationLeft_iff]
        rfl
    exact heq ▸ hEss.comap inc
  exact ⟨hi, leftQuotAnn_and_rightQuotAnn_ne_bot_of_isEssential hAR hi⟩

/-- Left and right essentiality of $R_i$ in $\mathcal{D}(A)_i$ are equivalent over an essentially
finite-type domain over a Noetherian base ring. -/
theorem isEssential_subalgFiltrationLeft_iff_right {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (i : ℕ) :
    TauCeti.IsEssential (subalgFiltrationLeft hAR i) ↔
      TauCeti.IsEssential (subalgFiltrationRight hAR i) := by
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · obtain ⟨c, hc_mem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (leftQuotAnn_and_rightQuotAnn_ne_bot_of_isEssential hAR hL).2
    refine TauCeti.isEssential_iff_forall_exists_smul.mpr fun P hP0 ↦
      ⟨MulOpposite.op c, hc_mem P.1.1 P.2, fun h0 ↦ hP0 ?_⟩
    exact Subtype.ext <| Subtype.ext <|
      (mul_lmul_eq_zero_iff_of_mem_diffOpFiltration hc0 P.2).mp (congrArg (fun z ↦ z.1.1) h0)
  · have hle : ∀ k ≤ i, rightQuotAnn hAR k ≠ ⊥ := fun k hki ↦ by
      let inc : diffOpFiltrationRight K A k →ₗ[Aᵐᵒᵖ] diffOpFiltrationRight K A i :=
        { toFun := fun P ↦ ⟨P.1, TauCeti.differentialOperators_mono hki P.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have := moduleFinite_diffOpFiltrationRight (K := K) (A := A) k
      have : IsDomain Aᵐᵒᵖ := IsDomain.mk
      obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (annihilator_quotient_ne_bot_of_isEssential (hR.comap inc))
      obtain ⟨a, rfl⟩ := MulOpposite.op_surjective u
      intro hbot
      have ha0 := (Submodule.mem_bot A).mp
        (hbot ▸ (mem_annihilator_subalgFiltrationRight_iff hAR k a).mp hu_mem)
      exact hu0 (ha0 ▸ MulOpposite.op_zero)
    have hb_ne : leftQuotAnn hAR i ≠ ⊥ := fun hbot ↦
      ideal_prod_ne_bot (Finset.Icc 1 i) (rightQuotAnn hAR)
        (fun k hk ↦ hle k (Finset.mem_Icc.mp hk).2)
        (le_bot_iff.mp ((prod_rightQuotAnn_le_leftQuotAnn hAR i).trans (le_of_eq hbot)))
    obtain ⟨b, hb_mem, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb_ne
    refine TauCeti.isEssential_iff_forall_exists_smul.mpr fun P hP0 ↦
      ⟨b, hb_mem P.1 P.2, fun h0 ↦ hP0 ?_⟩
    exact Subtype.ext ((lmul_mul_eq_zero_iff hb0).mp (congrArg Subtype.val h0))

end EssentialAnnihilator

end BimoduleFiltrationAndNoetherian

/-! ### 2. Ore localization of subalgebras and essentiality (`\label{a28Dec19}`) -/

section SubalgebraOreLocalization

section SubmonoidsAndDenominatorSet

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Embedded multiplicative submonoid $S_R = \{l_s \mid s \in S\} \subseteq R$. -/
def subalgSubmonoid {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (S : Submonoid A) : Submonoid R :=
  S.map (diffOpSubalgebraMap hAR).toMonoidHom

@[simp, grind =]
theorem mem_subalgSubmonoid_iff {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) {S : Submonoid A} {r : R} :
    r ∈ subalgSubmonoid hAR S ↔ ∃ s ∈ S, diffOpSubalgebraMap hAR s = r :=
  Iff.rfl

variable (K A) in
/-- Embedded multiplicative submonoid $S_{\mathcal{D}(A)} \subseteq \mathcal{D}(A)$. -/
abbrev diffOpSubmonoid (S : Submonoid A) : Submonoid (diffOpSubalgebra K A) :=
  subalgSubmonoid range_lmul_le_diffOpSubalgebra S

private def toSubalgSubmonoid {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) {S : Submonoid A} (s : S) : subalgSubmonoid hAR S :=
  ⟨diffOpSubalgebraMap hAR s.1, s.1, s.2, rfl⟩

private lemma val_one_mem_subalgSubmonoid {R : Subalgebra K (Module.End K A)}
    {hAR : (Algebra.lmul K A).range ≤ R} {S : Submonoid A} {t : R}
    (ht : t ∈ subalgSubmonoid hAR S) : (t : Module.End K A) 1 ∈ S := by
  obtain ⟨s, hs, rfl⟩ := ht; simpa using hs

private lemma diffOpSubalgebraMap_val_one {R : Subalgebra K (Module.End K A)}
    {hAR : (Algebra.lmul K A).range ≤ R} {S : Submonoid A} {t : R}
    (ht : t ∈ subalgSubmonoid hAR S) :
    diffOpSubalgebraMap hAR ((t : Module.End K A) 1) = t := by
  obtain ⟨s, _, rfl⟩ := ht; simp

private lemma coe_adLeft_pow_subalgebra {R : Subalgebra K (Module.End K A)} (x P : R) (n : ℕ) :
    ((adLeft x ^ n) P : Module.End K A) = (adLeft (x : Module.End K A) ^ n) P.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (adLeft x), mul_apply_eq_comp, adLeft_apply, Subalgebra.coe_sub,
      Subalgebra.coe_mul, Subalgebra.coe_mul, ih, pow_succ' (adLeft (x : Module.End K A)),
      mul_apply_eq_comp, adLeft_apply]

variable [IsDomain A]

/-- For any multiplicative subset $S \subseteq A^0$ and subalgebra
$A \subseteq R \subseteq \mathcal{D}(A)$, $S_R$ is a two-sided denominator set in $R$. -/
theorem isDenominatorSet_subalgSubmonoid {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    {S : Submonoid A} (hS : S ≤ A⁰) :
    OreLocalization.IsDenominatorSet (subalgSubmonoid hAR S) := by
  have hS0 : OreLocalization.IsMultiplicativeSet (subalgSubmonoid hAR S) :=
    OreLocalization.isMultiplicativeSet_iff.mpr fun ⟨s, hs, h0⟩ ↦
      mem_nonZeroDivisors_iff_ne_zero.mp (hS hs)
        (diffOpSubalgebraMap_injective hAR (h0.trans (map_zero _).symm))
  refine isDenominatorSet_of_closure_adLeft_nilpotent hS0
    (Submonoid.closure_eq (subalgSubmonoid hAR S)).symm ?_
  rintro g ⟨s, _, rfl⟩ P
  obtain ⟨i, hi⟩ := (mem_diffOpSubalgebra_iff K A).mp (hRD P.2)
  refine ⟨i + 1, Subtype.ext ?_⟩
  rw [coe_adLeft_pow_subalgebra]
  change (adLeft (diffOpSubalgebraMap hAR s : Module.End K A) ^ (i + 1)) P.1 = 0
  rw [coe_diffOpSubalgebraMap_apply, adLeft_lmul_pow_eq_innerDer_pow,
    innerDer_lmul_pow_eq_zero_of_lt s hi (Nat.lt_succ_self i)]

/-- Left $S_R$-torsion of $R$ is trivial for $S \subseteq A^0$. -/
theorem leftTorsionSet_subalgSubmonoid {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) {S : Submonoid A} (hS : S ≤ A⁰) :
    OreLocalization.leftTorsionSet (subalgSubmonoid hAR S) = {0} := by
  ext P
  rw [OreLocalization.mem_leftTorsionSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h0 ↦ ⟨1, by simp [h0]⟩⟩
  have hs0 : (t.1 : Module.End K A) 1 ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp (hS (val_one_mem_subalgSubmonoid t.2))
  have hcoe := congrArg Subtype.val ht
  rw [Subalgebra.coe_mul, ZeroMemClass.coe_zero, ← diffOpSubalgebraMap_val_one t.2,
    coe_diffOpSubalgebraMap_apply] at hcoe
  exact Subtype.ext ((lmul_mul_eq_zero_iff hs0).mp hcoe)

/-- Right $S_R$-torsion of $R$ is trivial for $S \subseteq A^0$. -/
theorem rightTorsionSet_subalgSubmonoid {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    {S : Submonoid A} (hS : S ≤ A⁰) :
    OreLocalization.rightTorsionSet (subalgSubmonoid hAR S) = {0} := by
  rw [← (isDenominatorSet_subalgSubmonoid hAR hRD hS).leftTorsionSet_eq_rightTorsionSet]
  exact leftTorsionSet_subalgSubmonoid hAR hS

/-- $S_R \in \mathrm{Den}_l(R, 0)$ for $S \subseteq A^0$. -/
theorem isLeftDenominatorSetWith_bot_subalgSubmonoid {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    {S : Submonoid A} (hS : S ≤ A⁰) :
    OreLocalization.IsLeftDenominatorSetWith (subalgSubmonoid hAR S) ⊥ :=
  ⟨(isDenominatorSet_subalgSubmonoid hAR hRD hS).isLeftDenominatorSet, fun r ↦ by
    rw [TwoSidedIdeal.mem_bot, leftTorsionSet_subalgSubmonoid hAR hS, Set.mem_singleton_iff]⟩

/-- Canonical `OreLocalization.OreSet` structure on `subalgSubmonoid hAR S`. -/
@[instance_reducible]
noncomputable def oreSetSubalgSubmonoid {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    {S : Submonoid A} (hS : S ≤ A⁰) : OreLocalization.OreSet (subalgSubmonoid hAR S) :=
  (isDenominatorSet_subalgSubmonoid hAR hRD hS).isLeftDenominatorSet.oreSet

end SubmonoidsAndDenominatorSet

section LocalizationHomomorphisms

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

private noncomputable def algHomOfOreUniversal {R T : Type*} [Ring R] [Algebra K R] [Ring T]
    [Algebra K T] {S : Submonoid R} [OreLocalization.OreSet S]
    (f : R →ₐ[K] T) (fS : S →* Tˣ) (hf : ∀ s : S, f s.1 = fS s) : R[S⁻¹] →ₐ[K] T :=
  { OreLocalization.universalHom f.toRingHom fS hf with
    commutes' := fun k ↦
      (OreLocalization.universalHom_commutes f.toRingHom fS hf (r := algebraMap K R k)).trans
        (f.commutes k) }

private lemma algHomOfOreUniversal_oreDiv {R T : Type*} [Ring R] [Algebra K R]
    [Ring T] [Algebra K T] {S : Submonoid R} [OreLocalization.OreSet S]
    (f : R →ₐ[K] T) (fS : S →* Tˣ) (hf : ∀ s : S, f s.1 = fS s) (r : R) (s : S) :
    algHomOfOreUniversal f fS hf (r /ₒ s) = ((fS s)⁻¹ : Tˣ).1 * f r := by
  change OreLocalization.universalHom f.toRingHom fS hf (r /ₒ s) = _
  rw [OreLocalization.universalHom_apply]; rfl

private noncomputable def oreNumeratorAlgHom (R : Type*) [Ring R] [Algebra K R]
    (S : Submonoid R) [OreLocalization.OreSet S] : R →ₐ[K] R[S⁻¹] :=
  { OreLocalization.numeratorRingHom (S := S) with commutes' := fun _ ↦ rfl }

private noncomputable def localizationToSubalgUnitsHom {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (S : Submonoid A)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)] :
    S →* (R[(subalgSubmonoid hAR S)⁻¹])ˣ where
  toFun s := OreLocalization.numeratorUnit (toSubalgSubmonoid hAR s)
  map_one' := Units.ext <| by
    change (diffOpSubalgebraMap hAR 1 : R) /ₒ (1 : subalgSubmonoid hAR S) = 1
    rw [map_one, OreLocalization.one_def]
  map_mul' s₁ s₂ := Units.ext <| by
    change (diffOpSubalgebraMap hAR (s₁.1 * s₂.1) : R) /ₒ (1 : subalgSubmonoid hAR S) =
      ((diffOpSubalgebraMap hAR s₁.1 : R) /ₒ 1) * ((diffOpSubalgebraMap hAR s₂.1 : R) /ₒ 1)
    rw [map_mul, OreLocalization.mul_div_one]

private lemma localizationToSubalgUnitsHom_eq {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (S : Submonoid A)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)] (s : S) :
    ((oreNumeratorAlgHom R (subalgSubmonoid hAR S)).comp (diffOpSubalgebraMap hAR)) s.1 =
      (localizationToSubalgUnitsHom hAR S s : R[(subalgSubmonoid hAR S)⁻¹]) :=
  rfl

/-- Canonical $K$-algebra homomorphism $S^{-1} A \toₐ[K] R[S_R^{-1}]$. -/
noncomputable def localizationToSubalgOreAlgHom {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (S : Submonoid A)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)] :
    Localization S →ₐ[K] R[(subalgSubmonoid hAR S)⁻¹] :=
  (algHomOfOreUniversal
    ((oreNumeratorAlgHom R (subalgSubmonoid hAR S)).comp (diffOpSubalgebraMap hAR))
    (localizationToSubalgUnitsHom hAR S) (localizationToSubalgUnitsHom_eq hAR S)).comp
    ((Localization.algEquiv S (OreLocalization S A)).toAlgHom.restrictScalars K)

@[simp]
theorem localizationToSubalgOreAlgHom_mk {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (S : Submonoid A)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)] (a : A) (s : S) :
    localizationToSubalgOreAlgHom hAR S (Localization.mk a s) =
      (diffOpSubalgebraMap hAR a : R) /ₒ
        (⟨diffOpSubalgebraMap hAR s.1,
          (mem_subalgSubmonoid_iff hAR).mpr ⟨s.1, s.2, rfl⟩⟩ : subalgSubmonoid hAR S) := by
  have hmk : Localization.algEquiv S (OreLocalization S A) (Localization.mk a s) = a /ₒ s := by
    rw [Localization.algEquiv_mk]
    apply ((OreLocalization.numeratorUnit (S := S) s).isUnit).mul_right_cancel
    change IsLocalization.mk' (OreLocalization S A) a s * algebraMap A (OreLocalization S A) s.1 =
      (a /ₒ s : OreLocalization S A) * ((s.1 /ₒ (1 : S)) : OreLocalization S A)
    rw [IsLocalization.mk'_spec, mul_comm (a /ₒ s), OreLocalization.mul_cancel]; rfl
  change algHomOfOreUniversal
      ((oreNumeratorAlgHom R (subalgSubmonoid hAR S)).comp (diffOpSubalgebraMap hAR))
      (localizationToSubalgUnitsHom hAR S) (localizationToSubalgUnitsHom_eq hAR S)
      (Localization.algEquiv S (OreLocalization S A) (Localization.mk a s)) = _
  rw [hmk]
  refine (algHomOfOreUniversal_oreDiv _ _ _ a s).trans ?_
  change ((1 : R) /ₒ toSubalgSubmonoid hAR s : R[(subalgSubmonoid hAR S)⁻¹]) *
      ((diffOpSubalgebraMap hAR a : R) /ₒ (1 : subalgSubmonoid hAR S)) = _
  rw [OreLocalization.mul_div_one, one_mul]; rfl

/-- Injectivity of `localizationToSubalgOreAlgHom` when $S \subseteq A^0$. -/
theorem localizationToSubalgOreAlgHom_injective [IsDomain A]
    {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) {S : Submonoid A} (hS : S ≤ A⁰)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)] :
    Function.Injective (localizationToSubalgOreAlgHom hAR S) := by
  rw [injective_iff_map_eq_zero]
  intro x; induction x using Localization.induction_on with | H as =>
  rcases as with ⟨a, s⟩; intro hx
  rw [localizationToSubalgOreAlgHom_mk, OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet,
    leftTorsionSet_subalgSubmonoid hAR hS, Set.mem_singleton_iff] at hx
  rw [diffOpSubalgebraMap_injective hAR (hx.trans (map_zero _).symm), Localization.mk_zero]

private def mapSubalgSubmonoid {R : Subalgebra K (Module.End K A)}
    {hAR : (Algebra.lmul K A).range ≤ R} (hRD : R ≤ diffOpSubalgebra K A) (S : Submonoid A) :
    subalgSubmonoid hAR S →* diffOpSubmonoid K A S where
  toFun s := ⟨Subalgebra.inclusion hRD s.1, by
    rcases s.2 with ⟨a, ha, hs⟩
    exact ⟨a, ha, Subtype.ext (by simpa using congrArg Subtype.val hs)⟩⟩
  map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Canonical $K$-algebra homomorphism
$R[S_R^{-1}] \toₐ[K] \mathcal{D}(A)[S_{\mathcal{D}}^{-1}]$. -/
noncomputable def subalgOreToDiffOpOreAlgHom {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A) (S : Submonoid A)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)]
    [OreLocalization.OreSet (diffOpSubmonoid K A S)] :
    R[(subalgSubmonoid hAR S)⁻¹] →ₐ[K] (diffOpSubalgebra K A)[(diffOpSubmonoid K A S)⁻¹] :=
  let f : R →ₐ[K] (diffOpSubalgebra K A)[(diffOpSubmonoid K A S)⁻¹] :=
    (oreNumeratorAlgHom (diffOpSubalgebra K A) (diffOpSubmonoid K A S)).comp
      (Subalgebra.inclusion hRD)
  let fS : subalgSubmonoid hAR S →* ((diffOpSubalgebra K A)[(diffOpSubmonoid K A S)⁻¹])ˣ :=
    { toFun := fun s ↦ OreLocalization.numeratorUnit (mapSubalgSubmonoid hRD S s)
      map_one' := Units.ext <| by
        change (1 : diffOpSubalgebra K A) /ₒ (1 : diffOpSubmonoid K A S) = 1
        exact OreLocalization.one_def.symm
      map_mul' := fun s₁ s₂ ↦ Units.ext <| by
        change (Subalgebra.inclusion hRD s₁.1 * Subalgebra.inclusion hRD s₂.1) /ₒ _ =
          (Subalgebra.inclusion hRD s₁.1 /ₒ _) * (Subalgebra.inclusion hRD s₂.1 /ₒ _)
        rw [OreLocalization.mul_div_one] }
  algHomOfOreUniversal f fS (fun _ ↦ rfl)

@[simp]
theorem subalgOreToDiffOpOreAlgHom_oreDiv {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A) (S : Submonoid A)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)]
    [OreLocalization.OreSet (diffOpSubmonoid K A S)]
    (P : R) (s : subalgSubmonoid hAR S) :
    subalgOreToDiffOpOreAlgHom hAR hRD S (P /ₒ s) =
      Subalgebra.inclusion hRD P /ₒ
        ⟨Subalgebra.inclusion hRD s.1, by
          rcases s.2 with ⟨a, ha, hs⟩
          exact ⟨a, ha, Subtype.ext (by simpa using congrArg Subtype.val hs)⟩⟩ := by
  change (1 /ₒ mapSubalgSubmonoid hRD S s) * (Subalgebra.inclusion hRD P /ₒ 1) = _
  rw [OreLocalization.mul_div_one, one_mul]; rfl

/-- Injectivity of `subalgOreToDiffOpOreAlgHom` when $S \subseteq A^0$. -/
theorem subalgOreToDiffOpOreAlgHom_injective [IsDomain A]
    {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    {S : Submonoid A} (hS : S ≤ A⁰)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)]
    [OreLocalization.OreSet (diffOpSubmonoid K A S)] :
    Function.Injective (subalgOreToDiffOpOreAlgHom hAR hRD S) := by
  rw [injective_iff_map_eq_zero]
  refine OreLocalization.ind fun P s h0 ↦ ?_
  rw [subalgOreToDiffOpOreAlgHom_oreDiv, OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet,
    leftTorsionSet_subalgSubmonoid range_lmul_le_diffOpSubalgebra hS, Set.mem_singleton_iff] at h0
  rw [Subalgebra.inclusion_injective hRD (h0.trans (map_zero _).symm),
    OreLocalization.zero_oreDiv']

end LocalizationHomomorphisms

section DiffOpLocalizationIso

private noncomputable def liftDiffOp {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (B : Type*) [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallyEtale A B] (P : diffOpSubalgebra K A) : diffOpSubalgebra K B :=
  let h := (mem_diffOpSubalgebra_iff K A).mp P.2
  ⟨(DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, h.choose_spec⟩ : Module.End K B),
    (mem_diffOpSubalgebra_iff K B).mpr
      ⟨h.choose, (DifferentialOperator.liftEndOfFormallyEtale B _).2⟩⟩

private lemma liftDiffOp_eq_of_mem {K A B : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Algebra.FormallyEtale A B]
    {m : ℕ} {P : diffOpSubalgebra K A} (hm : (P : Module.End K A) ∈ diffOpFiltration K A m) :
    (liftDiffOp B P : Module.End K B) =
      DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, hm⟩ := by
  let h := (mem_diffOpSubalgebra_iff K A).mp P.2
  refine DifferentialOperator.ext_of_formallyUnramified (A := A) (m := max h.choose m)
    (TauCeti.differentialOperators_mono (le_max_left _ _)
      (DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, h.choose_spec⟩).2)
    (TauCeti.differentialOperators_mono (le_max_right _ _)
      (DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, hm⟩).2) fun a ↦ ?_
  change (DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, h.choose_spec⟩ : Module.End K B)
      (algebraMap A B a) =
    (DifferentialOperator.liftEndOfFormallyEtale B ⟨P.1, hm⟩ : Module.End K B) (algebraMap A B a)
  rw [DifferentialOperator.liftEndOfFormallyEtale_algebraMap,
    DifferentialOperator.liftEndOfFormallyEtale_algebraMap]

private lemma eq_liftDiffOp_of_mem {K A B : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Algebra.FormallyEtale A B]
    {m : ℕ} {P : diffOpSubalgebra K A} (hm : (P : Module.End K A) ∈ diffOpFiltration K A m)
    {D : diffOpSubalgebra K B} (hDm : (D : Module.End K B) ∈ diffOpFiltration K B m)
    (h : ∀ a : A, (D : Module.End K B) (algebraMap A B a) =
      algebraMap A B ((P : Module.End K A) a)) : D = liftDiffOp B P := by
  apply Subtype.ext; rw [liftDiffOp_eq_of_mem hm]
  exact congrArg Subtype.val
    (DifferentialOperator.eq_liftEndOfFormallyEtale (B := B) ⟨P.1, hm⟩ (D := ⟨D.1, hDm⟩) h)

private noncomputable def liftDiffOpAlgHom {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (B : Type*) [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallyEtale A B] : diffOpSubalgebra K A →ₐ[K] diffOpSubalgebra K B where
  toFun := liftDiffOp B
  map_one' := (eq_liftDiffOp_of_mem (P := (1 : diffOpSubalgebra K A)) (SetLike.one_mem_graded _)
    (D := (1 : diffOpSubalgebra K B)) (SetLike.one_mem_graded _) fun _ ↦ rfl).symm
  map_mul' P Q := by
    obtain ⟨m₁, hm₁⟩ := (mem_diffOpSubalgebra_iff K A).mp P.2
    obtain ⟨m₂, hm₂⟩ := (mem_diffOpSubalgebra_iff K A).mp Q.2
    have hLP : (liftDiffOp B P : Module.End K B) ∈ diffOpFiltration K B m₁ := by
      rw [liftDiffOp_eq_of_mem hm₁]; exact (DifferentialOperator.liftEndOfFormallyEtale B _).2
    have hLQ : (liftDiffOp B Q : Module.End K B) ∈ diffOpFiltration K B m₂ := by
      rw [liftDiffOp_eq_of_mem hm₂]; exact (DifferentialOperator.liftEndOfFormallyEtale B _).2
    refine (eq_liftDiffOp_of_mem (P := P * Q) (SetLike.mul_mem_graded hm₁ hm₂)
      (D := liftDiffOp B P * liftDiffOp B Q) (SetLike.mul_mem_graded hLP hLQ) fun a ↦ ?_).symm
    change (liftDiffOp B P : Module.End K B)
      ((liftDiffOp B Q : Module.End K B) (algebraMap A B a)) = algebraMap A B (P.1 (Q.1 a))
    rw [liftDiffOp_eq_of_mem hm₁, liftDiffOp_eq_of_mem hm₂,
      DifferentialOperator.liftEndOfFormallyEtale_algebraMap,
      DifferentialOperator.liftEndOfFormallyEtale_algebraMap]
  map_zero' := (eq_liftDiffOp_of_mem (m := 0) (P := (0 : diffOpSubalgebra K A)) (zero_mem _)
    (D := (0 : diffOpSubalgebra K B)) (zero_mem _) fun _ ↦ by simp).symm
  map_add' P Q := by
    obtain ⟨m₁, hm₁⟩ := (mem_diffOpSubalgebra_iff K A).mp P.2
    obtain ⟨m₂, hm₂⟩ := (mem_diffOpSubalgebra_iff K A).mp Q.2
    have hm₁' := TauCeti.differentialOperators_mono (le_max_left m₁ m₂) hm₁
    have hm₂' := TauCeti.differentialOperators_mono (le_max_right m₁ m₂) hm₂
    have hLP : (liftDiffOp B P : Module.End K B) ∈ diffOpFiltration K B (max m₁ m₂) := by
      rw [liftDiffOp_eq_of_mem hm₁']; exact (DifferentialOperator.liftEndOfFormallyEtale B _).2
    have hLQ : (liftDiffOp B Q : Module.End K B) ∈ diffOpFiltration K B (max m₁ m₂) := by
      rw [liftDiffOp_eq_of_mem hm₂']; exact (DifferentialOperator.liftEndOfFormallyEtale B _).2
    refine (eq_liftDiffOp_of_mem (P := P + Q) (add_mem hm₁' hm₂')
      (D := liftDiffOp B P + liftDiffOp B Q) (add_mem hLP hLQ) fun a ↦ ?_).symm
    change (liftDiffOp B P : Module.End K B) (algebraMap A B a) +
        (liftDiffOp B Q : Module.End K B) (algebraMap A B a) = algebraMap A B (P.1 a + Q.1 a)
    rw [liftDiffOp_eq_of_mem hm₁', liftDiffOp_eq_of_mem hm₂',
      DifferentialOperator.liftEndOfFormallyEtale_algebraMap,
      DifferentialOperator.liftEndOfFormallyEtale_algebraMap, map_add]
  commutes' k := (eq_liftDiffOp_of_mem (m := 0) (P := algebraMap K (diffOpSubalgebra K A) k)
    (TauCeti.mem_differentialOperators_zero_iff.mpr fun _ _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one])
    (D := algebraMap K (diffOpSubalgebra K B) k)
    (TauCeti.mem_differentialOperators_zero_iff.mpr fun _ _ ↦ by
      simp [Algebra.algebraMap_eq_smul_one])
    fun a ↦ by
      change k • algebraMap A B a = algebraMap A B (k • a)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K A B]).symm

private lemma liftDiffOpAlgHom_coe_apply {K A B : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Algebra.FormallyEtale A B]
    (P : diffOpSubalgebra K A) (a : A) :
    (liftDiffOpAlgHom B P : Module.End K B) (algebraMap A B a) =
      algebraMap A B ((P : Module.End K A) a) :=
  DifferentialOperator.liftEndOfFormallyEtale_algebraMap _ a

private lemma liftDiffOpAlgHom_lmul {K A B : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Algebra.FormallyEtale A B]
    (a : A) :
    liftDiffOpAlgHom B (diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra a) =
      diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (algebraMap A B a) := by
  refine (eq_liftDiffOp_of_mem (m := 0)
    (P := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra a)
    (diffOpFiltration_zero_eq_range_lmul (K := K) (A := A) ▸ ⟨a, rfl⟩)
    (D := diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (algebraMap A B a))
    (diffOpFiltration_zero_eq_range_lmul (K := K) (A := B) ▸ ⟨algebraMap A B a, rfl⟩)
    fun x ↦ ?_).symm
  change algebraMap A B a * algebraMap A B x = algebraMap A B (a * x); rw [map_mul]

private lemma smulCommutator_mem_same_order {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {m : ℕ} {P : Module.End K A} (hP : P ∈ diffOpFiltration K A m) (b : A) :
    TauCeti.smulCommutator K b P ∈ diffOpFiltration K A m := by
  cases m with
  | zero =>
    rw [TauCeti.smulCommutator_eq_zero_of_mem_differentialOperators_zero hP]; exact zero_mem _
  | succ k =>
    exact TauCeti.differentialOperators_mono (Nat.le_succ k)
      (TauCeti.smulCommutator_mem_differentialOperators hP b)

private lemma liftDiffOpAlgHom_smulCommutator {K A B : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.FormallyEtale A B] (b : A) {m : ℕ} (Q : diffOpSubalgebra K A)
    (hQm : (Q : Module.End K A) ∈ diffOpFiltration K A m) :
    TauCeti.smulCommutator K (algebraMap A B b) (liftDiffOpAlgHom B Q : Module.End K B) =
      (liftDiffOpAlgHom B ⟨TauCeti.smulCommutator K b Q.1,
        (mem_diffOpSubalgebra_iff K A).mpr ⟨m, smulCommutator_mem_same_order hQm b⟩⟩ :
          Module.End K B) := by
  let Q' : diffOpSubalgebra K A := ⟨TauCeti.smulCommutator K b Q.1,
    (mem_diffOpSubalgebra_iff K A).mpr ⟨m, smulCommutator_mem_same_order hQm b⟩⟩
  have hL : (liftDiffOpAlgHom B Q : Module.End K B) ∈ diffOpFiltration K B m := by
    change (liftDiffOp B Q : Module.End K B) ∈ diffOpFiltration K B m
    rw [liftDiffOp_eq_of_mem hQm]; exact (DifferentialOperator.liftEndOfFormallyEtale B _).2
  have hR : (liftDiffOpAlgHom B Q' : Module.End K B) ∈ diffOpFiltration K B m := by
    change (liftDiffOp B Q' : Module.End K B) ∈ diffOpFiltration K B m
    rw [liftDiffOp_eq_of_mem (smulCommutator_mem_same_order hQm b)]
    exact (DifferentialOperator.liftEndOfFormallyEtale B _).2
  refine DifferentialOperator.ext_of_formallyUnramified (A := A) (m := m)
    (smulCommutator_mem_same_order hL _) hR fun a ↦ ?_
  rw [TauCeti.smulCommutator_apply_apply, smul_eq_mul, liftDiffOpAlgHom_coe_apply, ← map_mul,
    liftDiffOpAlgHom_coe_apply, liftDiffOpAlgHom_coe_apply, smul_eq_mul, ← map_mul, ← map_sub]
  exact congrArg (algebraMap A B) (TauCeti.smulCommutator_apply_apply b Q.1 a).symm

private noncomputable def diffOpLocToTargetHom {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (B : Type*) [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (S : Submonoid A) [IsLocalization S B] [OreLocalization.OreSet (diffOpSubmonoid K A S)] :
    (diffOpSubalgebra K A)[(diffOpSubmonoid K A S)⁻¹] →ₐ[K] diffOpSubalgebra K B :=
  let _ : Algebra.FormallyEtale A B := .of_isLocalization S
  let ιB := diffOpSubalgebraMap (K := K) (A := B) range_lmul_le_diffOpSubalgebra
  let fS : diffOpSubmonoid K A S →* (diffOpSubalgebra K B)ˣ :=
    { toFun := fun s_D ↦
        let u := (IsLocalization.map_units B
          ⟨(s_D.1.1 : Module.End K A) 1, val_one_mem_subalgSubmonoid s_D.2⟩).unit
        { val := ιB (u : B), inv := ιB (↑u⁻¹ : B)
          val_inv := by rw [← map_mul, Units.mul_inv, map_one]
          inv_val := by rw [← map_mul, Units.inv_mul, map_one] }
      map_one' := Units.ext <| by
        change ιB (algebraMap A B ((1 : Module.End K A) 1)) = 1; simp [ιB]
      map_mul' := fun s₁ s₂ ↦ Units.ext <| by
        have h1 : (((s₁ * s₂ : diffOpSubmonoid K A S).1 : diffOpSubalgebra K A).1) 1 =
            (s₁.1.1 : Module.End K A) 1 * (s₂.1.1 : Module.End K A) 1 := by
          change ((s₁.1 * s₂.1 : diffOpSubalgebra K A).1) 1 = _
          conv_lhs => rw [← diffOpSubalgebraMap_val_one s₁.2, ← diffOpSubalgebraMap_val_one s₂.2]
          simp [coe_diffOpSubalgebraMap_apply]
        change ιB (algebraMap A B (((s₁ * s₂ : diffOpSubmonoid K A S).1 :
          diffOpSubalgebra K A).1 1)) = ιB (algebraMap A B _) * ιB (algebraMap A B _)
        rw [h1, map_mul, map_mul] }
  algHomOfOreUniversal (liftDiffOpAlgHom B) fS fun s_D ↦ by
    have hs := diffOpSubalgebraMap_val_one s_D.2
    conv_lhs => rw [← hs]; exact liftDiffOpAlgHom_lmul _
    change ιB (algebraMap A B _) = ιB _
    rw [IsUnit.unit_spec]

private lemma diffOpLocToTargetHom_one {K A B : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (S : Submonoid A) [IsLocalization S B] [OreLocalization.OreSet (diffOpSubmonoid K A S)]
    (P : diffOpSubalgebra K A) :
    let _ : Algebra.FormallyEtale A B := .of_isLocalization S
    diffOpLocToTargetHom B S (P /ₒ 1) = liftDiffOpAlgHom B P := by
  let _ : Algebra.FormallyEtale A B := .of_isLocalization S
  change ((diffOpSubalgebraMap _ (↑((IsLocalization.map_units B
    ⟨(1 : Module.End K A) 1, S.one_mem⟩).unit⁻¹ : Bˣ) : B)) *
    liftDiffOpAlgHom B P : diffOpSubalgebra K B) = _
  have h1 : (↑((IsLocalization.map_units B
      ⟨(1 : Module.End K A) 1, S.one_mem⟩).unit⁻¹ : Bˣ) : B) = 1 := by simp
  rw [h1, map_one, one_mul]

private lemma diffOpLocToTargetHom_surj_filtration {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] (B : Type*) [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] {S : Submonoid A} [IsLocalization S B] (hS : S ≤ A⁰)
    [Algebra.FormallyEtale A B] (i : ℕ) (D : diffOpSubalgebra K B)
    (hDi : (D : Module.End K B) ∈ diffOpFiltration K B i) :
    ∃ (P : diffOpSubalgebra K A) (s : S), (P : Module.End K A) ∈ diffOpFiltration K A i ∧
      diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (algebraMap A B s.1) * D =
        liftDiffOpAlgHom B P := by
  induction i generalizing D with
  | zero =>
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj S ((D : Module.End K B) 1)
    refine ⟨diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra a, s,
      diffOpFiltration_zero_eq_range_lmul (K := K) (A := A) ▸ ⟨a, rfl⟩, ?_⟩
    rw [liftDiffOpAlgHom_lmul]; apply Subtype.ext; ext y
    change algebraMap A B s.1 * (D : Module.End K B) y = algebraMap A B a * y
    rw [DifferentialOperator.apply_eq_smul_one_of_mem_zero hDi y, smul_eq_mul, mul_left_comm,
      mul_comm (algebraMap A B s.1), has, mul_comm y]
  | succ i ih =>
    classical
    let σ := Algebra.EssFiniteType.finset K A
    have hcomm_ex : ∀ x : σ, ∃ (P : diffOpSubalgebra K A) (s : S),
        (P : Module.End K A) ∈ diffOpFiltration K A i ∧
          diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (algebraMap A B s.1) *
            ⟨TauCeti.smulCommutator K (algebraMap A B x.1) D.1,
              (mem_diffOpSubalgebra_iff K B).mpr
                ⟨i, TauCeti.smulCommutator_mem_differentialOperators hDi _⟩⟩ =
            liftDiffOpAlgHom B P :=
      fun x ↦ ih _ (TauCeti.smulCommutator_mem_differentialOperators hDi _)
    choose P_x s_x hPx_filt hPx_eq using hcomm_ex
    obtain ⟨⟨a₀, s₀⟩, has₀⟩ := IsLocalization.surj S ((D : Module.End K B) 1)
    let s : S := s₀ * ∏ x : σ, s_x x
    let D' : diffOpSubalgebra K B :=
      diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (algebraMap A B s.1) * D
    have hD'i : (D' : Module.End K B) ∈ diffOpFiltration K B (i + 1) :=
      TauCeti.smul_mem_differentialOperators (algebraMap A B s.1) hDi
    have hD'1 : (D' : Module.End K B) 1 = algebraMap A B ((∏ x : σ, (s_x x).1) * a₀) := by
      change algebraMap A B (s₀.1 * S.subtype (∏ x : σ, s_x x)) * D.1 1 = _
      rw [map_prod S.subtype, map_mul, mul_right_comm, mul_comm (algebraMap A B s₀.1) (D.1 1),
        has₀, ← map_mul, mul_comm a₀]; rfl
    let smulOp (b : A) (Q : diffOpSubalgebra K A) : diffOpSubalgebra K A :=
      diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra b * Q
    have hsmulOp_lift (b : A) (Q : diffOpSubalgebra K A) :
        (liftDiffOpAlgHom B (smulOp b Q) : Module.End K B) =
          algebraMap A B b • (liftDiffOpAlgHom B Q : Module.End K B) := by
      rw [map_mul, liftDiffOpAlgHom_lmul]; rfl
    let T : Subalgebra K A :=
      { carrier := {a : A | (D' : Module.End K B) (algebraMap A B a) ∈ Set.range (algebraMap A B)
          ∧ ∃ Q : diffOpSubalgebra K A, (Q : Module.End K A) ∈ diffOpFiltration K A i ∧
            TauCeti.smulCommutator K (algebraMap A B a) D'.1 =
              (liftDiffOpAlgHom B Q : Module.End K B)}
        mul_mem' := fun {a b} ⟨_, Qa, hQa_f, hQa_e⟩ ⟨⟨cb, hb⟩, Qb, hQb_f, hQb_e⟩ ↦ by
          refine ⟨⟨Qa.1 b + a * cb, ?_⟩,
            smulOp a Qb + smulOp b Qa + ⟨TauCeti.smulCommutator K b Qa.1,
              (mem_diffOpSubalgebra_iff K A).mpr ⟨i, smulCommutator_mem_same_order hQa_f b⟩⟩,
            add_mem (add_mem (TauCeti.smul_mem_differentialOperators a hQb_f)
              (TauCeti.smul_mem_differentialOperators b hQa_f))
              (smulCommutator_mem_same_order hQa_f b), ?_⟩
          · rw [map_add, map_mul, map_mul, hb, ← liftDiffOpAlgHom_coe_apply Qa b, ← hQa_e,
              TauCeti.smulCommutator_apply_apply, smul_eq_mul, ← map_mul]
            exact sub_add_cancel _ _
          · rw [map_mul, TauCeti.smulCommutator_mul, hQa_e, hQb_e, map_add, map_add,
              Subalgebra.coe_add, Subalgebra.coe_add, hsmulOp_lift, hsmulOp_lift,
              ← liftDiffOpAlgHom_smulCommutator b Qa hQa_f]
        one_mem' := ⟨⟨(∏ x : σ, (s_x x).1) * a₀, by
          change algebraMap A B _ = D'.1 (algebraMap A B 1); rw [map_one, hD'1]⟩,
          0, zero_mem _, by
            rw [map_one, map_zero, ZeroMemClass.coe_zero]
            exact LinearMap.congr_fun TauCeti.smulCommutator_one D'.1⟩
        add_mem' := fun ⟨⟨ca, ha⟩, Qa, hQa_f, hQa_e⟩ ⟨⟨cb, hb⟩, Qb, hQb_f, hQb_e⟩ ↦
          ⟨⟨ca + cb, by rw [map_add, map_add, D'.1.map_add, ha, hb]⟩, Qa + Qb,
            add_mem hQa_f hQb_f, by rw [map_add, TauCeti.smulCommutator_add, LinearMap.add_apply,
              hQa_e, hQb_e, map_add, Subalgebra.coe_add]⟩
        algebraMap_mem' := fun k ↦
          ⟨⟨algebraMap K A k * ((∏ x : σ, (s_x x).1) * a₀), by
            have h1 : D'.1 (algebraMap A B (algebraMap K A k)) = k • D'.1 1 := by
              rw [← IsScalarTower.algebraMap_apply K A B, Algebra.algebraMap_eq_smul_one,
                D'.1.map_smul]
            rw [h1, hD'1, map_mul, ← IsScalarTower.algebraMap_apply K A B, Algebra.smul_def]⟩,
          0, zero_mem _, by
            rw [← IsScalarTower.algebraMap_apply K A B k, map_zero, ZeroMemClass.coe_zero]
            exact LinearMap.congr_fun (TauCeti.smulCommutator_algebraMap k) D'.1⟩ }
    have hT_fin : (σ : Set A) ⊆ T := fun x hx ↦ by
      let x' : σ := ⟨x, hx⟩; let s_rest : S := s₀ * ∏ y ∈ Finset.univ.erase x', s_x y
      have hs_eq : s = s_rest * s_x x' := Subtype.ext <| by
        change s₀.1 * S.subtype (∏ y : σ, s_x y) =
          (s₀.1 * S.subtype (∏ y ∈ Finset.univ.erase x', s_x y)) * (s_x x').1
        rw [map_prod S.subtype, map_prod S.subtype, mul_assoc]
        congr 1; exact (Finset.mul_prod_erase Finset.univ (fun y ↦ (s_x y).1)
          (Finset.mem_univ x')).symm.trans (mul_comm _ _)
      have hcomm_eq : TauCeti.smulCommutator K (algebraMap A B x) D'.1 =
          (liftDiffOpAlgHom B (smulOp s_rest.1 (P_x x')) : Module.End K B) := by
        have hD'_smul : D'.1 = algebraMap A B s.1 • D.1 := rfl
        rw [hD'_smul, hs_eq, Submonoid.coe_mul, map_mul, mul_smul,
          TauCeti.smulCommutator_apply_smul]
        have hpx := congrArg (fun z : diffOpSubalgebra K B ↦ (z : Module.End K B)) (hPx_eq x')
        change algebraMap A B (s_x x').1 • TauCeti.smulCommutator K (algebraMap A B x) D.1 =
          (liftDiffOpAlgHom B (P_x x') : Module.End K B) at hpx
        rw [TauCeti.smulCommutator_apply_smul, hpx, hsmulOp_lift]
      refine ⟨⟨s_rest.1 * (P_x x').1 1 + x * ((∏ y : σ, (s_x y).1) * a₀), ?_⟩,
        smulOp s_rest.1 (P_x x'), TauCeti.smul_mem_differentialOperators _ (hPx_filt x'),
        hcomm_eq⟩
      have hdiff_1 : (D' : Module.End K B) (algebraMap A B x) =
          (TauCeti.smulCommutator K (algebraMap A B x) D'.1) 1 +
            algebraMap A B x * (D' : Module.End K B) 1 := by
        simp [TauCeti.smulCommutator_apply_apply, smul_eq_mul]
      have hP1 : ((liftDiffOpAlgHom B (P_x x') : Module.End K B) 1) =
          algebraMap A B ((P_x x').1 1) := by
        have h := liftDiffOpAlgHom_coe_apply (B := B) (P_x x') 1; rwa [map_one] at h
      rw [hdiff_1, hcomm_eq, hD'1, map_add, map_mul, map_mul, hsmulOp_lift, LinearMap.smul_apply,
        smul_eq_mul, hP1]
    have hT_inv : ∀ u : Aˣ, (u : A) ∈ T → (↑u⁻¹ : A) ∈ T := fun u ⟨_, Qu, hQu_f, hQu_e⟩ ↦ by
      let v : A := ↑u⁻¹
      have hv_range :
          (D' : Module.End K B) (algebraMap A B v) ∈ Set.range (algebraMap A B) := by
        refine ⟨v * ((∏ x : σ, (s_x x).1) * a₀ - Qu.1 v), ?_⟩
        have h1 := TauCeti.apply_smul_eq_smulCommutator_add (algebraMap A B u.1) D'.1
          (algebraMap A B v)
        rw [smul_eq_mul, ← map_mul, Units.mul_inv, map_one, hD'1, hQu_e,
          liftDiffOpAlgHom_coe_apply] at h1
        have hsub : algebraMap A B ((∏ x : σ, (s_x x).1) * a₀) - algebraMap A B (Qu.1 v) =
            algebraMap A B u.1 * D'.1 (algebraMap A B v) := (eq_sub_of_add_eq' h1.symm).symm
        rw [map_mul, map_sub, hsub, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      have hcomm_v : TauCeti.smulCommutator K (algebraMap A B v) D'.1 =
          (liftDiffOpAlgHom B (-(smulOp (v * v) Qu + smulOp v ⟨TauCeti.smulCommutator K v Qu.1,
            (mem_diffOpSubalgebra_iff K A).mpr ⟨i, smulCommutator_mem_same_order hQu_f v⟩⟩)) :
            Module.End K B) := by
        have h0 : TauCeti.smulCommutator K (algebraMap A B u.1 * algebraMap A B v) D'.1 = 0 := by
          rw [← map_mul, Units.mul_inv, map_one]
          exact LinearMap.congr_fun TauCeti.smulCommutator_one D'.1
        rw [TauCeti.smulCommutator_mul, hQu_e, liftDiffOpAlgHom_smulCommutator v Qu hQu_f] at h0
        have hv_mul := congrArg (algebraMap A B v • ·) h0
        rw [smul_zero, smul_add, smul_add, smul_smul, ← map_mul, Units.inv_mul, map_one,
          one_smul, smul_smul, ← map_mul, add_assoc] at hv_mul
        rw [eq_neg_of_add_eq_zero_left hv_mul, map_neg, Subalgebra.coe_neg, map_add,
          Subalgebra.coe_add, hsmulOp_lift, hsmulOp_lift]
      exact ⟨hv_range, _, neg_mem (add_mem (TauCeti.smul_mem_differentialOperators _ hQu_f)
        (TauCeti.smul_mem_differentialOperators _ (smulCommutator_mem_same_order hQu_f v))),
        hcomm_v⟩
    have hD'_range : ∀ a : A, ∃ b : A, (D' : Module.End K B) (algebraMap A B a) =
        algebraMap A B b := fun a ↦ by
      have ha : a ∈ T := subalgebra_eq_top_of_essFiniteType T hT_fin hT_inv ▸ Algebra.mem_top
      exact ⟨ha.1.choose, ha.1.choose_spec.symm⟩
    choose f hf using hD'_range
    have hinj : Function.Injective (algebraMap A B) := IsLocalization.injective B hS
    let fLin : Module.End K A :=
      { toFun := f
        map_add' := fun x y ↦ hinj <| by
          rw [map_add, ← hf x, ← hf y, ← hf (x + y), ← D'.1.map_add, ← map_add]
        map_smul' := fun k x ↦ hinj <| by
          have hk : ∀ z : A, algebraMap A B (k • z) = k • algebraMap A B z := fun z ↦ by
            simp only [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K A B]
          rw [RingHom.id_apply, hk, ← hf x, ← hf (k • x), hk, D'.1.map_smul] }
    have hf_list : ∀ (n : ℕ) (g : Fin n → A) (a : A),
        algebraMap A B ((List.ofFn fun j ↦ TauCeti.smulCommutator K (g j)).prod fLin a) =
          ((List.ofFn fun j ↦ TauCeti.smulCommutator K (algebraMap A B (g j))).prod D'.1)
            (algebraMap A B a) := fun n ↦ by
      induction n with
      | zero => intro g a; simp [fLin, hf]
      | succ n ih_n =>
        intro g a
        rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp,
          List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
        simp only [TauCeti.smulCommutator_apply_apply, smul_eq_mul, map_sub, map_mul]
        rw [ih_n (fun j ↦ g j.succ) (g 0 * a), ih_n (fun j ↦ g j.succ) a, map_mul]
    have hf_filt : fLin ∈ diffOpFiltration K A (i + 1) := by
      rw [TauCeti.mem_differentialOperators_iff_forall_list_prod]
      intro g; ext a; apply hinj
      rw [LinearMap.zero_apply, map_zero, hf_list,
        TauCeti.mem_differentialOperators_iff_forall_list_prod.mp hD'i _, LinearMap.zero_apply]
    exact ⟨⟨fLin, (mem_diffOpSubalgebra_iff K A).mpr ⟨i + 1, hf_filt⟩⟩, s, hf_filt,
      eq_liftDiffOp_of_mem hf_filt hD'i hf⟩

private lemma diffOpLocToTargetHom_mul_eq {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (B : Type*) [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (S : Submonoid A) [IsLocalization S B] [OreLocalization.OreSet (diffOpSubmonoid K A S)]
    {D : diffOpSubalgebra K B} {P : diffOpSubalgebra K A} {s : S}
    (heq : let _ : Algebra.FormallyEtale A B := .of_isLocalization S
      diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (algebraMap A B s.1) * D =
        liftDiffOpAlgHom B P) :
    diffOpLocToTargetHom B S
      (P /ₒ toSubalgSubmonoid (K := K) (A := A) range_lmul_le_diffOpSubalgebra s) = D := by
  let _ : Algebra.FormallyEtale A B := .of_isLocalization S
  let u := (IsLocalization.map_units B s).unit
  have hunit : IsUnit (diffOpSubalgebraMap (K := K) (A := B) range_lmul_le_diffOpSubalgebra
      (algebraMap A B s.1)) :=
    ⟨⟨diffOpSubalgebraMap _ (u : B), diffOpSubalgebraMap _ (↑u⁻¹ : B),
      by rw [← map_mul, Units.mul_inv, map_one],
      by rw [← map_mul, Units.inv_mul, map_one]⟩, rfl⟩
  refine hunit.mul_left_cancel ?_
  let s_D : diffOpSubmonoid K A S := toSubalgSubmonoid range_lmul_le_diffOpSubalgebra s
  have hmap : diffOpSubalgebraMap (K := K) (A := B) range_lmul_le_diffOpSubalgebra
      (algebraMap A B s.1) = diffOpLocToTargetHom B S (s_D.1 /ₒ 1) := by
    rw [diffOpLocToTargetHom_one]; exact (liftDiffOpAlgHom_lmul s.1).symm
  have hmul : diffOpLocToTargetHom B S (s_D.1 /ₒ 1) *
      diffOpLocToTargetHom B S (P /ₒ s_D) = liftDiffOpAlgHom B P := by
    rw [← map_mul, OreLocalization.mul_cancel, diffOpLocToTargetHom_one]
  exact (hmap ▸ hmul).trans heq.symm

/-- Canonical $K$-algebra isomorphism $\mathcal{D}(A)[S_{\mathcal{D}}^{-1}] \simeqₐ[K]
\mathcal{D}(B)$ for any localization $B$ of $A$ at $S \subseteq A^0$. -/
noncomputable def diffOpOreAlgEquiv {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] (B : Type*) [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (S : Submonoid A) [IsLocalization S B] (hS : S ≤ A⁰)
    [OreLocalization.OreSet (diffOpSubmonoid K A S)] :
    (diffOpSubalgebra K A)[(diffOpSubmonoid K A S)⁻¹] ≃ₐ[K] diffOpSubalgebra K B := by
  let _ : Algebra.FormallyEtale A B := .of_isLocalization S
  refine AlgEquiv.ofBijective (diffOpLocToTargetHom B S) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    refine OreLocalization.ind fun P s_D h0 ↦ ?_
    have hmul : diffOpLocToTargetHom B S (s_D.1 /ₒ (1 : diffOpSubmonoid K A S)) *
        diffOpLocToTargetHom B S (P /ₒ s_D) = 0 := by rw [h0, mul_zero]
    rw [← map_mul, OreLocalization.mul_cancel, diffOpLocToTargetHom_one] at hmul
    have hPend : P = 0 := Subtype.ext <| LinearMap.ext fun a ↦ IsLocalization.injective B hS <| by
      have h0' :=
        congrArg (fun z : diffOpSubalgebra K B ↦ (z : Module.End K B) (algebraMap A B a)) hmul
      rw [liftDiffOpAlgHom_coe_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply] at h0'
      change algebraMap A B (P.1 a) = algebraMap A B 0; rw [h0', map_zero]
    rw [hPend, OreLocalization.zero_oreDiv']
  · intro D
    obtain ⟨i, hi⟩ := (mem_diffOpSubalgebra_iff K B).mp D.2
    obtain ⟨P, s, _, heq⟩ := diffOpLocToTargetHom_surj_filtration B hS i D hi
    exact ⟨P /ₒ toSubalgSubmonoid _ s, diffOpLocToTargetHom_mul_eq B S heq⟩

/-- Filtration-level compatibility for `diffOpOreAlgEquiv`: order-$i$ operators on $B$ are
precisely images of fractions `P /ₒ s` with $P \in \mathcal{D}(A)_i$. -/
theorem diffOpOreAlgEquiv_filtration {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] (B : Type*) [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (S : Submonoid A) [IsLocalization S B] (hS : S ≤ A⁰)
    [OreLocalization.OreSet (diffOpSubmonoid K A S)] (i : ℕ) (D : diffOpSubalgebra K B) :
    (D : Module.End K B) ∈ diffOpFiltration K B i ↔
      ∃ (P : diffOpSubalgebra K A) (s : diffOpSubmonoid K A S),
        (P : Module.End K A) ∈ diffOpFiltration K A i ∧
          diffOpOreAlgEquiv B S hS (P /ₒ s) = D := by
  let _ : Algebra.FormallyEtale A B := .of_isLocalization S
  refine ⟨fun hDi ↦ ?_, ?_⟩
  · obtain ⟨P, s, hPi, heq⟩ := diffOpLocToTargetHom_surj_filtration B hS i D hDi
    exact ⟨P, toSubalgSubmonoid _ s, hPi, diffOpLocToTargetHom_mul_eq B S heq⟩
  · rintro ⟨P, s_D, hPi, rfl⟩
    let u := (IsLocalization.map_units B
      ⟨(s_D.1.1 : Module.End K A) 1, val_one_mem_subalgSubmonoid s_D.2⟩).unit
    change (diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra (↑u⁻¹ : B) *
      liftDiffOpAlgHom B P : diffOpSubalgebra K B).1 ∈ diffOpFiltration K B i
    have hLP : (liftDiffOpAlgHom B P : Module.End K B) ∈ diffOpFiltration K B i := by
      change (liftDiffOp B P : Module.End K B) ∈ diffOpFiltration K B i
      rw [liftDiffOp_eq_of_mem hPi]; exact (DifferentialOperator.liftEndOfFormallyEtale B _).2
    exact TauCeti.smul_mem_differentialOperators (↑u⁻¹ : B) hLP

/-- Compatibility of `diffOpOreAlgEquiv` with numerator evaluation on `algebraMap A B a`. -/
@[simp]
theorem diffOpOreAlgEquiv_numerator_algebraMap {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] (B : Type*) [CommRing B] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (S : Submonoid A) [IsLocalization S B] (hS : S ≤ A⁰)
    [OreLocalization.OreSet (diffOpSubmonoid K A S)] (P : diffOpSubalgebra K A) (a : A) :
    (diffOpOreAlgEquiv B S hS (P /ₒ 1) : Module.End K B) (algebraMap A B a) =
      algebraMap A B ((P : Module.End K A) a) := by
  let _ : Algebra.FormallyEtale A B := .of_isLocalization S
  change (diffOpLocToTargetHom B S (P /ₒ 1) : Module.End K B) (algebraMap A B a) = _
  rw [diffOpLocToTargetHom_one]; exact liftDiffOpAlgHom_coe_apply P a

/-- Specialized isomorphism $\mathcal{D}(A)[S_{\mathcal{D}}^{-1}] \simeqₐ[K]
\mathcal{D}(S^{-1} A)$. -/
noncomputable abbrev diffOpOreLocalizationAlgEquiv {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] (S : Submonoid A) (hS : S ≤ A⁰)
    [OreLocalization.OreSet (diffOpSubmonoid K A S)] :
    (diffOpSubalgebra K A)[(diffOpSubmonoid K A S)⁻¹] ≃ₐ[K]
      diffOpSubalgebra K (Localization S) :=
  diffOpOreAlgEquiv (Localization S) S hS

end DiffOpLocalizationIso

section EssentialityFromLocalization

variable {K A : Type*} [CommRing K] [CommRing A] [IsDomain A] [Algebra K A]

/-- Surjectivity of $R[S_R^{-1}] \to \mathcal{D}(A)[S_{\mathcal{D}}^{-1}]$ is equivalent to
clearing left $S$-denominators into $R$. -/
theorem surjective_subalgOreToDiffOpOreAlgHom_iff {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    {S : Submonoid A} (hS : S ≤ A⁰)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)]
    [OreLocalization.OreSet (diffOpSubmonoid K A S)] :
    Function.Surjective (subalgOreToDiffOpOreAlgHom hAR hRD S) ↔
      ∀ P : diffOpSubalgebra K A, ∃ s : S, s.1 • P ∈ subalgLeftSubmodule hAR hRD := by
  refine ⟨fun hsurj P ↦ ?_, fun hclear ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hsurj (P /ₒ 1)
    induction q using OreLocalization.ind with | _ Q s_R
    let s : S := ⟨(s_R.1.1 : Module.End K A) 1, val_one_mem_subalgSubmonoid s_R.2⟩
    refine ⟨s, ?_⟩
    rw [subalgOreToDiffOpOreAlgHom_oreDiv] at hq
    let ms := mapSubalgSubmonoid hRD S s_R
    have hmul : (ms.1 /ₒ (1 : diffOpSubmonoid K A S)) * (Subalgebra.inclusion hRD Q /ₒ ms) =
        (ms.1 /ₒ (1 : diffOpSubmonoid K A S)) * (P /ₒ 1) := congrArg ((ms.1 /ₒ 1) * ·) hq
    rw [OreLocalization.mul_cancel, OreLocalization.mul_div_one] at hmul
    have hms : ms.1 = diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra s.1 := Subtype.ext <| by
      have h := congrArg Subtype.val (diffOpSubalgebraMap_val_one s_R.2)
      simpa [ms, mapSubalgSubmonoid, s, coe_diffOpSubalgebraMap_apply] using h.symm
    have hdiff : Subalgebra.inclusion hRD Q - s.1 • P ∈
        OreLocalization.leftTorsionSet (diffOpSubmonoid K A S) := by
      rw [← OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet (s := 1), sub_eq_add_neg,
        ← OreLocalization.add_oreDiv, ← OreLocalization.neg_def, hmul, hms]
      change (s.1 • P : diffOpSubalgebra K A) /ₒ (1 : diffOpSubmonoid K A S) +
          -((s.1 • P : diffOpSubalgebra K A) /ₒ 1) = 0
      exact add_neg_cancel _
    rw [leftTorsionSet_subalgSubmonoid range_lmul_le_diffOpSubalgebra hS, Set.mem_singleton_iff,
      sub_eq_zero] at hdiff
    exact (mem_subalgLeftSubmodule_iff hAR hRD).mpr (hdiff ▸ Q.2)
  · refine OreLocalization.ind fun P s_D ↦ ?_
    obtain ⟨t, Q, hQ⟩ := hclear P
    let t_R := toSubalgSubmonoid hAR t
    let s_R := toSubalgSubmonoid hAR
      ⟨(s_D.1.1 : Module.End K A) 1, val_one_mem_subalgSubmonoid s_D.2⟩
    refine ⟨Q /ₒ (t_R * s_R), ?_⟩
    rw [subalgOreToDiffOpOreAlgHom_oreDiv,
      OreLocalization.expand' P s_D (toSubalgSubmonoid range_lmul_le_diffOpSubalgebra t)]
    have hQ' : Subalgebra.inclusion hRD Q = t.1 • P :=
      Subtype.ext (congrArg (fun z : diffOpSubalgebra K A ↦ z.1) hQ)
    congr 1; exact Subtype.ext <| by
      change Subalgebra.inclusion hRD (t_R * s_R).1 =
        (toSubalgSubmonoid range_lmul_le_diffOpSubalgebra t).1 * s_D.1
      rw [Submonoid.coe_mul, map_mul]; congr 1; exact Subtype.ext <| by
        have h := congrArg Subtype.val (diffOpSubalgebraMap_val_one s_D.2)
        simpa [s_R, toSubalgSubmonoid, coe_diffOpSubalgebraMap_apply] using h

/-- Surjectivity of $R[S_R^{-1}] \to \mathcal{D}(A)[S_{\mathcal{D}}^{-1}]$ also yields right
$S$-multipliers into $R$ via the left/right Ore equivalence. -/
theorem exists_op_smul_mem_of_surjective_subalgOreToDiffOpOreAlgHom
    {R : Subalgebra K (Module.End K A)} (hAR : (Algebra.lmul K A).range ≤ R)
    (hRD : R ≤ diffOpSubalgebra K A) {S : Submonoid A} (hS : S ≤ A⁰)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)]
    [OreLocalization.OreSet (diffOpSubmonoid K A S)]
    (hsurj : Function.Surjective (subalgOreToDiffOpOreAlgHom hAR hRD S))
    (P : diffOpSubalgebra K A) :
    ∃ s : S, MulOpposite.op s.1 • P ∈ subalgRightSubmodule hAR hRD := by
  let _ : OreLocalization.OreSet (subalgSubmonoid hAR S).op :=
    (OreLocalization.isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite.mp
      (isDenominatorSet_subalgSubmonoid hAR hRD hS).isRightDenominatorSet).oreSet
  obtain ⟨q, hq⟩ := hsurj (P /ₒ 1)
  let qR := leftRightOreRingEquiv (subalgSubmonoid hAR S) q
  obtain ⟨x, hx⟩ : ∃ x, MulOpposite.op x = qR := ⟨qR.unop, MulOpposite.op_unop qR⟩
  induction x using OreLocalization.ind with | _ Q_op s_op
  let Q : R := Q_op.unop
  let s_R : subalgSubmonoid hAR S := ⟨s_op.1.unop, s_op.2⟩
  let s : S := ⟨(s_R.1.1 : Module.End K A) 1, val_one_mem_subalgSubmonoid s_R.2⟩
  have hq_eq : q = (Q /ₒ (1 : subalgSubmonoid hAR S)) * ((1 : R) /ₒ s_R) := by
    have hsym := leftRightOreRingEquiv_symm_rightFrac (subalgSubmonoid hAR S) Q s_R
    have hq' := congrArg (leftRightOreRingEquiv (subalgSubmonoid hAR S)).symm hx
    simpa [qR, Q, s_R] using hq'.symm.trans hsym
  rw [hq_eq, map_mul, subalgOreToDiffOpOreAlgHom_oreDiv,
    subalgOreToDiffOpOreAlgHom_oreDiv] at hq
  let ms := mapSubalgSubmonoid hRD S s_R
  have hmul : ((Subalgebra.inclusion hRD Q /ₒ 1) * ((1 /ₒ ms) :
      (diffOpSubalgebra K A)[(diffOpSubmonoid K A S)⁻¹])) * (ms.1 /ₒ 1) =
      (P /ₒ 1) * (ms.1 /ₒ 1) := congrArg (· * (ms.1 /ₒ 1)) hq
  have hinv : ((1 /ₒ ms : (diffOpSubalgebra K A)[(diffOpSubmonoid K A S)⁻¹]) * (ms.1 /ₒ 1)) = 1 :=
    (OreLocalization.numeratorUnit ms).inv_val
  rw [mul_assoc, hinv, mul_one, OreLocalization.mul_div_one] at hmul
  have heq : ms.1 = diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra s.1 := Subtype.ext <| by
    have h := congrArg Subtype.val (diffOpSubalgebraMap_val_one s_R.2)
    simpa [ms, mapSubalgSubmonoid, s, coe_diffOpSubalgebraMap_apply] using h.symm
  have hdiff : MulOpposite.op s.1 • P - Subalgebra.inclusion hRD Q ∈
      OreLocalization.leftTorsionSet (diffOpSubmonoid K A S) := by
    rw [← OreLocalization.oreDiv_eq_zero_iff_mem_leftTorsionSet (s := 1), sub_eq_add_neg,
      ← OreLocalization.add_oreDiv, ← OreLocalization.neg_def,
      show MulOpposite.op s.1 • P = P * ms.1 from Subtype.ext (by rw [heq]; rfl), hmul]
    exact add_neg_cancel _
  rw [leftTorsionSet_subalgSubmonoid range_lmul_le_diffOpSubalgebra hS, Set.mem_singleton_iff,
    sub_eq_zero] at hdiff
  exact ⟨s, (mem_subalgRightSubmodule_iff hAR hRD).mpr (hdiff ▸ Q.2)⟩

/-- **Lemma 3.3 (`\label{a28Dec19}`)**: if $S^{-1} R = S^{-1} \mathcal{D}(A)$, then $R$ is an
essential left and right $A$-submodule and an essential left and right $R$-submodule of
$\mathcal{D}(A)$. -/
theorem isEssential_subalg_of_surjective_subalgOreToDiffOpOreAlgHom
    {R : Subalgebra K (Module.End K A)} (hAR : (Algebra.lmul K A).range ≤ R)
    (hRD : R ≤ diffOpSubalgebra K A) {S : Submonoid A} (hS : S ≤ A⁰)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)]
    [OreLocalization.OreSet (diffOpSubmonoid K A S)]
    (hsurj : Function.Surjective (subalgOreToDiffOpOreAlgHom hAR hRD S)) :
    TauCeti.IsEssential (subalgLeftSubmodule hAR hRD) ∧
      TauCeti.IsEssential (subalgRightSubmodule hAR hRD) ∧
      @TauCeti.IsEssential R (diffOpSubalgebra K A) _ _ (moduleSubalgLeft hRD)
        (subalgLeftRSubmodule hRD) ∧
      @TauCeti.IsEssential Rᵐᵒᵖ (diffOpSubalgebra K A) _ _ (moduleSubalgRight hRD)
        (subalgRightRSubmodule hRD) := by
  have hclearL := (surjective_subalgOreToDiffOpOreAlgHom_iff hAR hRD hS).mp hsurj
  have hclearR := exists_op_smul_mem_of_surjective_subalgOreToDiffOpOreAlgHom hAR hRD hS hsurj
  have hL : ∀ P : diffOpSubalgebra K A, P ≠ 0 → ∃ s : S, s.1 • P ∈ subalgLeftSubmodule hAR hRD ∧
      s.1 • P ≠ 0 := fun P hP0 ↦ by
    obtain ⟨s, hsP⟩ := hclearL P
    have hs0 : s.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (hS s.2)
    exact ⟨s, hsP, fun h0 ↦ hP0 (Subtype.ext ((lmul_mul_eq_zero_iff hs0).mp
      (congrArg Subtype.val h0)))⟩
  have hR : ∀ P : diffOpSubalgebra K A, P ≠ 0 → ∃ s : S,
      MulOpposite.op s.1 • P ∈ subalgRightSubmodule hAR hRD ∧ MulOpposite.op s.1 • P ≠ 0 :=
    fun P hP0 ↦ by
    obtain ⟨s, hsP⟩ := hclearR P
    have hs0 : s.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (hS s.2)
    obtain ⟨i, hi⟩ := (mem_diffOpSubalgebra_iff K A).mp P.2
    exact ⟨s, hsP, fun h0 ↦ hP0 (Subtype.ext
      ((mul_lmul_eq_zero_iff_of_mem_diffOpFiltration hs0 hi).mp (congrArg Subtype.val h0)))⟩
  refine ⟨TauCeti.isEssential_iff_forall_exists_smul.mpr fun P hP ↦
      let ⟨s, hm, hn⟩ := hL P hP; ⟨s.1, hm, hn⟩,
    TauCeti.isEssential_iff_forall_exists_smul.mpr fun P hP ↦
      let ⟨s, hm, hn⟩ := hR P hP; ⟨MulOpposite.op s.1, hm, hn⟩, ?_, ?_⟩
  · let _ := moduleSubalgLeft hRD; rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro P hP0; obtain ⟨s, hm, hn⟩ := hL P hP0
    exact ⟨diffOpSubalgebraMap hAR s.1,
      ⟨⟨(s.1 • P).1, (mem_subalgLeftSubmodule_iff hAR hRD).mp hm⟩, Subtype.ext rfl⟩, hn⟩
  · let _ := moduleSubalgRight hRD; rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro P hP0; obtain ⟨s, hm, hn⟩ := hR P hP0
    exact ⟨MulOpposite.op (diffOpSubalgebraMap hAR s.1),
      ⟨⟨(MulOpposite.op s.1 • P).1, (mem_subalgRightSubmodule_iff hAR hRD).mp hm⟩,
        Subtype.ext rfl⟩, hn⟩

end EssentialityFromLocalization

end SubalgebraOreLocalization

end Papers.arxiv_2406_07569
