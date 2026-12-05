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

public import PaperLib.Algebra.Module.GoldieExtending
public import PaperLib.RingTheory.Jacobson.Quotient
public import PaperLib.RingTheory.Jacobson.Semiregular
public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Singular
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import TauCeti.Algebra.Module.Submodule.Essential
public import TauCeti.RingTheory.SimpleModule.Socle

/-!
# The Zhou Radical $\delta(R)$ and Its Five Characterizations

This module formalizes Section 1 and Theorem 2.1 of
Tugce Pekacar Calci and Serhat Emirhan Soycan,
*"Reversibility of rings with respect to the Zhou Radical"* (`arXiv:2405.08942v1`):

1. **Right socle ideal (`rightSocleIdeal`)**: the right socle $S_r = \mathrm{Soc}(R_R)$
   (`TauCeti.socle Rᵐᵒᵖ R`) as a two-sided ideal of an associative ring $R$ with identity.
2. **$\delta$-small submodules and the Zhou radical**: `IsDeltaSmall` (using canonical
   `Module.IsSingular`), `moduleZhouRadical`, `zhouRadical`, and `zhouRadicalTwoSided`.
3. **Theorem 2.1 (`main.tex:86-97`, Zhou [Theorem 1.6])**: equality of $\delta(R)$ with the five
   characterizations $R_1, R_2, R_3, R_4, R_5$ (`zhouSetR1_eq_zhouRadical`,
   `zhouSetR2_eq_zhouRadical`, `zhouSetR3_eq_zhouRadical`, `zhouSetR4_eq_zhouRadical`,
   `zhouSetR5_eq_zhouRadical`, and `isDeltaSmall_moduleZhouRadical`).

Remark 2.2, Lemma 2.3, Definition 2.4, Proposition 2.6, and Theorem 2.7 are formalized in
`Papers.arxiv_2405_08942.Basic`.
-/

public section

namespace Papers.arxiv_2405_08942

open MulOpposite

variable {R : Type*} [Ring R]

/-! ### 1. $\delta$-small submodules and singular quotients -/

/-- A submodule `N` of `M` is *$\delta$-small* in `M` (`N ≪_δ M`, Zhou 2000 Definition 1.1;
`main.tex:58`) if whenever `N ⊔ L = ⊤` with `M ⧸ L` singular, we have `L = ⊤`. -/
def IsDeltaSmall {R₀ M : Type*} [Ring R₀] [AddCommGroup M] [Module R₀ M]
    (N : Submodule R₀ M) : Prop :=
  ∀ L : Submodule R₀ M, N ⊔ L = ⊤ → Module.IsSingular R₀ (M ⧸ L) → L = ⊤

/-- Definitional unfolding of `IsDeltaSmall`. -/
theorem isDeltaSmall_def {R₀ M : Type*} [Ring R₀] [AddCommGroup M] [Module R₀ M]
    (N : Submodule R₀ M) :
    IsDeltaSmall N =
      (∀ L : Submodule R₀ M, N ⊔ L = ⊤ → Module.IsSingular R₀ (M ⧸ L) → L = ⊤) := by
  rfl

/-- Characterization of `IsDeltaSmall`. -/
@[simp]
theorem isDeltaSmall_iff {R₀ M : Type*} [Ring R₀] [AddCommGroup M] [Module R₀ M]
    {N : Submodule R₀ M} :
    IsDeltaSmall N ↔
      ∀ L : Submodule R₀ M, N ⊔ L = ⊤ → Module.IsSingular R₀ (M ⧸ L) → L = ⊤ := by
  rfl

/-- The *Zhou radical* $\delta(M)$ of a module `M` is the sum (supremum) of all $\delta$-small
submodules of `M` (`main.tex:58-61`). -/
def moduleZhouRadical (R₀ M : Type*) [Ring R₀] [AddCommGroup M] [Module R₀ M] :
    Submodule R₀ M :=
  sSup {N : Submodule R₀ M | IsDeltaSmall N}

/-- Definitional unfolding of `moduleZhouRadical`. -/
theorem moduleZhouRadical_def (R₀ M : Type*) [Ring R₀] [AddCommGroup M] [Module R₀ M] :
    moduleZhouRadical R₀ M = sSup {N : Submodule R₀ M | IsDeltaSmall N} := by
  rfl

/-- Every $\delta$-small submodule of `M` is contained in `moduleZhouRadical R₀ M`. -/
theorem le_moduleZhouRadical_of_isDeltaSmall {R₀ M : Type*} [Ring R₀] [AddCommGroup M]
    [Module R₀ M] {N : Submodule R₀ M} (hN : IsDeltaSmall N) :
    N ≤ moduleZhouRadical R₀ M :=
  le_sSup hN

private theorem map_opLinearEquiv_eq_opIdeal (L : Submodule Rᵐᵒᵖ R) :
    L.map (opLinearEquiv Rᵐᵒᵖ).toLinearMap = L.opIdeal := by
  ext r
  simp

/-- For a right ideal `L : Submodule Rᵐᵒᵖ R`, the cyclic quotient `R ⧸ L` is a singular right
`R`-module if and only if `L` is an essential right ideal of `R`. -/
theorem isSingular_quotient_iff_isEssential (L : Submodule Rᵐᵒᵖ R) :
    Module.IsSingular Rᵐᵒᵖ (R ⧸ L) ↔ TauCeti.IsEssential L := by
  rw [Module.isSingular_iff_forall]
  refine ⟨fun h ↦ ?_, fun hL q ↦ ?_⟩
  · have h1 := h (Submodule.Quotient.mk 1)
    have htor :
        Ideal.torsionOf Rᵐᵒᵖ (R ⧸ L) (Submodule.Quotient.mk 1) =
          L.map (opLinearEquiv Rᵐᵒᵖ).toLinearMap := by
      rw [map_opLinearEquiv_eq_opIdeal]
      ext r
      simp [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul]
    rw [htor, TauCeti.isEssential_map_equiv_iff (opLinearEquiv Rᵐᵒᵖ)] at h1
    exact h1
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L q
    have htor :
        Ideal.torsionOf Rᵐᵒᵖ (R ⧸ L) (Submodule.Quotient.mk x) =
          (L.comap (LinearMap.mulLeft Rᵐᵒᵖ x)).map (opLinearEquiv Rᵐᵒᵖ).toLinearMap := by
      rw [map_opLinearEquiv_eq_opIdeal]
      ext r
      simp [Ideal.mem_torsionOf_iff, ← Submodule.Quotient.mk_smul]
    rw [htor, TauCeti.isEssential_map_equiv_iff (opLinearEquiv Rᵐᵒᵖ)]
    exact hL.comap (LinearMap.mulLeft Rᵐᵒᵖ x)

/-! ### 2. The right socle $S_r = \mathrm{Soc}(R_R)$ as a two-sided ideal -/

private theorem map_mulLeft_le_socle (r : R) :
    (TauCeti.socle Rᵐᵒᵖ R).map (LinearMap.mulLeft Rᵐᵒᵖ r) ≤ TauCeti.socle Rᵐᵒᵖ R := by
  rw [Submodule.map_le_iff_le_comap]
  refine TauCeti.socle_le fun m hm ↦ ?_
  rw [← Submodule.map_le_iff_le_comap]
  have : IsSimpleModule Rᵐᵒᵖ m := hm
  let g : m →ₗ[Rᵐᵒᵖ] R := (LinearMap.mulLeft Rᵐᵒᵖ r).comp m.subtype
  have hmap : m.map (LinearMap.mulLeft Rᵐᵒᵖ r) = LinearMap.range g := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rcases eq_bot_or_eq_top (LinearMap.ker g) with hbot | htop
  · have hinj : Function.Injective g := LinearMap.ker_eq_bot.mp hbot
    have hSimpleRange : IsSimpleModule Rᵐᵒᵖ (LinearMap.range g) :=
      IsSimpleModule.congr (LinearEquiv.ofInjective g hinj).symm
    rw [hmap]
    exact TauCeti.le_socle hSimpleRange
  · have hrange_bot : LinearMap.range g = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ LinearMap.ker g := by rw [htop]; trivial
      exact hx
    rw [hmap, hrange_bot]
    exact bot_le

variable (R) in
/-- The right socle $S_r = \mathrm{Soc}(R_R)$ (`TauCeti.socle Rᵐᵒᵖ R`) viewed as a two-sided ideal
`Ideal R` (`main.tex:76, 101-103`). -/
def rightSocleIdeal : Ideal R where
  carrier := (TauCeti.socle Rᵐᵒᵖ R : Set R)
  add_mem' ha hb := (TauCeti.socle Rᵐᵒᵖ R).add_mem ha hb
  zero_mem' := (TauCeti.socle Rᵐᵒᵖ R).zero_mem
  smul_mem' r x hx := map_mulLeft_le_socle r ⟨x, hx, rfl⟩

variable (R) in
/-- Definitional carrier equality for `rightSocleIdeal`. -/
@[simp]
theorem coe_rightSocleIdeal :
    (rightSocleIdeal R : Set R) = (TauCeti.socle Rᵐᵒᵖ R : Set R) := by
  rfl

/-- Membership in `rightSocleIdeal R` coincides with membership in `TauCeti.socle Rᵐᵒᵖ R`. -/
@[simp]
theorem mem_rightSocleIdeal_iff {x : R} :
    x ∈ rightSocleIdeal R ↔ x ∈ TauCeti.socle Rᵐᵒᵖ R := by
  rfl

/-- The right socle ideal $S_r$ is a two-sided ideal of $R$. -/
instance instIsTwoSidedRightSocleIdeal : (rightSocleIdeal R).IsTwoSided :=
  ⟨fun {_} r hx ↦ (TauCeti.socle Rᵐᵒᵖ R).smul_mem (op r) hx⟩

/-- A maximal right ideal `M : Submodule Rᵐᵒᵖ R` is essential in `R_R` if and only if it contains
the right socle `TauCeti.socle Rᵐᵒᵖ R`. -/
theorem isEssential_of_isCoatom_iff_socle_le {M : Submodule Rᵐᵒᵖ R} (hM : IsCoatom M) :
    TauCeti.IsEssential M ↔ TauCeti.socle Rᵐᵒᵖ R ≤ M := by
  refine ⟨fun hE ↦ TauCeti.socle_le fun K hK ↦ ?_, fun hs ↦ ?_⟩
  · exact TauCeti.IsEssential.atom_le hE (isSimpleModule_iff_isAtom.mp hK)
  · rw [TauCeti.isEssential_iff]
    intro K hMK
    by_contra hK0
    have hK_not_le : ¬ K ≤ M := fun hle ↦ hK0 (by rw [← inf_eq_right.mpr hle, hMK])
    have hsup : M ⊔ K = ⊤ :=
      hM.2 (M ⊔ K) (lt_of_le_of_ne le_sup_left fun h ↦ hK_not_le (h ▸ le_sup_right))
    have hCompl : IsCompl M K := ⟨disjoint_iff.mpr hMK, codisjoint_iff.mpr hsup⟩
    have : IsSimpleModule Rᵐᵒᵖ (R ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM
    have hSimpleK : IsSimpleModule Rᵐᵒᵖ K :=
      IsSimpleModule.congr (Submodule.quotientEquivOfIsCompl M K hCompl).symm
    exact hK_not_le ((TauCeti.le_socle hSimpleK).trans hs)

/-! ### 3. The five characterizations of $\delta(R)$ (Theorem 2.1) and Remark 2.2 -/

variable (R) in
/-- Set $R_1$ of Theorem 2.1 (`main.tex:89`): the intersection of all essential maximal right
ideals of $R$. -/
def zhouSetR1 : Set R :=
  {x : R | ∀ M : Submodule Rᵐᵒᵖ R, IsCoatom M → TauCeti.IsEssential M → x ∈ M}

/-- Membership in `zhouSetR1 R`. -/
@[simp]
theorem mem_zhouSetR1_iff {x : R} :
    x ∈ zhouSetR1 R ↔ ∀ M : Submodule Rᵐᵒᵖ R, IsCoatom M → TauCeti.IsEssential M → x ∈ M := by
  rfl

variable (R) in
/-- Set $R_2$ of Theorem 2.1 (`main.tex:90`): the carrier of `moduleZhouRadical Rᵐᵒᵖ R` (which is
proved below to be the unique largest $\delta$-small right ideal of $R$). -/
def zhouSetR2 : Set R :=
  (moduleZhouRadical Rᵐᵒᵖ R : Set R)

/-- Membership in `zhouSetR2 R`. -/
@[simp]
theorem mem_zhouSetR2_iff {x : R} :
    x ∈ zhouSetR2 R ↔ x ∈ moduleZhouRadical Rᵐᵒᵖ R := by
  rfl

variable (R) in
/-- Set $R_3$ of Theorem 2.1 (`main.tex:91`):
$\{x \in R : xR + K_R = R \implies K_R \text{ is a direct summand of } R_R\}$. -/
def zhouSetR3 : Set R :=
  {x : R | ∀ K : Submodule Rᵐᵒᵖ R,
    Submodule.span Rᵐᵒᵖ ({x} : Set R) ⊔ K = ⊤ → ∃ Y : Submodule Rᵐᵒᵖ R, IsCompl K Y}

/-- Membership in `zhouSetR3 R`. -/
@[simp]
theorem mem_zhouSetR3_iff {x : R} :
    x ∈ zhouSetR3 R ↔ ∀ K : Submodule Rᵐᵒᵖ R,
      Submodule.span Rᵐᵒᵖ ({x} : Set R) ⊔ K = ⊤ → ∃ Y : Submodule Rᵐᵒᵖ R, IsCompl K Y := by
  rfl

variable (R) in
/-- Set $R_4$ of Theorem 2.1 (`main.tex:92`): the intersection of all two-sided ideals $P$ of $R$
such that $R/P$ has a faithful singular simple right module (i.e., $P$ is the annihilator in $R$
of a singular simple right $R$-module $R \⧸ M$). -/
def zhouSetR4 : Set R :=
  {x : R | ∀ P : Ideal R,
    (∃ M : Submodule Rᵐᵒᵖ R,
      IsSimpleModule Rᵐᵒᵖ (R ⧸ M) ∧ Module.IsSingular Rᵐᵒᵖ (R ⧸ M) ∧
        (P : Set R) = {r : R | ∀ q : R ⧸ M, op r • q = 0}) → x ∈ P}

/-- Membership in `zhouSetR4 R`. -/
@[simp]
theorem mem_zhouSetR4_iff {x : R} :
    x ∈ zhouSetR4 R ↔
      ∀ P : Ideal R,
        (∃ M : Submodule Rᵐᵒᵖ R,
          IsSimpleModule Rᵐᵒᵖ (R ⧸ M) ∧ Module.IsSingular Rᵐᵒᵖ (R ⧸ M) ∧
            (P : Set R) = {r : R | ∀ q : R ⧸ M, op r • q = 0}) → x ∈ P := by
  rfl

variable (R) in
/-- Set $R_5$ of Theorem 2.1 (`main.tex:93-94`):
$\{x \in R : \forall y \in R, \exists Y \le R_R \text{ semisimple}, (1 + xy)R \oplus Y = R_R\}$. -/
def zhouSetR5 : Set R :=
  {x : R | ∀ y : R, ∃ Y : Submodule Rᵐᵒᵖ R,
    IsSemisimpleModule Rᵐᵒᵖ Y ∧
      IsCompl (Submodule.span Rᵐᵒᵖ ({1 + x * y} : Set R)) Y}

/-- Membership in `zhouSetR5 R`. -/
@[simp]
theorem mem_zhouSetR5_iff {x : R} :
    x ∈ zhouSetR5 R ↔ ∀ y : R, ∃ Y : Submodule Rᵐᵒᵖ R,
      IsSemisimpleModule Rᵐᵒᵖ Y ∧
        IsCompl (Submodule.span Rᵐᵒᵖ ({1 + x * y} : Set R)) Y := by
  rfl

/-- An element `x : R` lies in `zhouSetR1 R` if and only if its residue class modulo the right
socle `rightSocleIdeal R` lies in `Ring.jacobson (R ⧸ rightSocleIdeal R)`. -/
theorem mem_zhouSetR1_iff_mk_mem_jacobson_quotient_rightSocleIdeal {x : R} :
    x ∈ zhouSetR1 R ↔
      Ideal.Quotient.mk (rightSocleIdeal R) x ∈ Ring.jacobson (R ⧸ rightSocleIdeal R) := by
  rw [mem_zhouSetR1_iff, Ring.mem_jacobson_iff_forall_isCoatom_rightIdeal]
  let π : R →+* R ⧸ rightSocleIdeal R := Ideal.Quotient.mk (rightSocleIdeal R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : RingHomSurjective (RingHom.op π) :=
    ⟨fun y ↦ by obtain ⟨a, ha⟩ := hπ y.unop; exact ⟨op a, unop_injective ha⟩⟩
  let f : R →ₛₗ[RingHom.op π] (R ⧸ rightSocleIdeal R) :=
    { toFun := π
      map_add' := π.map_add
      map_smul' := fun r a ↦ by
        change π (a * unop r) = π a * unop (RingHom.op π r)
        exact π.map_mul a (unop r) }
  have hf_surj : Function.Surjective f := hπ
  have hker : LinearMap.ker f = TauCeti.socle Rᵐᵒᵖ R := by
    ext a
    change Ideal.Quotient.mk (rightSocleIdeal R) a = 0 ↔ a ∈ TauCeti.socle Rᵐᵒᵖ R
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_rightSocleIdeal_iff]
  have hcomap_map : ∀ {K : Submodule Rᵐᵒᵖ R}, LinearMap.ker f ≤ K → (K.map f).comap f = K :=
    fun {K} hle ↦ (Submodule.comap_map_eq f K).trans (sup_eq_left.mpr hle)
  refine ⟨fun h M hM ↦ ?_, fun h M hM hE ↦ ?_⟩
  · have hMc : IsCoatom (M.comap f) := by
      refine ⟨fun htop ↦ hM.1 (Submodule.map_comap_eq_of_surjective hf_surj M ▸
          by simp [htop, LinearMap.range_eq_top.mpr hf_surj]),
        fun K hMK ↦ ?_⟩
      have hle : LinearMap.ker f ≤ K :=
        (LinearMap.ker_le_comap f).trans hMK.le
      have hlt : M < K.map f := by
        rw [← Submodule.map_comap_eq_of_surjective hf_surj M]
        refine lt_of_le_of_ne (Submodule.map_mono hMK.le) fun heq ↦ hMK.ne ?_
        have := congrArg (Submodule.comap f) heq
        rwa [hcomap_map hle, hcomap_map (LinearMap.ker_le_comap f)] at this
      have hmap_top : K.map f = ⊤ := hM.2 (K.map f) hlt
      have := congrArg (Submodule.comap f) hmap_top
      rwa [hcomap_map hle, Submodule.comap_top] at this
    have hEs : TauCeti.IsEssential (M.comap f) := by
      rw [isEssential_of_isCoatom_iff_socle_le hMc, ← hker]
      exact LinearMap.ker_le_comap f
    exact h (M.comap f) hMc hEs
  · have hle : LinearMap.ker f ≤ M := by
      rw [hker]
      exact (isEssential_of_isCoatom_iff_socle_le hM).mp hE
    have hMc : IsCoatom (M.map f) := by
      refine ⟨fun htop ↦ hM.1 ?_, fun K hMK ↦ ?_⟩
      · have := congrArg (Submodule.comap f) htop
        rwa [hcomap_map hle, Submodule.comap_top] at this
      · have hlt : M < K.comap f := by
          refine lt_of_le_of_ne ?_ fun heq ↦ hMK.ne ?_
          · rw [← hcomap_map hle]
            exact Submodule.comap_mono hMK.le
          · rw [← Submodule.map_comap_eq_of_surjective hf_surj K, ← heq]
        have hcomap_top : K.comap f = ⊤ := hM.2 (K.comap f) hlt
        rw [← Submodule.map_comap_eq_of_surjective hf_surj K, hcomap_top,
          Submodule.map_top, LinearMap.range_eq_top.mpr hf_surj]
    have hx : f x ∈ M.map f := h (M.map f) hMc
    have hx' : x ∈ (M.map f).comap f := hx
    rwa [hcomap_map hle] at hx'

private theorem zhouSetR1_subset_zhouSetR5 : zhouSetR1 R ⊆ zhouSetR5 R := by
  intro x hx
  rw [mem_zhouSetR5_iff]
  intro y
  rw [mem_zhouSetR1_iff_mk_mem_jacobson_quotient_rightSocleIdeal] at hx
  have hu : IsUnit (1 + Ideal.Quotient.mk (rightSocleIdeal R) x *
      Ideal.Quotient.mk (rightSocleIdeal R) y) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hx _
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (rightSocleIdeal R)), ← map_add] at hu
  obtain ⟨u, hu_eq⟩ := hu
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ rightSocleIdeal R)
  have h1 : Ideal.Quotient.mk (rightSocleIdeal R) ((1 + x * y) * z) = 1 := by
    rw [map_mul, ← hu_eq, hz, Units.mul_inv]
  have hmem : 1 - (1 + x * y) * z ∈ TauCeti.socle Rᵐᵒᵖ R := by
    rw [← mem_rightSocleIdeal_iff, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1,
      sub_self]
  let A : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ ({1 + x * y} : Set R)
  let S : Submodule Rᵐᵒᵖ R := TauCeti.socle Rᵐᵒᵖ R
  have hAS : A ⊔ S = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    have h1_mem : (1 : R) ∈ A ⊔ S := by
      have ha : (1 + x * y) * z ∈ A := by
        change op z • (1 + x * y) ∈ A
        exact Submodule.smul_mem A (op z) (Submodule.subset_span (Set.mem_singleton _))
      have hsum : (1 + x * y) * z + (1 - (1 + x * y) * z) = 1 := add_sub_cancel _ _
      exact hsum ▸ Submodule.add_mem_sup ha hmem
    simpa using (A ⊔ S).smul_mem (op r) h1_mem
  obtain ⟨Y₀, hY₀⟩ := ComplementedLattice.exists_isCompl (A.comap S.subtype)
  refine ⟨Y₀.map S.subtype, ?_, ?_⟩
  · rw [← TauCeti.le_socle_iff_isSemisimpleModule]
    exact Submodule.map_subtype_le S Y₀
  · refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [Submodule.eq_bot_iff]
      rintro a ⟨haA, ⟨s, hsY, rfl⟩⟩
      have hsA : s ∈ A.comap S.subtype := haA
      have hbot : A.comap S.subtype ⊓ Y₀ = ⊥ := disjoint_iff.mp hY₀.1
      have hs0 : s = 0 := by
        have : s ∈ (⊥ : Submodule Rᵐᵒᵖ S) := hbot ▸ ⟨hsA, hsY⟩
        simpa using this
      simp [hs0]
    · rw [← hAS]
      refine le_antisymm
        (sup_le le_sup_left ((Submodule.map_subtype_le S Y₀).trans le_sup_right))
        (sup_le le_sup_left fun s hs ↦ ?_)
      have htop : (⟨s, hs⟩ : S) ∈ A.comap S.subtype ⊔ Y₀ := by
        rw [codisjoint_iff.mp hY₀.2]
        trivial
      rw [Submodule.mem_sup] at htop
      rcases htop with ⟨a, ha, b, hb, hab⟩
      have hab' : (a : R) + (b : R) = s := congrArg Subtype.val hab
      rw [← hab']
      exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩

private theorem zhouSetR5_subset_zhouSetR3 : zhouSetR5 R ⊆ zhouSetR3 R := by
  intro x hx
  rw [mem_zhouSetR3_iff]
  intro K hK
  have h1 : (1 : R) ∈ Submodule.span Rᵐᵒᵖ ({x} : Set R) ⊔ K := by
    rw [hK]
    trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨a, ha, k, hk, hak⟩
  rw [Submodule.mem_span_singleton] at ha
  rcases ha with ⟨⟨y⟩, rfl⟩
  change x * y + k = 1 at hak
  have hk_eq : k = 1 + x * (-y) := by
    calc k = 1 - x * y := eq_sub_of_add_eq' hak
    _ = 1 + x * (-y) := by rw [mul_neg, sub_eq_add_neg]
  obtain ⟨Y, hY_semi, hY_compl⟩ := hx (-y)
  have hA_le_K : Submodule.span Rᵐᵒᵖ ({1 + x * (-y)} : Set R) ≤ K := by
    rw [Submodule.span_singleton_le_iff_mem, ← hk_eq]
    exact hk
  have hKY_top : K ⊔ Y = ⊤ :=
    top_unique (codisjoint_iff.mp hY_compl.2 ▸ sup_le_sup_right hA_le_K Y)
  have : IsSemisimpleModule Rᵐᵒᵖ Y := hY_semi
  obtain ⟨Y₀, hY₀⟩ := ComplementedLattice.exists_isCompl (K.comap Y.subtype)
  refine ⟨Y₀.map Y.subtype, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.eq_bot_iff]
    rintro a ⟨haK, ⟨s, hsY, rfl⟩⟩
    have hsK : s ∈ K.comap Y.subtype := haK
    have hbot : K.comap Y.subtype ⊓ Y₀ = ⊥ := disjoint_iff.mp hY₀.1
    have hs0 : s = 0 := by
      have : s ∈ (⊥ : Submodule Rᵐᵒᵖ Y) := hbot ▸ ⟨hsK, hsY⟩
      simpa using this
    simp [hs0]
  · rw [← hKY_top]
    refine le_antisymm
      (sup_le le_sup_left ((Submodule.map_subtype_le Y Y₀).trans le_sup_right))
      (sup_le le_sup_left fun s hs ↦ ?_)
    have htop : (⟨s, hs⟩ : Y) ∈ K.comap Y.subtype ⊔ Y₀ := by
      rw [codisjoint_iff.mp hY₀.2]
      trivial
    rw [Submodule.mem_sup] at htop
    rcases htop with ⟨a, ha, b, hb, hab⟩
    have hab' : (a : R) + (b : R) = s := congrArg Subtype.val hab
    rw [← hab']
    exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩

private theorem isDeltaSmall_of_subset_zhouSetR3 {N : Submodule Rᵐᵒᵖ R}
    (hN : (N : Set R) ⊆ zhouSetR3 R) : IsDeltaSmall N := by
  intro L hNL hSing
  have hEss : TauCeti.IsEssential L :=
    (isSingular_quotient_iff_isEssential L).mp hSing
  have h1 : (1 : R) ∈ N ⊔ L := by
    rw [hNL]
    trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨x, hx, l, hl, hxl⟩
  have hxL_top : Submodule.span Rᵐᵒᵖ ({x} : Set R) ⊔ L = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    have h1_mem : (1 : R) ∈ Submodule.span Rᵐᵒᵖ ({x} : Set R) ⊔ L :=
      hxl ▸ Submodule.add_mem_sup (Submodule.subset_span (Set.mem_singleton x)) hl
    simpa using (Submodule.span Rᵐᵒᵖ ({x} : Set R) ⊔ L).smul_mem (op r) h1_mem
  obtain ⟨Y, hY⟩ := hN hx L hxL_top
  have hY0 : Y = ⊥ := TauCeti.isEssential_iff.mp hEss Y (disjoint_iff.mp hY.1)
  have htop := codisjoint_iff.mp hY.2
  rwa [hY0, sup_bot_eq] at htop

private theorem zhouSetR2_subset_zhouSetR1 : zhouSetR2 R ⊆ zhouSetR1 R := by
  intro x hx
  rw [mem_zhouSetR1_iff]
  intro M hM hE
  have hle : moduleZhouRadical Rᵐᵒᵖ R ≤ M := by
    rw [moduleZhouRadical, sSup_le_iff]
    intro N hN
    by_contra hNM
    have htop : N ⊔ M = ⊤ :=
      hM.2 (N ⊔ M) (lt_of_le_of_ne le_sup_right fun h ↦ hNM (h ▸ le_sup_left))
    have hSing : Module.IsSingular Rᵐᵒᵖ (R ⧸ M) :=
      (isSingular_quotient_iff_isEssential M).mpr hE
    exact hM.1 (hN M htop hSing)
  exact hle hx

/-- The right ideal `moduleZhouRadical Rᵐᵒᵖ R` is itself $\delta$-small in `R_R`, hence is the
unique largest $\delta$-small right ideal of `R` (Theorem 2.1(2), `main.tex:90`). -/
theorem isDeltaSmall_moduleZhouRadical : IsDeltaSmall (moduleZhouRadical Rᵐᵒᵖ R) :=
  isDeltaSmall_of_subset_zhouSetR3
    (zhouSetR2_subset_zhouSetR1.trans
      (zhouSetR1_subset_zhouSetR5.trans zhouSetR5_subset_zhouSetR3))

private theorem zhouSetR3_subset_zhouSetR1 : zhouSetR3 R ⊆ zhouSetR1 R := by
  intro x hx
  rw [mem_zhouSetR1_iff]
  intro M hM hE
  by_contra hxM
  have htop : Submodule.span Rᵐᵒᵖ ({x} : Set R) ⊔ M = ⊤ := by
    refine hM.2 _ (lt_of_le_of_ne le_sup_right fun h ↦ hxM ?_)
    rw [← Submodule.span_singleton_le_iff_mem]
    exact h ▸ le_sup_left
  obtain ⟨Y, hY⟩ := hx M htop
  have hY0 : Y = ⊥ := TauCeti.isEssential_iff.mp hE Y (disjoint_iff.mp hY.1)
  have hM_top := codisjoint_iff.mp hY.2
  rw [hY0, sup_bot_eq] at hM_top
  exact hM.1 hM_top

private theorem zhouSetR1_eq_zhouSetR2 : zhouSetR1 R = zhouSetR2 R := by
  refine Set.Subset.antisymm ?_ zhouSetR2_subset_zhouSetR1
  let I : Ideal R :=
    (Ring.jacobson (R ⧸ rightSocleIdeal R)).comap (Ideal.Quotient.mk (rightSocleIdeal R))
  have hI2 : I.IsTwoSided :=
    ⟨fun {_} b ha ↦ Ideal.mem_comap.mpr <| by
      rw [map_mul]
      exact Ideal.mul_mem_right _ _ ha⟩
  let N : Submodule Rᵐᵒᵖ R :=
    { carrier := (I : Set R)
      add_mem' := I.add_mem
      zero_mem' := I.zero_mem
      smul_mem' := fun r _ hx ↦ hI2.mul_mem_of_left (unop r) hx }
  have hN_eq : (N : Set R) = zhouSetR1 R := by
    ext x
    exact mem_zhouSetR1_iff_mk_mem_jacobson_quotient_rightSocleIdeal.symm
  have hN_small : IsDeltaSmall N :=
    isDeltaSmall_of_subset_zhouSetR3
      (hN_eq.subset.trans (zhouSetR1_subset_zhouSetR5.trans zhouSetR5_subset_zhouSetR3))
  rw [← hN_eq]
  exact le_moduleZhouRadical_of_isDeltaSmall hN_small

variable (R) in
/-- The *Zhou radical* $\delta(R)$ of an associative ring $R$ with identity, bundled as a
two-sided ideal `Ideal R` (`main.tex:59-61, 86-108`). -/
def zhouRadical : Ideal R :=
  (Ring.jacobson (R ⧸ rightSocleIdeal R)).comap (Ideal.Quotient.mk (rightSocleIdeal R))

/-- The Zhou radical $\delta(R)$ is a two-sided ideal of $R$. -/
instance instIsTwoSidedZhouRadical : (zhouRadical R).IsTwoSided :=
  ⟨fun {_} b ha ↦ Ideal.mem_comap.mpr <| by
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ ha⟩

variable (R) in
/-- The Zhou radical $\delta(R)$ bundled as a `TwoSidedIdeal R`. -/
def zhouRadicalTwoSided : TwoSidedIdeal R :=
  (zhouRadical R).toTwoSided

variable (R) in
/-- Definitional unfolding of `zhouRadical`. -/
theorem zhouRadical_def :
    zhouRadical R =
      (Ring.jacobson (R ⧸ rightSocleIdeal R)).comap (Ideal.Quotient.mk (rightSocleIdeal R)) := by
  rfl

/-- Membership in `zhouRadical R` in terms of `Ring.jacobson (R ⧸ rightSocleIdeal R)`
(Remark 2.2(1), `main.tex:101-103`). -/
theorem mem_zhouRadical_iff_mk_mem_jacobson_quotient_rightSocleIdeal {x : R} :
    x ∈ zhouRadical R ↔
      Ideal.Quotient.mk (rightSocleIdeal R) x ∈ Ring.jacobson (R ⧸ rightSocleIdeal R) := by
  rfl

/-- Membership in `zhouRadicalTwoSided R` coincides with membership in `zhouRadical R`. -/
@[simp]
theorem mem_zhouRadicalTwoSided_iff {x : R} :
    x ∈ zhouRadicalTwoSided R ↔ x ∈ zhouRadical R := by
  simp [zhouRadicalTwoSided]

variable (R) in
/-- Theorem 2.1(1) (`main.tex:89`, Zhou [Theorem 1.6(1)]): $R_1 = \delta(R)$. -/
theorem zhouSetR1_eq_zhouRadical :
    zhouSetR1 R = (zhouRadical R : Set R) := by
  ext x
  exact mem_zhouSetR1_iff_mk_mem_jacobson_quotient_rightSocleIdeal

variable (R) in
/-- Theorem 2.1(2) (`main.tex:90`, Zhou [Theorem 1.6(2)]): $R_2 = \delta(R)$. -/
theorem zhouSetR2_eq_zhouRadical :
    zhouSetR2 R = (zhouRadical R : Set R) :=
  zhouSetR1_eq_zhouSetR2.symm.trans (zhouSetR1_eq_zhouRadical R)

variable (R) in
/-- The underlying set of `moduleZhouRadical Rᵐᵒᵖ R` coincides with `(zhouRadical R : Set R)`. -/
@[simp]
theorem coe_moduleZhouRadical_eq_zhouRadical :
    (moduleZhouRadical Rᵐᵒᵖ R : Set R) = (zhouRadical R : Set R) :=
  zhouSetR2_eq_zhouRadical R

/-- Membership in `moduleZhouRadical Rᵐᵒᵖ R` coincides with membership in `zhouRadical R`. -/
@[simp]
theorem mem_moduleZhouRadical_iff {x : R} :
    x ∈ moduleZhouRadical Rᵐᵒᵖ R ↔ x ∈ zhouRadical R :=
  Set.ext_iff.mp (coe_moduleZhouRadical_eq_zhouRadical R) x

variable (R) in
/-- Theorem 2.1(3) (`main.tex:91`, Zhou [Theorem 1.6(3)]): $R_3 = \delta(R)$. -/
theorem zhouSetR3_eq_zhouRadical :
    zhouSetR3 R = (zhouRadical R : Set R) := by
  rw [← zhouSetR1_eq_zhouRadical]
  exact Set.Subset.antisymm zhouSetR3_subset_zhouSetR1
    (zhouSetR1_subset_zhouSetR5.trans zhouSetR5_subset_zhouSetR3)

/-- Elementwise $R_3$ characterization of `zhouRadical R` (Theorem 2.1(3), `main.tex:91`). -/
theorem mem_zhouRadical_iff_forall_sup_eq_top_isCompl {x : R} :
    x ∈ zhouRadical R ↔ ∀ K : Submodule Rᵐᵒᵖ R,
      Submodule.span Rᵐᵒᵖ ({x} : Set R) ⊔ K = ⊤ → ∃ Y : Submodule Rᵐᵒᵖ R, IsCompl K Y := by
  change x ∈ (zhouRadical R : Set R) ↔ _
  rw [← zhouSetR3_eq_zhouRadical, mem_zhouSetR3_iff]

/-- Elementwise $R_1$ characterization of `zhouRadical R` (Theorem 2.1(1), `main.tex:89`). -/
theorem mem_zhouRadical_iff_forall_isCoatom_isEssential {x : R} :
    x ∈ zhouRadical R ↔
      ∀ M : Submodule Rᵐᵒᵖ R, IsCoatom M → TauCeti.IsEssential M → x ∈ M := by
  change x ∈ (zhouRadical R : Set R) ↔ _
  rw [← zhouSetR1_eq_zhouRadical, mem_zhouSetR1_iff]

variable (R) in
/-- Theorem 2.1(4) (`main.tex:92`, Zhou [Theorem 1.6(4)]): $R_4 = \delta(R)$. -/
theorem zhouSetR4_eq_zhouRadical :
    zhouSetR4 R = (zhouRadical R : Set R) := by
  rw [← zhouSetR1_eq_zhouRadical]
  ext x
  rw [mem_zhouSetR4_iff, mem_zhouSetR1_iff]
  refine ⟨fun h M hM hE ↦ ?_, fun h P ⟨M, hSimple, hSing, hP⟩ ↦ ?_⟩
  · let P : Ideal R :=
      { carrier := {r : R | ∀ q : R ⧸ M, op r • q = 0}
        add_mem' := fun ha hb q ↦ by rw [op_add, add_smul, ha q, hb q, add_zero]
        zero_mem' := fun q ↦ by rw [op_zero, zero_smul]
        smul_mem' := fun c a ha q ↦ by
          change op (c * a) • q = 0
          rw [op_mul, mul_smul, ha] }
    have hxP : x ∈ P := h P ⟨M, isSimpleModule_iff_isCoatom.mpr hM,
      (isSingular_quotient_iff_isEssential M).mpr hE, rfl⟩
    have hx1 : op x • (Submodule.Quotient.mk 1 : R ⧸ M) = 0 := hxP (Submodule.Quotient.mk 1)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx1
    simpa using hx1
  · have hM : IsCoatom M := isSimpleModule_iff_isCoatom.mp hSimple
    have hE : TauCeti.IsEssential M := (isSingular_quotient_iff_isEssential M).mp hSing
    have hxR1 : x ∈ zhouRadical R := (zhouSetR1_eq_zhouRadical R).subset h
    change x ∈ (P : Set R)
    rw [hP]
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective M q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have hyx : y * x ∈ zhouRadical R := (zhouRadical R).mul_mem_left y hxR1
    exact (zhouSetR1_eq_zhouRadical R).symm.subset hyx M hM hE

variable (R) in
/-- Theorem 2.1(5) (`main.tex:93-94`, Zhou [Theorem 1.6(5)]): $R_5 = \delta(R)$. -/
theorem zhouSetR5_eq_zhouRadical :
    zhouSetR5 R = (zhouRadical R : Set R) := by
  rw [← zhouSetR1_eq_zhouRadical]
  exact Set.Subset.antisymm
    (zhouSetR5_subset_zhouSetR3.trans zhouSetR3_subset_zhouSetR1)
    zhouSetR1_subset_zhouSetR5

end Papers.arxiv_2405_08942
