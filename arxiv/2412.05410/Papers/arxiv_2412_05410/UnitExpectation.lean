/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam H. Fuller, Pradyut Karmakar, "Fourier
   coefficients and rapid decay in reduced groupoid C*-algebras", arXiv:2412.05410,
   https://arxiv.org/abs/2412.05410, DOI: https://doi.org/10.1090/proc/17429. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05410.FourierSupport

import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization

/-!
# Conditional Expectations and the Unit-Space Invariant Exact Sequence

Formalization of the unit-space faithful conditional expectation
$E \colon C_r^*(\Sigma; G) \to C_0(G^{(0)})$ and the exact bottom row
$C_0(U) \to C_0(G^{(0)}) \to C_0(F)$ of the invariant subgroupoid diagram (`main.tex:405-420`)
of Fuller--Karmakar (`arXiv:2412.05410v1`), under standard Lean axioms:

1. **Conditional expectation (`unitRestriction`)**:
   contractive, $*$-preserving, positive, faithful linear map evaluating Fourier coefficients along
   the unit space $G^{(0)} \hookrightarrow G$, with
   $E(a^* a)(x) = \sum_{\gamma \in G_x} |j(a)(\gamma)|^2$.
2. **Unit-space open inclusion and closed restriction (`unitOpenInclusion`, `unitClosedRestrict`)**:
   isometric inclusion $C_0(U) \hookrightarrow C_0(G^{(0)})$ and surjective restriction
   $C_0(G^{(0)}) \twoheadrightarrow C_0(F)$ for $F = G^{(0)} \setminus U$, satisfying exactness
   $\mathrm{ker}(\theta) = \mathrm{im}(C_0(U) \to C_0(G^{(0)}))$.
-/

public section

open scoped Topology ComplexOrder ZeroAtInfty InnerProductSpace
open Filter CategoryTheory

namespace Papers.arxiv_2412_05410

open CStarAlgebra.EtaleGroupoid

section UnitConditionalExpectation

variable {G : Type*} [Groupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

private lemma isClosed_eq_of_denseRange_ue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f g : X → Y} (hf : Continuous f) (hg : Continuous g) {ι : Type*} {d : ι → X}
    (hd : DenseRange d) (h : ∀ i, f (d i) = g (d i)) : ∀ x, f x = g x := fun x ↦
  (hd.closure_range ▸ closure_minimal (by rintro _ ⟨i, rfl⟩; exact h i)
    (isClosed_eq hf hg)) (Set.mem_univ x)

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma memℓp_two_iff_ue {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    (f : ∀ i, F i) : Memℓp f 2 ↔ Summable fun i ↦ ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma norm_sq_lp_eq_tsum_ue {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    (x : lp F 2) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Canonical unit-space conditional expectation `E : C_r^*(Σ; G) → C_0(G^{(0)})`,
evaluating the Fourier coefficient section along the unit space `G^{(0)} ↪ G`. -/
noncomputable def unitRestriction (E : Twist G) : ReducedGroupoidCStar E →L[ℂ] C₀(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦
        { toFun := fun x ↦ (LineFiber.unitFiberEquiv E x).symm (fourierCoeff a (gunit x))
          continuous_toFun := by
            let S : unitSpace G → E.carrier := fun γ ↦ E.unitEmbed 1 γ.1.left
            have hS : Continuous S := E.continuous_unitEmbed.comp
              (continuous_const.prodMk (continuous_source.comp continuous_subtype_val))
            have hproj : ∀ γ : unitSpace G, E.proj (S γ) = γ.1 := fun γ ↦
              (E.proj_unitEmbed 1 γ.1.left).trans (eq_gunit_left_of_mem_unitSpace γ.2).symm
            exact (((fourierCoeff a).continuous_toFun (unitSpace G) S
              isOpenBisection_unitSpace hS hproj).comp (unitHomeomorph G).continuous).congr
              fun _ ↦ rfl
          zero_at_infty' := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            simp_rw [(LineFiber.unitFiberEquiv E _).symm.norm_map]
            exact (fourierCoeff a).tendsto_norm_cocompact.comp
              (isClosedEmbedding_gunit (G := G)).tendsto_cocompact }
      map_add' := fun _ _ ↦ by ext; simp [map_add]
      map_smul' := fun _ _ ↦ by ext; simp [map_smul] }
    1 fun a ↦ (BoundedContinuousFunction.norm_le (by rw [one_mul]; exact norm_nonneg a)).mpr
      fun x ↦ by
        rw [one_mul]
        change ‖(LineFiber.unitFiberEquiv E x).symm (fourierCoeff a (gunit x))‖ ≤ ‖a‖
        rw [(LineFiber.unitFiberEquiv E x).symm.norm_map]
        exact (VanishingAtInfinitySection.norm_apply_le _ _).trans (norm_fourierCoeff_le a)

/-- Pointwise evaluation formula for `unitRestriction`. -/
@[simp] theorem unitRestriction_apply (E : Twist G) (a : ReducedGroupoidCStar E) (x : G) :
    unitRestriction E a x = (LineFiber.unitFiberEquiv E x).symm (fourierCoeff a (gunit x)) := by
  rfl

/-- Contractivity `‖E(a)‖ ≤ ‖a‖` of the unit-space conditional expectation. -/
theorem norm_unitRestriction_le (E : Twist G) (a : ReducedGroupoidCStar E) :
    ‖unitRestriction E a‖ ≤ ‖a‖ :=
  ((unitRestriction E).le_opNorm a).trans
    (mul_le_of_le_one_left (norm_nonneg a) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private lemma matrix_entry_fiberRepOfCStar (E : Twist G) (a : ReducedGroupoidCStar E)
    (x : G) (η₁ η₂ : SourceFiber G x) (v₁ : LineFiber E η₁.1) (v₂ : LineFiber E η₂.1) :
    ⟪fiberSingle E η₁ v₁, fiberRepOfCStar E x a (fiberSingle E η₂ v₂)⟫_ℂ =
      ⟪v₁, LineFiber.fiberCast (LineFiber.gmul_ginv_gmul_right (η₁.2.trans η₂.2.symm))
        (LineFiber.fiberMul (by simp)
          (fourierCoeff a (gmul η₁.1 (ginv η₂.1) (by rw [ginv_right, η₁.2, η₂.2]))) v₂)⟫_ℂ := by
  let γ₀ := gmul η₁.1 (ginv η₂.1) (by rw [ginv_right, η₁.2, η₂.2])
  let hc := LineFiber.gmul_ginv_gmul_right (η₁.2.trans η₂.2.symm)
  have hL : Continuous fun b : ReducedGroupoidCStar E ↦
      ⟪fiberSingle E η₁ v₁, fiberRepOfCStar E x b (fiberSingle E η₂ v₂)⟫_ℂ :=
    continuous_const.inner ((ContinuousLinearMap.apply ℂ (FiberL2 E x) _).continuous.comp
      (fiberRepOfCStar E x).continuous)
  let Rlin : ReducedGroupoidCStar E →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun b ↦
        ⟪v₁, LineFiber.fiberCast hc (LineFiber.fiberMul (by simp) (fourierCoeff b γ₀) v₂)⟫_ℂ
      map_add' := fun _ _ ↦ by simp [LineFiber.fiberMul_add_left, LineFiber.fiberCast_add]
      map_smul' := fun _ _ ↦ by simp [LineFiber.fiberMul_smul_left, LineFiber.fiberCast_smul] }
    (‖v₁‖ * ‖v₂‖) fun b ↦ calc
      ‖⟪v₁, LineFiber.fiberCast hc (LineFiber.fiberMul (by simp) (fourierCoeff b γ₀) v₂)⟫_ℂ‖
        ≤ ‖v₁‖ *
            ‖LineFiber.fiberCast hc (LineFiber.fiberMul (by simp) (fourierCoeff b γ₀) v₂)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖v₁‖ * (‖b‖ * ‖v₂‖) := by
          rw [LineFiber.norm_fiberCast, LineFiber.norm_fiberMul]; gcongr
          exact (VanishingAtInfinitySection.norm_apply_le _ _).trans (norm_fourierCoeff_le _)
      _ = (‖v₁‖ * ‖v₂‖) * ‖b‖ := by ring
  exact isClosed_eq_of_denseRange_ue hL Rlin.continuous
    (denseRange_toReducedGroupoidCStar E) (fun f ↦ by
      rw [fiberRepOfCStar_toReducedGroupoidCStar, inner_fiberRepCLM_single]
      change _ = ⟪v₁, LineFiber.fiberCast hc
        (LineFiber.fiberMul (by simp) (fourierCoeff (toReducedGroupoidCStar E f) γ₀) v₂)⟫_ℂ
      rw [fourierCoeff_toReducedGroupoidCStar]; rfl) a

private lemma unitRestriction_apply_eq_inner (E : Twist G) (a : ReducedGroupoidCStar E) (x : G) :
    unitRestriction E a x =
      ⟪fiberSingle E ⟨gunit x, gunit_left x⟩ (LineFiber.unitFiberEquiv E x 1),
        fiberRepOfCStar E x a
          (fiberSingle E ⟨gunit x, gunit_left x⟩ (LineFiber.unitFiberEquiv E x 1))⟫_ℂ := by
  let u₀ : SourceFiber G x := ⟨gunit x, gunit_left x⟩
  let σ₀ : E.Fiber (gunit x) := ⟨E.unitEmbed 1 x, E.proj_unitEmbed 1 x⟩
  change _ = ⟪fiberSingle E u₀ (LineFiber.mk 1 σ₀),
    fiberRepOfCStar E x a (fiberSingle E u₀ (LineFiber.mk 1 σ₀))⟫_ℂ
  rw [matrix_entry_fiberRepOfCStar]
  have harg : gmul u₀.1 (ginv u₀.1) (by rw [ginv_right, u₀.2]) = gunit x :=
    (gmul_congr rfl (ginv_gunit x) _ _).trans (gmul_gunit (gunit x) rfl)
  have hfc : fourierCoeff a (gmul u₀.1 (ginv u₀.1) (by rw [ginv_right, u₀.2])) =
      LineFiber.mk (unitRestriction E a x) ⟨σ₀.1, σ₀.2.trans harg.symm⟩ := by
    rw [← LineFiber.fiberCast_apply (fourierCoeff a).toFun harg.symm,
      ← (LineFiber.unitFiberEquiv E x).apply_symm_apply (fourierCoeff a (gunit x))]
    exact LineFiber.fiberCast_mk harg.symm _ σ₀
  rw [hfc, LineFiber.fiberMul_mk, LineFiber.fiberCast_mk, mul_one]
  have hσ : ∀ hmem, LineFiber.mk (unitRestriction E a x)
      ⟨E.mul σ₀.1 σ₀.1 (by simp [σ₀, E.proj_unitEmbed]), hmem⟩ =
      LineFiber.mk (unitRestriction E a x) σ₀ := fun _ ↦
    congrArg (LineFiber.mk _) (Subtype.ext (by simpa [σ₀] using E.unitEmbed_mul 1 1 x))
  rw [hσ _, LineFiber.inner_mk, star_one, one_mul]

/-- The unit-space conditional expectation `unitRestriction E` is $*$-preserving. -/
theorem unitRestriction_star (E : Twist G) (a : ReducedGroupoidCStar E) :
    unitRestriction E (star a) = star (unitRestriction E a) := by
  ext x
  rw [unitRestriction_apply_eq_inner, fiberRepOfCStar_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, ← unitRestriction_apply_eq_inner]
  rfl

private lemma fiberRepOfCStar_apply_fiberSingle_unit (E : Twist G)
    (a : ReducedGroupoidCStar E) (x : G) (γ : SourceFiber G x) :
    fiberRepOfCStar E x a
      (fiberSingle E ⟨gunit x, gunit_left x⟩ (LineFiber.unitFiberEquiv E x 1)) γ =
      fourierCoeff a γ.1 := by
  let u₀ : SourceFiber G x := ⟨gunit x, gunit_left x⟩
  let σ₀ : E.Fiber (gunit x) := ⟨E.unitEmbed 1 x, E.proj_unitEmbed 1 x⟩
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, sub_eq_zero]
  let w := fiberRepOfCStar E x a (fiberSingle E u₀ (LineFiber.unitFiberEquiv E x 1)) γ -
    fourierCoeff a γ.1
  change ⟪w, fiberRepOfCStar E x a (fiberSingle E u₀ (LineFiber.mk 1 σ₀)) γ⟫_ℂ = ⟪w, _⟫_ℂ
  rw [← inner_fiberSingle_left, matrix_entry_fiberRepOfCStar]
  have harg : gmul γ.1 (ginv u₀.1) (by rw [ginv_right, γ.2, u₀.2]) = γ.1 :=
    (gmul_congr rfl (ginv_gunit x) _ _).trans (gmul_gunit γ.1 γ.2)
  rw [← LineFiber.fiberCast_apply (fourierCoeff a).toFun harg.symm]
  induction fourierCoeff a γ.1 using LineFiber.ind with
  | h z τ =>
    rw [LineFiber.fiberCast_mk, LineFiber.fiberMul_mk, LineFiber.fiberCast_mk, mul_one]
    congr 2; apply Subtype.ext
    have hmul : ∀ (y : G) (hy : (E.proj τ.1).left = (E.proj (E.unitEmbed 1 y)).right),
        y = (E.proj τ.1).left → E.mul τ.1 (E.unitEmbed 1 y) hy = τ.1 := by
      rintro y hy rfl; exact E.mul_unitEmbed_one τ.1
    exact hmul x _ (γ.2.symm.trans (congrArg Quiver.Total.left τ.2.symm))

/-- Conditional expectation formula on `star a * a`: `E(a^* a)(x) = ∑_{γ ∈ G_x} |j(a)(γ)|^2`. -/
theorem unitRestriction_star_mul_self_apply (E : Twist G) (a : ReducedGroupoidCStar E) (x : G) :
    Summable (fun γ : SourceFiber G x ↦ ‖fourierCoeff a γ.1‖ ^ 2) ∧
      unitRestriction E (star a * a) x =
        ((∑' γ : SourceFiber G x, ‖fourierCoeff a γ.1‖ ^ 2 : ℝ) : ℂ) := by
  let ξ := fiberRepOfCStar E x a
    (fiberSingle E ⟨gunit x, gunit_left x⟩ (LineFiber.unitFiberEquiv E x 1))
  have hξ_eq : ∀ γ : SourceFiber G x, ‖ξ γ‖ ^ 2 = ‖fourierCoeff a γ.1‖ ^ 2 := fun γ ↦ by
    rw [fiberRepOfCStar_apply_fiberSingle_unit]
  refine ⟨((memℓp_two_iff_ue ξ).mp (lp.memℓp ξ)).congr fun γ ↦ by simp [hξ_eq γ], ?_⟩
  rw [unitRestriction_apply_eq_inner, fiberRepOfCStar_mul, fiberRepOfCStar_star,
    mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow ‖ξ‖ 2).symm.trans (congrArg Complex.ofReal
    ((norm_sq_lp_eq_tsum_ue ξ).trans (tsum_congr hξ_eq)))

private lemma exists_star_mul_self_of_nonneg (E : Twist G) {a : ReducedGroupoidCStar E}
    (ha : 0 ≤ a) : ∃ b : ReducedGroupoidCStar E, star b * b = a :=
  ⟨cfcₙ Real.sqrt a, by
    rw [(cfcₙ_predicate Real.sqrt a).star_eq,
      ← cfcₙ_mul (f := Real.sqrt) (g := Real.sqrt) (a := a)]
    exact (cfcₙ_congr fun x hx ↦
      Real.mul_self_sqrt (quasispectrum_nonneg_of_nonneg a ha x hx)).trans (cfcₙ_id ℝ a)⟩

/-- Positivity of `unitRestriction E`: if `0 ≤ a` in `C_r^*(Σ; G)`, then `0 ≤ E(a)(x)`. -/
theorem unitRestriction_nonneg (E : Twist G) {a : ReducedGroupoidCStar E} (ha : 0 ≤ a) (x : G) :
    0 ≤ unitRestriction E a x := by
  obtain ⟨b, rfl⟩ := exists_star_mul_self_of_nonneg E ha
  rw [(unitRestriction_star_mul_self_apply E b x).2]
  exact Complex.zero_le_real.mpr (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- Faithfulness of `unitRestriction E` on elements `star a * a`: `E(a^* a) = 0 ↔ a = 0`. -/
theorem unitRestriction_star_mul_self_eq_zero_iff (E : Twist G) (a : ReducedGroupoidCStar E) :
    unitRestriction E (star a * a) = 0 ↔ a = 0 := by
  refine ⟨fun h0 ↦ fourierCoeff_injective (VanishingAtInfinitySection.ext fun γ ↦ ?_),
    fun h ↦ by subst h; simp⟩
  have ⟨hsum, heq⟩ := unitRestriction_star_mul_self_apply E a γ.left
  have hz : unitRestriction E (star a * a) γ.left = 0 := by rw [h0]; rfl
  rw [hz, eq_comm, Complex.ofReal_eq_zero] at heq
  have hle := hsum.le_tsum ⟨γ, rfl⟩ fun _ _ ↦ sq_nonneg _
  have hγ : ‖fourierCoeff a γ‖ ^ 2 = 0 := by linarith [sq_nonneg ‖fourierCoeff a γ‖]
  simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hγ)

/-- Faithfulness of `unitRestriction E` on elements `a * star a`: `E(a a^*) = 0 ↔ a = 0`. -/
theorem unitRestriction_mul_star_self_eq_zero_iff (E : Twist G) (a : ReducedGroupoidCStar E) :
    unitRestriction E (a * star a) = 0 ↔ a = 0 := by
  simpa using unitRestriction_star_mul_self_eq_zero_iff E (star a)

/-- Faithfulness of `unitRestriction E` on the positive cone: for `0 ≤ a`, `E(a) = 0 ↔ a = 0`. -/
theorem unitRestriction_eq_zero_iff_of_nonneg (E : Twist G) {a : ReducedGroupoidCStar E}
    (ha : 0 ≤ a) : unitRestriction E a = 0 ↔ a = 0 := by
  obtain ⟨b, rfl⟩ := exists_star_mul_self_of_nonneg E ha
  rw [unitRestriction_star_mul_self_eq_zero_iff]
  exact ⟨fun h ↦ by simp [h], fun h ↦ by rw [← star_mul_self_eq_zero (x := b), h]⟩

end UnitConditionalExpectation

section UnitSpaceSequence

variable {G : Type*} [Groupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

omit [Groupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma exists_zeroAtInfty_extension_ue {X₁ X : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X] [T2Space X₁] [T2Space X]
    [LocallyCompactSpace X] {ι : X₁ → X} (hι : Topology.IsClosedEmbedding ι) (f : C₀(X₁, ℂ)) :
    ∃ g : C₀(X, ℂ), ∀ x : X₁, g (ι x) = f x := by
  let e : OnePoint X₁ → OnePoint X := OnePoint.map ι
  have he_cont : Continuous e := OnePoint.continuous_map hι.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact hι.tendsto_cocompact)
  have he_inj : Function.Injective e := fun a b hab ↦ by
    induction a using OnePoint.rec <;> induction b using OnePoint.rec
    · rfl
    · exact False.elim (OnePoint.infty_ne_coe _ hab)
    · exact False.elim (OnePoint.coe_ne_infty _ hab)
    · simp only [e, OnePoint.map_some, OnePoint.coe_eq_coe] at hab
      exact congrArg OnePoint.some (hι.injective hab)
  obtain ⟨g₁, hg₁⟩ :=
    ContinuousMap.exists_extension' (he_cont.isClosedEmbedding he_inj) f.toOnePoint
  refine ⟨g₁.toZeroAtInfty, fun x ↦ ?_⟩
  have h1 : g₁ (ι x : OnePoint X) = f.toOnePoint x := by
    simpa [e, OnePoint.map_some] using congrFun hg₁ (x : OnePoint X₁)
  have hinf : g₁ OnePoint.infty = f.toOnePoint OnePoint.infty := by
    simpa [e, OnePoint.map_infty] using congrFun hg₁ OnePoint.infty
  simp only [ContinuousMap.toZeroAtInfty_apply, h1, hinf,
    ZeroAtInftyContinuousMap.toOnePoint_coe, ZeroAtInftyContinuousMap.toOnePoint_infty, sub_zero]

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private noncomputable def unitOpenExtFun {U : Set G} (hU : IsInvariant G U)
    (f : C₀((invariantSubgroupoid U hU).objs, ℂ)) (x : G) : ℂ := by
  classical exact if hx : x ∈ (invariantSubgroupoid U hU).objs then f ⟨x, hx⟩ else 0

/-- Canonical injective $*$-homomorphism $C_0(U) \to C_0(G^{(0)})$ for an open invariant
subset $U \subseteq G^{(0)}$. -/
noncomputable def unitOpenInclusion {U : Set G} (hU : IsInvariant G U) (hUo : IsOpen U) :
    C₀((invariantSubgroupoid U hU).objs, ℂ) →⋆ₙₐ[ℂ] C₀(G, ℂ) := by
  classical
  have : T2Space G := t2Space_obj
  let H := invariantSubgroupoid U hU
  have hUo' : IsOpen H.objs := (objs_invariantSubgroupoid (G := G) (U := U) hU).symm ▸ hUo
  have hcont : ∀ f : C₀(H.objs, ℂ), Continuous (unitOpenExtFun hU f) := fun f ↦
    continuous_iff_continuousAt.mpr fun x₀ ↦ by
      by_cases hx₀ : x₀ ∈ H.objs
      · refine (hUo'.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x₀, hx₀⟩)).mp ?_
        exact f.continuous.continuousAt.congr (Eventually.of_forall fun y ↦ by
          dsimp only [Function.comp_def, unitOpenExtFun]
          split_ifs with hy
          · rfl
          · exact False.elim (hy y.2))
      · have hx₀0 : unitOpenExtFun hU f x₀ = 0 := by
          dsimp only [unitOpenExtFun]; exact dite_eq_right_iff.mpr fun h ↦ False.elim (hx₀ h)
        rw [ContinuousAt, hx₀0, Metric.tendsto_nhds]; intro ε hε
        obtain ⟨K, hKc, hKb⟩ := mem_cocompact.mp
          (f.zero_at_infty'.eventually (Metric.ball_mem_nhds 0 hε))
        have hK' : IsClosed (Subtype.val '' K : Set G) :=
          (hKc.image continuous_subtype_val).isClosed
        have hx₀K' : x₀ ∉ (Subtype.val '' K : Set G) := by rintro ⟨y, _, rfl⟩; exact hx₀ y.2
        filter_upwards [hK'.isOpen_compl.mem_nhds hx₀K'] with x hx
        dsimp only [unitOpenExtFun]; split_ifs with hxm
        · exact hKb (a := ⟨x, hxm⟩) fun hmem ↦ hx ⟨_, hmem, rfl⟩
        · rw [dist_self]; exact hε
  have hzero : ∀ f : C₀(H.objs, ℂ), Tendsto (unitOpenExtFun hU f) (cocompact G) (𝓝 0) := fun f ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hKc, hKb⟩ := mem_cocompact.mp
      (f.zero_at_infty'.eventually (Metric.ball_mem_nhds 0 hε))
    refine mem_cocompact.mpr ⟨Subtype.val '' K, hKc.image continuous_subtype_val, fun x hx ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq, unitOpenExtFun]; split_ifs with hxm
    · exact hKb (a := ⟨x, hxm⟩) fun hmem ↦ hx ⟨_, hmem, rfl⟩
    · rw [dist_self]; exact hε
  exact
    { toFun := fun f ↦ ⟨⟨unitOpenExtFun hU f, hcont f⟩, hzero f⟩
      map_zero' := by ext x; by_cases hx : x ∈ U <;> simp [unitOpenExtFun, hx]
      map_add' := fun f g ↦ by ext x; by_cases hx : x ∈ U <;> simp [unitOpenExtFun, hx]
      map_mul' := fun f g ↦ by ext x; by_cases hx : x ∈ U <;> simp [unitOpenExtFun, hx]
      map_smul' := fun c f ↦ by ext x; by_cases hx : x ∈ U <;> simp [unitOpenExtFun, hx]
      map_star' := fun f ↦ by ext x; by_cases hx : x ∈ U <;> simp [unitOpenExtFun, hx] }

omit [LocallyCompactSpace (Quiver.Total G)] in
/-- Evaluation of `unitOpenInclusion` at points inside the open invariant set `U`. -/
@[simp] theorem unitOpenInclusion_apply_of_mem {U : Set G} (hU : IsInvariant G U) (hUo : IsOpen U)
    (f : C₀((invariantSubgroupoid U hU).objs, ℂ)) {x : G} (hx : x ∈ U) :
    unitOpenInclusion hU hUo f x =
      f ⟨x, (objs_invariantSubgroupoid (G := G) (U := U) hU).symm ▸ hx⟩ := by
  classical
  change unitOpenExtFun hU f x = _
  dsimp only [unitOpenExtFun]
  have hx' : x ∈ (invariantSubgroupoid U hU).objs :=
    (objs_invariantSubgroupoid (G := G) (U := U) hU).symm ▸ hx
  split_ifs
  rfl

omit [LocallyCompactSpace (Quiver.Total G)] in
/-- Vanishing of `unitOpenInclusion` outside the open invariant set `U`. -/
@[simp] theorem unitOpenInclusion_apply_of_notMem {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) (f : C₀((invariantSubgroupoid U hU).objs, ℂ)) {x : G} (hx : x ∉ U) :
    unitOpenInclusion hU hUo f x = 0 := by
  classical
  change unitOpenExtFun hU f x = 0
  dsimp only [unitOpenExtFun]
  have hx' : x ∉ (invariantSubgroupoid U hU).objs := fun hm ↦
    hx ((objs_invariantSubgroupoid (G := G) (U := U) hU).subset hm)
  split_ifs
  rfl

omit [LocallyCompactSpace (Quiver.Total G)] in
/-- The unit-space open inclusion `unitOpenInclusion` is an isometry. -/
theorem isometry_unitOpenInclusion {U : Set G} (hU : IsInvariant G U) (hUo : IsOpen U) :
    Isometry (unitOpenInclusion hU hUo) := by
  refine Isometry.of_dist_eq fun f g ↦ ?_; rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  let h := f - g
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg h)).mpr fun x ↦ ?_)
    ((BoundedContinuousFunction.norm_le
      (norm_nonneg (unitOpenInclusion hU hUo h))).mpr fun y ↦ ?_)
  · change ‖unitOpenInclusion hU hUo h x‖ ≤ ‖h‖
    by_cases hx : x ∈ U
    · rw [unitOpenInclusion_apply_of_mem hU hUo h hx]
      exact BoundedContinuousFunction.norm_coe_le_norm h.toBCF _
    · rw [unitOpenInclusion_apply_of_notMem hU hUo h hx, norm_zero]; exact norm_nonneg h
  · change ‖h y‖ ≤ ‖unitOpenInclusion hU hUo h‖
    rw [← unitOpenInclusion_apply_of_mem hU hUo h ((objs_invariantSubgroupoid hU).subset y.2)]
    exact BoundedContinuousFunction.norm_coe_le_norm (unitOpenInclusion hU hUo h).toBCF y.1

omit [LocallyCompactSpace (Quiver.Total G)] in
/-- Image characterization:
`range (unitOpenInclusion hU hUo) = {g : C₀(G, ℂ) | ∀ x ∉ U, g x = 0}`. -/
theorem range_unitOpenInclusion_eq {U : Set G} (hU : IsInvariant G U) (hUo : IsOpen U) :
    Set.range (unitOpenInclusion hU hUo) = {g : C₀(G, ℂ) | ∀ x ∉ U, g x = 0} := by
  ext g; constructor
  · rintro ⟨f, rfl⟩ x hx
    exact unitOpenInclusion_apply_of_notMem hU hUo f hx
  · intro hg; let H := invariantSubgroupoid U hU
    have hUo' : IsOpen H.objs := (objs_invariantSubgroupoid (G := G) (U := U) hU).symm ▸ hUo
    let f : C₀(H.objs, ℂ) :=
      { toFun := fun y ↦ g y.1
        continuous_toFun := g.continuous.comp continuous_subtype_val
        zero_at_infty' := by
          rw [Metric.tendsto_nhds]; intro ε hε
          obtain ⟨K, hKc, hKb⟩ := mem_cocompact.mp
            (g.zero_at_infty'.eventually (Metric.ball_mem_nhds 0 hε))
          let S : Set G := {x : G | ε ≤ ‖g x‖}
          have hSc : IsCompact S := hKc.of_isClosed_subset
            (isClosed_le continuous_const g.continuous.norm) fun x hx ↦
              by_contra fun hxK ↦ not_lt.mpr (show ε ≤ ‖g x‖ from hx)
                (by simpa [Real.dist_eq] using hKb hxK)
          have hSU : S ⊆ H.objs := fun x hx ↦ by_contra fun hxU ↦ by
            have hx0 : g x = 0 := hg x fun hu ↦ hxU ((objs_invariantSubgroupoid hU).symm ▸ hu)
            have : ε ≤ 0 := by simpa [S, hx0] using hx
            linarith
          have hpre : IsCompact (Subtype.val ⁻¹' S : Set H.objs) :=
            hUo'.isOpenEmbedding_subtypeVal.isInducing.isCompact_iff.mpr (by
              rw [Set.image_preimage_eq_iff.mpr (Subtype.range_coe.symm ▸ hSU)]; exact hSc)
          exact mem_cocompact.mpr ⟨Subtype.val ⁻¹' S, hpre, fun y hy ↦ by
            simpa [Real.dist_eq] using lt_of_not_ge hy⟩ }
    refine ⟨f, ?_⟩; ext x; by_cases hx : x ∈ U
    · exact unitOpenInclusion_apply_of_mem hU hUo f hx
    · rw [unitOpenInclusion_apply_of_notMem hU hUo f hx]
      exact (hg x hx).symm

/-- Canonical surjective $*$-homomorphism $C_0(G^{(0)}) \to C_0(F)$ for the closed invariant
complement $F = U^c$. -/
noncomputable def unitClosedRestrict {U : Set G} (hU : IsInvariant G U) (hUo : IsOpen U) :
    C₀(G, ℂ) →⋆ₙₐ[ℂ] C₀((invariantSubgroupoid Uᶜ hU.compl).objs, ℂ) :=
  have hFc : IsClosed ((invariantSubgroupoid Uᶜ hU.compl).objs : Set G) :=
    (objs_invariantSubgroupoid (G := G) (U := Uᶜ) hU.compl).symm ▸ hUo.isClosed_compl
  { toFun := fun g ↦
      { toFun := fun y ↦ g y.1
        continuous_toFun := g.continuous.comp continuous_subtype_val
        zero_at_infty' := g.zero_at_infty'.comp hFc.isClosedEmbedding_subtypeVal.tendsto_cocompact }
    map_zero' := by ext; rfl
    map_add' := fun _ _ ↦ by ext; rfl
    map_mul' := fun _ _ ↦ by ext; rfl
    map_smul' := fun _ _ ↦ by ext; rfl
    map_star' := fun _ ↦ by ext; rfl }

omit [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]
  [LocallyCompactSpace (Quiver.Total G)] in
/-- Pointwise evaluation formula for `unitClosedRestrict`. -/
@[simp] theorem unitClosedRestrict_apply {U : Set G} (hU : IsInvariant G U) (hUo : IsOpen U)
    (g : C₀(G, ℂ)) (y : (invariantSubgroupoid Uᶜ hU.compl).objs) :
    unitClosedRestrict hU hUo g y = g y.1 := by rfl

/-- Surjectivity of `unitClosedRestrict : C_0(G^{(0)}) → C_0(F)`. -/
theorem surjective_unitClosedRestrict {U : Set G} (hU : IsInvariant G U) (hUo : IsOpen U) :
    Function.Surjective (unitClosedRestrict hU hUo) := fun f ↦ by
  have : T2Space G := t2Space_obj
  have : LocallyCompactSpace G := locallyCompactSpace_obj
  have hFc : IsClosed ((invariantSubgroupoid Uᶜ hU.compl).objs : Set G) :=
    (objs_invariantSubgroupoid (G := G) (U := Uᶜ) hU.compl).symm ▸ hUo.isClosed_compl
  have hEmb := hFc.isClosedEmbedding_subtypeVal
  have : LocallyCompactSpace ((invariantSubgroupoid Uᶜ hU.compl).objs) := hEmb.locallyCompactSpace
  obtain ⟨g, hg⟩ := exists_zeroAtInfty_extension_ue hEmb f
  exact ⟨g, by ext y; exact hg y⟩

omit [LocallyCompactSpace (Quiver.Total G)] in
/-- Exactness of the bottom unit-space sequence `C_0(U) → C_0(G^{(0)}) → C_0(F)`:
`ker (unitClosedRestrict hU hUo) = range (unitOpenInclusion hU hUo)`. -/
theorem ker_unitClosedRestrict_eq {U : Set G} (hU : IsInvariant G U) (hUo : IsOpen U) :
    {g : C₀(G, ℂ) | unitClosedRestrict hU hUo g = 0} = Set.range (unitOpenInclusion hU hUo) := by
  rw [range_unitOpenInclusion_eq]; ext g; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h x hx ↦ congrArg (fun φ : C₀(_, ℂ) ↦ φ ⟨x, (objs_invariantSubgroupoid hU.compl).symm ▸
      hx⟩) h,
    fun h ↦ by ext y; exact h y.1 ((objs_invariantSubgroupoid hU.compl).subset y.2)⟩

end UnitSpaceSequence

end Papers.arxiv_2412_05410
