module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ara Basmajian, Robert Suzzi Valli,
   "Counting cusp excursions of reciprocal geodesics", arXiv:2402.10437,
   https://arxiv.org/abs/2402.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10437.ModularWords
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.NumberTheory.Modular.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

/-!
# Hyperbolic Axis Characterization of Reciprocal Elements in `PSL(2, ℤ)`

This module formalizes the geometric definition and algebraic characterization of reciprocal
elements in the modular group `PSL(2, ℤ)` from Sections 1–2 of Ara Basmajian and Robert Suzzi
Valli, *Counting cusp excursions of reciprocal geodesics* (`arXiv:2402.10437v1`), proved under
standard Lean axioms.

A hyperbolic element of `PSL(2, ℤ)` represents a reciprocal geodesic on the modular surface if and
only if its hyperbolic axis in the upper half-plane `ℍ` passes through an order-two fixed point of
`PSL(2, ℤ)`. Since every order-two fixed point lies in the `PSL(2, ℤ)`-orbit of `i`, such elements
are precisely the conjugates of products `genA * (γ * genA * γ⁻¹)` with `γ ∉ {1, genA}`, and every
reciprocal element is conjugate in `PSL(2, ℤ)` to its inverse.

## Main declarations

* `Papers.arxiv_2402_10437.IsOrderTwoFixedPoint`,
  `Papers.arxiv_2402_10437.isOrderTwoFixedPoint_iff_orbit_I`,
  `Papers.arxiv_2402_10437.psl2z_smul_I_eq_I_iff`.
* `Papers.arxiv_2402_10437.IsReciprocalElement`,
  `Papers.arxiv_2402_10437.isReciprocalElement_conj_iff`,
  `Papers.arxiv_2402_10437.isReciprocalElement_of_isConj`.
* `Papers.arxiv_2402_10437.isHyperbolic_genA_mul_conj`,
  `Papers.arxiv_2402_10437.isReciprocalElement_genA_mul_conj`,
  `Papers.arxiv_2402_10437.isReciprocalElement_iff_conj_involution_prod`,
  `Papers.arxiv_2402_10437.isConj_inv_of_isReciprocalElement`.
-/

public section

namespace Papers.arxiv_2402_10437

open TauCeti.UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise

/-! ### Section 1: Order-Two Fixed Points in `ℍ` under `PSL(2, ℤ)` -/

/-- A point `z ∈ ℍ` is an order-two fixed point of `PSL(2, ℤ)` if it is fixed by an element of
exact order two in `PSL(2, ℤ)`. -/
def IsOrderTwoFixedPoint (z : UpperHalfPlane) : Prop :=
  ∃ h : PSL(2, ℤ), orderOf h = 2 ∧ h • z = z

/-- Explicit definition of `IsOrderTwoFixedPoint`. -/
theorem isOrderTwoFixedPoint_def :
    IsOrderTwoFixedPoint = fun z ↦ ∃ h : PSL(2, ℤ), orderOf h = 2 ∧ h • z = z := by rfl

/-- Characterization of `IsOrderTwoFixedPoint`. -/
@[simp] theorem isOrderTwoFixedPoint_iff (z : UpperHalfPlane) :
    IsOrderTwoFixedPoint z ↔ ∃ h : PSL(2, ℤ), orderOf h = 2 ∧ h • z = z := Iff.rfl

/-- The image of `genA` under `psl2zToPSL2R` is `TauCeti.pslS`. -/
@[simp] theorem psl2zToPSL2R_genA : psl2zToPSL2R genA = TauCeti.pslS := by
  rw [genA_def, TauCeti.pslS_def]

/-- The order-two generator `genA` fixes `UpperHalfPlane.I`. -/
@[simp] theorem genA_smul_I : genA • UpperHalfPlane.I = UpperHalfPlane.I := by
  rw [← UpperHalfPlane.psl2zToPSL2R_smul, psl2zToPSL2R_genA, TauCeti.UpperHalfPlane.pslS_smul_I]

/-- `UpperHalfPlane.I` is an order-two fixed point of `PSL(2, ℤ)`. -/
theorem isOrderTwoFixedPoint_I : IsOrderTwoFixedPoint UpperHalfPlane.I :=
  (isOrderTwoFixedPoint_iff UpperHalfPlane.I).mpr ⟨genA, orderOf_genA, genA_smul_I⟩

/-- `UpperHalfPlane.I` is the unique fixed point of `genA` in `ℍ`. -/
theorem eq_I_of_genA_smul_eq_self {z : UpperHalfPlane} (hz : genA • z = z) :
    z = UpperHalfPlane.I := by
  have hS : ModularGroup.S • z = z := by
    rw [← TauCeti.UpperHalfPlane.pslS_smul, ← psl2zToPSL2R_genA,
      UpperHalfPlane.psl2zToPSL2R_smul, hz]
  have hcoe : ((ModularGroup.S • z : UpperHalfPlane) : ℂ) = (z : ℂ) :=
    congrArg (fun w : UpperHalfPlane ↦ (w : ℂ)) hS
  rw [UpperHalfPlane.modular_S_smul] at hcoe
  have hsq : (z : ℂ) ^ 2 = -1 := by
    have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
    have hmul := congrArg (· * (z : ℂ)) hcoe
    simp only [inv_neg, neg_mul, inv_mul_cancel₀ hz0, ← sq] at hmul
    exact hmul.symm
  have hfac : ((z : ℂ) - Complex.I) * ((z : ℂ) + Complex.I) = 0 := by
    linear_combination hsq - Complex.I_sq
  rcases mul_eq_zero.mp hfac with h | h
  · exact UpperHalfPlane.ext (sub_eq_zero.mp h)
  · exfalso
    have him := congrArg Complex.im (eq_neg_of_add_eq_zero_left h)
    have hpos : 0 < z.im := z.im_pos
    simp only [Complex.neg_im, Complex.I_im, UpperHalfPlane.im] at him hpos
    linarith

/-- Conjugate elements in a group have the same order. -/
private theorem orderOf_eq_of_isConj {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    orderOf a = orderOf b := by
  rcases isConj_iff.mp h with ⟨c, rfl⟩
  exact (MulEquiv.orderOf_eq (MulAut.conj c) a).symm

/-- Every order-two element of `PSL(2, ℤ)` is conjugate to `genA`. -/
private theorem isConj_genA_of_orderOf_eq_two {h : PSL(2, ℤ)} (hh : orderOf h = 2) :
    IsConj h genA := by
  have hfin : IsOfFinOrder h := orderOf_pos_iff.mp (by omega)
  rcases ModularGroup.isConj_psl2z_of_isOfFinOrder hfin with h1 | hS | hU | hU2
  · have := orderOf_eq_of_isConj h1
    rw [hh, orderOf_one] at this
    omega
  · rwa [← genA_def] at hS
  · have hU_eq : (TauCeti.ModularGroup.U : PSL(2, ℤ)) = genB⁻¹ := by
      rw [ModularGroup.coe_U_eq_coe_T_mul_coe_S_sq, ← genB_def, ← genB_inv]
    have := orderOf_eq_of_isConj hU
    rw [hh, hU_eq, orderOf_inv, orderOf_genB] at this
    omega
  · have hU2_eq : (TauCeti.ModularGroup.U : PSL(2, ℤ)) ^ 2 = genB := by
      rw [← ModularGroup.coe_T_mul_coe_S_eq_coe_U_sq, ← genB_def]
    have := orderOf_eq_of_isConj hU2
    rw [hh, hU2_eq, orderOf_genB] at this
    omega

/-- A point `z ∈ ℍ` is an order-two fixed point of `PSL(2, ℤ)` if and only if it lies in the
`PSL(2, ℤ)`-orbit of `UpperHalfPlane.I`. -/
theorem isOrderTwoFixedPoint_iff_orbit_I (z : UpperHalfPlane) :
    IsOrderTwoFixedPoint z ↔ ∃ γ : PSL(2, ℤ), z = γ • UpperHalfPlane.I := by
  rw [isOrderTwoFixedPoint_iff]
  constructor
  · rintro ⟨h, hord, hhz⟩
    rcases isConj_iff.mp (isConj_genA_of_orderOf_eq_two hord).symm with ⟨γ, rfl⟩
    refine ⟨γ, ?_⟩
    have hfix : genA • (γ⁻¹ • z) = γ⁻¹ • z := by
      calc genA • (γ⁻¹ • z) = γ⁻¹ • ((γ * genA * γ⁻¹) • z) := by
            simp [mul_smul]
        _ = γ⁻¹ • z := by rw [hhz]
    have hI := eq_I_of_genA_smul_eq_self hfix
    calc z = γ • (γ⁻¹ • z) := by simp [smul_smul]
      _ = γ • UpperHalfPlane.I := by rw [hI]
  · rintro ⟨γ, rfl⟩
    refine ⟨γ * genA * γ⁻¹, ?_, ?_⟩
    · have hconj : IsConj genA (γ * genA * γ⁻¹) := isConj_iff.mpr ⟨γ, rfl⟩
      rw [← orderOf_eq_of_isConj hconj, orderOf_genA]
    · simp [mul_smul]

/-- The stabilizer of `UpperHalfPlane.I` in `PSL(2, ℤ)` consists precisely of `1` and `genA`. -/
theorem psl2z_smul_I_eq_I_iff (γ : PSL(2, ℤ)) :
    γ • UpperHalfPlane.I = UpperHalfPlane.I ↔ γ = 1 ∨ γ = genA := by
  constructor
  · intro hγ
    let S := MulAction.stabilizer PSL(2, ℤ) UpperHalfPlane.I
    have hcard : Nat.card S = 2 := TauCeti.ModularGroup.card_stabilizer_psl_I
    have hfin : Finite S := Nat.finite_of_card_ne_zero (by omega)
    let e₁ : S := ⟨1, one_smul _ _⟩
    let e₂ : S := ⟨genA, genA_smul_I⟩
    let e : S := ⟨γ, hγ⟩
    have hne : e₁ ≠ e₂ := fun h ↦ genA_ne_one (congrArg Subtype.val h).symm
    have hsub : ({e₁, e₂} : Set S) ⊆ Set.univ := Set.subset_univ _
    have hncard : ({e₁, e₂} : Set S).ncard = 2 := Set.ncard_pair hne
    have huniv_ncard : (Set.univ : Set S).ncard = 2 := by
      rw [Set.ncard_univ, hcard]
    have heq : ({e₁, e₂} : Set S) = Set.univ :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) Set.finite_univ
    have hmem : e ∈ ({e₁, e₂} : Set S) := by rw [heq]; trivial
    rcases hmem with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (rfl | rfl)
    · exact one_smul _ _
    · exact genA_smul_I

/-! ### Section 2: Geometric Definition of Reciprocal Elements in `PSL(2, ℤ)` -/

/-- An element `g ∈ PSL(2, ℤ)` is reciprocal if its image in `PSL(2, ℝ)` is hyperbolic and its
hyperbolic axis in `ℍ` passes through an order-two fixed point of `PSL(2, ℤ)`. -/
def IsReciprocalElement (g : PSL(2, ℤ)) : Prop :=
  ∃ hg : TauCeti.UpperHalfPlane.IsHyperbolic (psl2zToPSL2R g),
    ∃ z ∈ Set.range (TauCeti.UpperHalfPlane.geodesicLine
      (TauCeti.UpperHalfPlane.hyperbolicAxis hg)), IsOrderTwoFixedPoint z

/-- Explicit definition of `IsReciprocalElement`. -/
theorem isReciprocalElement_def :
    IsReciprocalElement = fun g ↦
      ∃ hg : TauCeti.UpperHalfPlane.IsHyperbolic (psl2zToPSL2R g),
        ∃ z ∈ Set.range (TauCeti.UpperHalfPlane.geodesicLine
          (TauCeti.UpperHalfPlane.hyperbolicAxis hg)), IsOrderTwoFixedPoint z := by rfl

/-- Characterization of `IsReciprocalElement`. -/
@[simp] theorem isReciprocalElement_iff (g : PSL(2, ℤ)) :
    IsReciprocalElement g ↔
      ∃ hg : TauCeti.UpperHalfPlane.IsHyperbolic (psl2zToPSL2R g),
        ∃ z ∈ Set.range (TauCeti.UpperHalfPlane.geodesicLine
          (TauCeti.UpperHalfPlane.hyperbolicAxis hg)), IsOrderTwoFixedPoint z := Iff.rfl

/-- The range of the hyperbolic axis depends only on the element in `PSL(2, ℝ)`. -/
private theorem range_geodesicLine_hyperbolicAxis_congr {g₁ g₂ : PSL(2, ℝ)}
    (heq : g₁ = g₂) (h₁ : IsHyperbolic g₁) (h₂ : IsHyperbolic g₂) :
    Set.range (geodesicLine (hyperbolicAxis h₁)) =
      Set.range (geodesicLine (hyperbolicAxis h₂)) := by
  subst heq
  rfl

/-- Conjugation in `PSL(2, ℤ)` preserves the reciprocal property. -/
private theorem isReciprocalElement_conj (σ : PSL(2, ℤ)) {g : PSL(2, ℤ)}
    (hg : IsReciprocalElement g) : IsReciprocalElement (σ * g * σ⁻¹) := by
  rcases (isReciprocalElement_iff g).mp hg with ⟨hg_hyp, z, hz_axis, hz_ord2⟩
  have hmap : psl2zToPSL2R (σ * g * σ⁻¹) =
      psl2zToPSL2R σ * psl2zToPSL2R g * (psl2zToPSL2R σ)⁻¹ := by
    simp only [map_mul, map_inv]
  have hconj_hyp : IsHyperbolic (psl2zToPSL2R σ * psl2zToPSL2R g * (psl2zToPSL2R σ)⁻¹) :=
    isHyperbolic_conj (psl2zToPSL2R σ) hg_hyp
  have hg'_hyp : IsHyperbolic (psl2zToPSL2R (σ * g * σ⁻¹)) := hmap ▸ hconj_hyp
  refine (isReciprocalElement_iff _).mpr ⟨hg'_hyp, σ • z, ?_, ?_⟩
  · have hmem : psl2zToPSL2R σ • z ∈
        Set.range (geodesicLine (hyperbolicAxis hconj_hyp)) := by
      rw [range_geodesicLine_hyperbolicAxis_conj (psl2zToPSL2R σ) hg_hyp]
      exact Set.smul_mem_smul_set hz_axis
    rw [UpperHalfPlane.psl2zToPSL2R_smul] at hmem
    rwa [range_geodesicLine_hyperbolicAxis_congr hmap hg'_hyp hconj_hyp]
  · rcases (isOrderTwoFixedPoint_iff_orbit_I z).mp hz_ord2 with ⟨γ, rfl⟩
    exact (isOrderTwoFixedPoint_iff_orbit_I _).mpr ⟨σ * γ, (mul_smul σ γ _).symm⟩

/-- Being a reciprocal element is invariant under conjugation in `PSL(2, ℤ)`. -/
theorem isReciprocalElement_conj_iff (σ g : PSL(2, ℤ)) :
    IsReciprocalElement (σ * g * σ⁻¹) ↔ IsReciprocalElement g := by
  refine ⟨fun h ↦ ?_, isReciprocalElement_conj σ⟩
  have h' := isReciprocalElement_conj σ⁻¹ h
  simpa [mul_assoc] using h'

/-- Conjugate elements of `PSL(2, ℤ)` are simultaneously reciprocal or non-reciprocal. -/
theorem isReciprocalElement_of_isConj {g h : PSL(2, ℤ)} (hgh : IsConj g h) :
    IsReciprocalElement g ↔ IsReciprocalElement h := by
  rcases isConj_iff.mp hgh with ⟨σ, rfl⟩
  exact (isReciprocalElement_conj_iff σ g).symm

/-! ### Section 3: Geometric-to-Algebraic Characterization -/

/-- Any element of `PSL(2, ℝ)` fixing `UpperHalfPlane.I` commutes with `TauCeti.pslS`. -/
private theorem pslS_comm_of_smul_I_eq_I {k : PSL(2, ℝ)}
    (hk : k • UpperHalfPlane.I = UpperHalfPlane.I) :
    TauCeti.pslS * k = k * TauCeti.pslS := by
  rcases Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hk with ⟨θ, rfl⟩
  rw [← Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two]
  simp only [← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.rotation_add, add_comm]

/-- Conjugating a dilation by `TauCeti.pslS` negates the dilation parameter. -/
private theorem pslS_conj_dilation (s : ℝ) :
    TauCeti.pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS⁻¹ =
      ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  rw [TauCeti.pslS_inv]
  exact TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS s

/-- If `g ∈ PSL(2, ℝ)` is hyperbolic and its axis passes through `UpperHalfPlane.I`, then
conjugation by `TauCeti.pslS` inverts `g`. -/
private theorem pslS_conj_eq_inv_of_I_mem_axis {g : PSL(2, ℝ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic g)
    (hI : UpperHalfPlane.I ∈ Set.range
      (TauCeti.UpperHalfPlane.geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis hg))) :
    TauCeti.pslS * g * TauCeti.pslS⁻¹ = g⁻¹ := by
  rcases hI with ⟨t₀, ht₀⟩
  set a := hyperbolicAxis hg
  set s := translationLength hg
  set k : PSL(2, ℝ) := a * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))
  have hkI : k • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [← geodesicLine_zero, geodesicLine_mul_dilation, add_zero]
    exact ht₀
  have hcomm : TauCeti.pslS * k = k * TauCeti.pslS := pslS_comm_of_smul_I_eq_I hkI
  have hcomm_inv : k⁻¹ * TauCeti.pslS⁻¹ = TauCeti.pslS⁻¹ * k⁻¹ := by
    rw [← mul_inv_rev, hcomm, mul_inv_rev]
  have hdil_comm : ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) *
      ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ =
      ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [← QuotientGroup.mk_inv, dilation_inv]
    simp only [← QuotientGroup.mk_mul, ← dilation_add]
    congr 2
    ring
  have hg_eq : g = k * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * k⁻¹ := by
    calc g = a * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * a⁻¹ :=
          eq_conj_dilation_translationLength hg
      _ = a * (((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) *
            ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹) * a⁻¹ := by rw [hdil_comm]
      _ = k * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * k⁻¹ := by
          simp only [k, mul_inv_rev, mul_assoc]
  have hdil_inv : ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) =
      ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ := by
    rw [← dilation_inv, QuotientGroup.mk_inv]
  calc TauCeti.pslS * g * TauCeti.pslS⁻¹
      = (TauCeti.pslS * k) * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) *
          (k⁻¹ * TauCeti.pslS⁻¹) := by
        rw [hg_eq]; group
    _ = k * (TauCeti.pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS⁻¹) * k⁻¹ := by
        rw [hcomm, hcomm_inv]; group
    _ = k * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ * k⁻¹ := by
        rw [pslS_conj_dilation, hdil_inv]
    _ = g⁻¹ := by
        rw [hg_eq]; group

/-- For any `δ ∈ PSL(2, ℝ)` not fixing `UpperHalfPlane.I`, the product
`TauCeti.pslS * (δ * TauCeti.pslS * δ⁻¹)` is hyperbolic and its axis passes through
`UpperHalfPlane.I`. -/
private theorem isHyperbolic_and_I_mem_axis_of_pslS_mul_conj {δ : PSL(2, ℝ)}
    (hδ : δ • UpperHalfPlane.I ≠ UpperHalfPlane.I) :
    ∃ hg : TauCeti.UpperHalfPlane.IsHyperbolic
      (TauCeti.pslS * (δ * TauCeti.pslS * δ⁻¹)),
      UpperHalfPlane.I ∈ Set.range
        (TauCeti.UpperHalfPlane.geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis hg)) := by
  set z₁ : UpperHalfPlane := UpperHalfPlane.I
  set z₂ : UpperHalfPlane := δ • UpperHalfPlane.I
  set d : ℝ := dist z₁ z₂
  have hd : 0 < d := dist_pos.mpr hδ.symm
  rcases exists_geodesicLine_zero_eq_and_dist_eq z₁ z₂ with ⟨k, hk0, hkd⟩
  have hkI : k • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [← geodesicLine_zero]; exact hk0
  set m : PSL(2, ℝ) := k * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ))
  have hmI : m • UpperHalfPlane.I = z₂ := by
    rw [← geodesicLine_zero, geodesicLine_mul_dilation, add_zero]
    exact hkd
  have hmdI : (m⁻¹ * δ) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, show δ • UpperHalfPlane.I = z₂ from rfl, ← hmI, inv_smul_smul]
  have hcomm_k : TauCeti.pslS * k = k * TauCeti.pslS := pslS_comm_of_smul_I_eq_I hkI
  have hcomm_md : TauCeti.pslS * (m⁻¹ * δ) = (m⁻¹ * δ) * TauCeti.pslS :=
    pslS_comm_of_smul_I_eq_I hmdI
  have hk_conj : k * TauCeti.pslS * k⁻¹ = TauCeti.pslS := by
    rw [← hcomm_k, mul_inv_cancel_right]
  have hδ_conj : δ * TauCeti.pslS * δ⁻¹ = m * TauCeti.pslS * m⁻¹ := by
    have h1 : m * (TauCeti.pslS * (m⁻¹ * δ)) * δ⁻¹ = m * ((m⁻¹ * δ) * TauCeti.pslS) * δ⁻¹ :=
      congrArg (fun x ↦ m * x * δ⁻¹) hcomm_md
    simpa [mul_assoc] using h1.symm
  set g : PSL(2, ℝ) := TauCeti.pslS * (δ * TauCeti.pslS * δ⁻¹)
  have hmid : TauCeti.pslS * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS *
      ((dilation d : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ =
      ((dilation (-(2 * d)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rw [TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS, ← QuotientGroup.mk_inv, dilation_inv,
      ← QuotientGroup.mk_mul, ← dilation_add]
    congr 2
    ring
  have hg_eq : g = (k * TauCeti.pslS) * ((dilation (2 * d) : SL(2, ℝ)) : PSL(2, ℝ)) *
      (k * TauCeti.pslS)⁻¹ := by
    calc g = (k * TauCeti.pslS * k⁻¹) * (m * TauCeti.pslS * m⁻¹) := by
          dsimp only [g]
          rw [hk_conj, hδ_conj]
      _ = k * (TauCeti.pslS * ((dilation d : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS *
            ((dilation d : SL(2, ℝ)) : PSL(2, ℝ))⁻¹) * k⁻¹ := by
          simp only [m, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      _ = k * ((dilation (-(2 * d)) : SL(2, ℝ)) : PSL(2, ℝ)) * k⁻¹ := by
          rw [hmid]
      _ = k * (TauCeti.pslS * ((dilation (2 * d) : SL(2, ℝ)) : PSL(2, ℝ)) * TauCeti.pslS⁻¹) *
            k⁻¹ := by
          rw [pslS_conj_dilation]
      _ = (k * TauCeti.pslS) * ((dilation (2 * d) : SL(2, ℝ)) : PSL(2, ℝ)) *
            (k * TauCeti.pslS)⁻¹ := by
          group
  have hg : IsHyperbolic g :=
    (isHyperbolic_def g).mpr ⟨k * TauCeti.pslS, 2 * d, by linarith, hg_eq⟩
  refine ⟨hg, ?_⟩
  have hinv : g • Set.range (geodesicLine (k * TauCeti.pslS)) =
      Set.range (geodesicLine (k * TauCeti.pslS)) := by
    rw [smul_range_geodesicLine]
    have hmul : g * (k * TauCeti.pslS) =
        (k * TauCeti.pslS) * ((dilation (2 * d) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [hg_eq, inv_mul_cancel_right]
    rw [hmul, range_geodesicLine_mul_dilation]
  rw [← range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hg hinv,
    range_geodesicLine_mul_pslS]
  exact ⟨0, hk0⟩

/-- For any `γ ∈ PSL(2, ℤ)` outside `{1, genA}`, the product `genA * (γ * genA * γ⁻¹)` is
hyperbolic in `PSL(2, ℝ)`. -/
theorem isHyperbolic_genA_mul_conj {γ : PSL(2, ℤ)} (h1 : γ ≠ 1) (hA : γ ≠ genA) :
    TauCeti.UpperHalfPlane.IsHyperbolic (psl2zToPSL2R (genA * (γ * genA * γ⁻¹))) := by
  have hne : psl2zToPSL2R γ • UpperHalfPlane.I ≠ UpperHalfPlane.I := by
    rw [UpperHalfPlane.psl2zToPSL2R_smul, ne_eq, psl2z_smul_I_eq_I_iff]
    exact not_or.mpr ⟨h1, hA⟩
  obtain ⟨hg, -⟩ := isHyperbolic_and_I_mem_axis_of_pslS_mul_conj hne
  simpa only [map_mul, map_inv, psl2zToPSL2R_genA] using hg

/-- For any `γ ∈ PSL(2, ℤ)` outside `{1, genA}`, the element `genA * (γ * genA * γ⁻¹)` is a
reciprocal element of `PSL(2, ℤ)`. -/
theorem isReciprocalElement_genA_mul_conj {γ : PSL(2, ℤ)} (h1 : γ ≠ 1) (hA : γ ≠ genA) :
    IsReciprocalElement (genA * (γ * genA * γ⁻¹)) := by
  have hne : psl2zToPSL2R γ • UpperHalfPlane.I ≠ UpperHalfPlane.I := by
    rw [UpperHalfPlane.psl2zToPSL2R_smul, ne_eq, psl2z_smul_I_eq_I_iff]
    exact not_or.mpr ⟨h1, hA⟩
  obtain ⟨hg, hI⟩ := isHyperbolic_and_I_mem_axis_of_pslS_mul_conj hne
  have hmap : psl2zToPSL2R (genA * (γ * genA * γ⁻¹)) =
      TauCeti.pslS * (psl2zToPSL2R γ * TauCeti.pslS * (psl2zToPSL2R γ)⁻¹) := by
    simp only [map_mul, map_inv, psl2zToPSL2R_genA]
  have hg' : IsHyperbolic (psl2zToPSL2R (genA * (γ * genA * γ⁻¹))) := hmap ▸ hg
  refine (isReciprocalElement_iff _).mpr ⟨hg', UpperHalfPlane.I, ?_, isOrderTwoFixedPoint_I⟩
  rwa [range_geodesicLine_hyperbolicAxis_congr hmap hg' hg]

/-- An element `g ∈ PSL(2, ℤ)` is reciprocal if and only if it is conjugate in `PSL(2, ℤ)` to
`genA * (γ * genA * γ⁻¹)` for some `γ ∈ PSL(2, ℤ)` with `γ ≠ 1` and `γ ≠ genA`. -/
theorem isReciprocalElement_iff_conj_involution_prod (g : PSL(2, ℤ)) :
    IsReciprocalElement g ↔
      ∃ σ γ : PSL(2, ℤ), γ ≠ 1 ∧ γ ≠ genA ∧ g = σ * (genA * (γ * genA * γ⁻¹)) * σ⁻¹ := by
  constructor
  · intro hg
    rcases (isReciprocalElement_iff g).mp hg with ⟨hg_hyp, z, hz_axis, hz_ord2⟩
    rcases (isOrderTwoFixedPoint_iff_orbit_I z).mp hz_ord2 with ⟨σ, rfl⟩
    set g₁ : PSL(2, ℤ) := σ⁻¹ * g * σ
    have hmap : psl2zToPSL2R g₁ =
        (psl2zToPSL2R σ)⁻¹ * psl2zToPSL2R g * ((psl2zToPSL2R σ)⁻¹)⁻¹ := by
      simp only [g₁, map_mul, map_inv, inv_inv]
    have hg₁_hyp : IsHyperbolic (psl2zToPSL2R g₁) := by
      rw [hmap]
      exact isHyperbolic_conj (psl2zToPSL2R σ)⁻¹ hg_hyp
    have hI_axis : UpperHalfPlane.I ∈
        Set.range (geodesicLine (hyperbolicAxis hg₁_hyp)) := by
      have hconj_hyp :
          IsHyperbolic ((psl2zToPSL2R σ)⁻¹ * psl2zToPSL2R g * ((psl2zToPSL2R σ)⁻¹)⁻¹) :=
        isHyperbolic_conj (psl2zToPSL2R σ)⁻¹ hg_hyp
      have hmem : (psl2zToPSL2R σ)⁻¹ • (σ • UpperHalfPlane.I) ∈
          Set.range (geodesicLine (hyperbolicAxis hconj_hyp)) := by
        rw [range_geodesicLine_hyperbolicAxis_conj (psl2zToPSL2R σ)⁻¹ hg_hyp]
        exact Set.smul_mem_smul_set hz_axis
      have hI_eq : (psl2zToPSL2R σ)⁻¹ • (σ • UpperHalfPlane.I) = UpperHalfPlane.I := by
        rw [← map_inv, UpperHalfPlane.psl2zToPSL2R_smul, inv_smul_smul]
      rw [hI_eq] at hmem
      rwa [range_geodesicLine_hyperbolicAxis_congr hmap hg₁_hyp hconj_hyp]
    have hpsl_conj : TauCeti.pslS * psl2zToPSL2R g₁ * TauCeti.pslS⁻¹ = (psl2zToPSL2R g₁)⁻¹ :=
      pslS_conj_eq_inv_of_I_mem_axis hg₁_hyp hI_axis
    have hg₁_conj : genA * g₁ * genA⁻¹ = g₁⁻¹ := by
      apply psl2zToPSL2R_injective
      simpa only [map_mul, map_inv, psl2zToPSL2R_genA] using hpsl_conj
    have hsq : (genA * g₁) ^ 2 = 1 := by
      calc (genA * g₁) ^ 2 = (genA * g₁ * genA⁻¹) * g₁ := by
            rw [sq, genA_inv]; group
        _ = g₁⁻¹ * g₁ := by rw [hg₁_conj]
        _ = 1 := inv_mul_cancel g₁
    have hne1 : genA * g₁ ≠ 1 := by
      intro h
      have hg₁_eq : g₁ = genA := by
        calc g₁ = genA⁻¹ * (genA * g₁) := (inv_mul_cancel_left genA g₁).symm
          _ = genA := by rw [h, mul_one, genA_inv]
      have hfin : IsOfFinOrder (psl2zToPSL2R g₁) := by
        rw [hg₁_eq]
        exact isOfFinOrder_iff_pow_eq_one.mpr
          ⟨2, Nat.zero_lt_two, by rw [← map_pow, genA_sq, map_one]⟩
      exact not_isOfFinOrder_of_isHyperbolic hg₁_hyp hfin
    have hord : orderOf (genA * g₁) = 2 := orderOf_eq_prime hsq hne1
    rcases isConj_iff.mp (isConj_genA_of_orderOf_eq_two hord).symm with ⟨γ, hγ⟩
    have hg₁_eq : g₁ = genA * (γ * genA * γ⁻¹) := by
      calc g₁ = genA⁻¹ * (genA * g₁) := (inv_mul_cancel_left genA g₁).symm
        _ = genA * (γ * genA * γ⁻¹) := by rw [genA_inv, hγ]
    have hg₁_ne1 : g₁ ≠ 1 := by
      intro h1
      have hfin : IsOfFinOrder (psl2zToPSL2R g₁) := by
        rw [h1, map_one]
        exact IsOfFinOrder.one
      exact not_isOfFinOrder_of_isHyperbolic hg₁_hyp hfin
    have hγ1 : γ ≠ 1 := by
      rintro rfl
      apply hg₁_ne1
      rw [hg₁_eq, one_mul, inv_one, mul_one, ← sq, genA_sq]
    have hγA : γ ≠ genA := by
      rintro rfl
      apply hg₁_ne1
      rw [hg₁_eq, genA_inv, ← mul_assoc, ← sq, genA_sq, mul_one, ← sq, genA_sq]
    refine ⟨σ, γ, hγ1, hγA, ?_⟩
    rw [← hg₁_eq]
    simp [g₁, mul_assoc]
  · rintro ⟨σ, γ, h1, hA, rfl⟩
    exact (isReciprocalElement_conj_iff σ _).mpr (isReciprocalElement_genA_mul_conj h1 hA)

/-- Every reciprocal element of `PSL(2, ℤ)` is conjugate in `PSL(2, ℤ)` to its inverse. -/
theorem isConj_inv_of_isReciprocalElement {g : PSL(2, ℤ)} (hg : IsReciprocalElement g) :
    IsConj g g⁻¹ := by
  rcases (isReciprocalElement_iff_conj_involution_prod g).mp hg with ⟨σ, γ, -, -, rfl⟩
  set g₁ : PSL(2, ℤ) := genA * (γ * genA * γ⁻¹)
  have hg₁_inv : genA * g₁ * genA⁻¹ = g₁⁻¹ := by
    have hA : genA * genA = 1 := by rw [← sq, genA_sq]
    simp only [g₁, mul_inv_rev, inv_inv, genA_inv, mul_assoc]
    rw [← mul_assoc genA genA, hA, one_mul]
  refine isConj_iff.mpr ⟨σ * genA * σ⁻¹, ?_⟩
  calc (σ * genA * σ⁻¹) * (σ * g₁ * σ⁻¹) * (σ * genA * σ⁻¹)⁻¹
      = σ * (genA * g₁ * genA⁻¹) * σ⁻¹ := by group
    _ = σ * g₁⁻¹ * σ⁻¹ := by rw [hg₁_inv]
    _ = (σ * g₁ * σ⁻¹)⁻¹ := by group

end Papers.arxiv_2402_10437
