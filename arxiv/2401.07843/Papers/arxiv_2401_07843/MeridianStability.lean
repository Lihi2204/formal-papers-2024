module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Jana, "Characterization and
   dynamics of certain classes of polynomial vector fields on the torus", arXiv:2401.07843,
   https://arxiv.org/abs/2401.07843, DOI: https://doi.org/10.1016/j.jmaa.2024.128875. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.DarbouxIntegrability.Algebraic
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.CompactFlows
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.FirstIntegrals
public import Papers.arxiv_2401_07843.Defs
public import Papers.arxiv_2401_07843.InvariantCurves
public import Papers.arxiv_2401_07843.Meridians
public import Papers.arxiv_2401_07843.MeridianPolarFlow

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Papers.arxiv_2401_07843.PseudoType

/-!
# Alternating Orbital Stability of Four Invariant Meridian Limit Cycles

Rigorous proof that whenever a cubic vector field on $\mathbb{T}^2_a \subset \mathbb{R}^3$
($a > 1$) admits four invariant meridians on which $K'$ vanishes nowhere, those four limit
cycles alternate between orbital asymptotic stability and orbital instability around the torus for
Supriyo Jana, *"Characterization and dynamics of certain classes of polynomial vector fields on the
torus"* (`arXiv:2401.07843`, `manuscript_rev2.tex`).

## Main declarations

* `Papers.arxiv_2401_07843.four_invariantMeridians_alternating_stability`: both the universal
  statement over every strictly increasing cyclic angle enumeration
  `θ 0 < θ 1 < θ 2 < θ 3 < θ 0 + 2 * π` of the four invariant meridians and the canonical
  normalized enumeration starting at an orbitally asymptotically stable meridian limit cycle.

## Source correspondence

Corresponds to `manuscript_rev2.tex` (`arXiv:2401.07843`,
Sections 2 and 5): Theorem 2.4 (`\label{mer-periodic}`, L193–195, L574–586) alternating orbital
stability and instability around $\mathbb{T}^2_a$.

## Formalization Notes

None.

Developed under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_07843

open MvPolynomial
open PaperLib
open PaperLib.MvPolynomial PaperLib.Dynamics

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Poly3" => MvPolynomial (Fin 3) ℝ

/-! ### 1. Cyclic Angle Ordering and Sign Alternation Helpers -/

private lemma sq_add_sq_pos {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) : 0 < u ^ 2 + v ^ 2 :=
  h.elim (fun hu ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v))
    (fun hv ↦ add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv))

private lemma mer_kappa_flip {u₁ v₁ u₂ v₂ c c₁ s₁ c₂ s₂ : ℝ}
    (hcs₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (hcs₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (h10 : u₁ * c₁ + v₁ * s₁ = 0) (h20 : u₂ * c₂ + v₂ * s₂ = 0) :
    c * (v₂ * c₂ - u₂ * s₂) * (u₁ * c₂ + v₁ * s₂) =
      -(c * (v₁ * c₁ - u₁ * s₁) * (u₂ * c₁ + v₂ * s₁)) := by
  set lam₁ := v₁ * c₁ - u₁ * s₁
  set lam₂ := v₂ * c₂ - u₂ * s₂
  have hu₁ : u₁ = lam₁ * (-s₁) := by
    dsimp [lam₁]
    calc u₁ = u₁ * (c₁ ^ 2 + s₁ ^ 2) - c₁ * (u₁ * c₁ + v₁ * s₁) := by rw [hcs₁, h10]; ring
      _ = (v₁ * c₁ - u₁ * s₁) * (-s₁) := by ring
  have hv₁ : v₁ = lam₁ * c₁ := by
    dsimp [lam₁]
    calc v₁ = v₁ * (c₁ ^ 2 + s₁ ^ 2) - s₁ * (u₁ * c₁ + v₁ * s₁) := by rw [hcs₁, h10]; ring
      _ = (v₁ * c₁ - u₁ * s₁) * c₁ := by ring
  have hu₂ : u₂ = lam₂ * (-s₂) := by
    dsimp [lam₂]
    calc u₂ = u₂ * (c₂ ^ 2 + s₂ ^ 2) - c₂ * (u₂ * c₂ + v₂ * s₂) := by rw [hcs₂, h20]; ring
      _ = (v₂ * c₂ - u₂ * s₂) * (-s₂) := by ring
  have hv₂ : v₂ = lam₂ * c₂ := by
    dsimp [lam₂]
    calc v₂ = v₂ * (c₂ ^ 2 + s₂ ^ 2) - s₂ * (u₂ * c₂ + v₂ * s₂) := by rw [hcs₂, h20]; ring
      _ = (v₂ * c₂ - u₂ * s₂) * c₂ := by ring
  rw [hu₁, hv₁, hu₂, hv₂]; dsimp [lam₁, lam₂]; ring

private lemma unit_plane_eq_pair_or {u₁ v₁ u₂ v₂ c₀ s₀ : ℝ}
    (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1)
    (hmem : meridianPlaneSet (-s₀) c₀ ∈
      ({meridianPlaneSet u₁ v₁, meridianPlaneSet u₂ v₂} : Set (Set ℝ³))) :
    (u₁ * c₀ + v₁ * s₀ = 0) ∨ (u₂ * c₀ + v₂ * s₀ = 0) := by
  have hcs' : -s₀ ≠ 0 ∨ c₀ ≠ 0 := by
    by_contra! h0
    have : c₀ ^ 2 + s₀ ^ 2 = 0 := by rw [h0.2, show s₀ = 0 by linarith [h0.1]]; ring
    linarith
  rcases hmem with h1eq | h2eq
  · left
    obtain ⟨_, _, hu, hv⟩ := (meridianPlaneSet_eq_iff hcs' h₁).mp h1eq
    rw [hu, hv]; ring
  · right
    obtain ⟨_, _, hu, hv⟩ := (meridianPlaneSet_eq_iff hcs' h₂).mp h2eq
    rw [hu, hv]; ring

private lemma cyclic_four_angle_pairing {a : ℝ} (ha : 1 < a) {f K' : Poly3}
    {u₁ v₁ u₂ v₂ c : ℝ} (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0)
    (hne : meridianPlaneSet u₁ v₁ ≠ meridianPlaneSet u₂ v₂) (hc : c ≠ 0)
    (hf_eq : f = C c * meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂)
    {θ : Fin 4 → ℝ} (h01 : θ 0 < θ 1) (h12 : θ 1 < θ 2) (h23 : θ 2 < θ 3)
    (h30 : θ 3 < θ 0 + 2 * Real.pi)
    (hinv : ∀ i : Fin 4, IsInvariantMeridian a (cubicTorusField a f K' 0 0)
      (rayMeridian a (Real.cos (θ i)) (Real.sin (θ i))))
    (hpair : Pairwise fun i j : Fin 4 ↦
      rayMeridian a (Real.cos (θ i)) (Real.sin (θ i)) ≠
        rayMeridian a (Real.cos (θ j)) (Real.sin (θ j))) :
    (u₁ * Real.cos (θ 0) + v₁ * Real.sin (θ 0) = 0 ∧
        u₁ * Real.cos (θ 2) + v₁ * Real.sin (θ 2) = 0 ∧
        u₂ * Real.cos (θ 1) + v₂ * Real.sin (θ 1) = 0 ∧
        u₂ * Real.cos (θ 3) + v₂ * Real.sin (θ 3) = 0) ∨
      (u₂ * Real.cos (θ 0) + v₂ * Real.sin (θ 0) = 0 ∧
        u₂ * Real.cos (θ 2) + v₂ * Real.sin (θ 2) = 0 ∧
        u₁ * Real.cos (θ 1) + v₁ * Real.sin (θ 1) = 0 ∧
        u₁ * Real.cos (θ 3) + v₁ * Real.sin (θ 3) = 0) := by
  have hcs (i : Fin 4) : Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ i)
  have hf_deg : f.totalDegree ≤ 2 := by
    rw [hf_eq]
    refine (totalDegree_mul _ _).trans ?_
    have hL12 : (C c * meridianPlanePoly u₁ v₁).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C,
          (isHomogeneous_meridianPlanePoly u₁ v₁).totalDegree (meridianPlanePoly_ne_zero h₁)])
    have hL2 : (meridianPlanePoly u₂ v₂).totalDegree = 1 :=
      (isHomogeneous_meridianPlanePoly u₂ v₂).totalDegree (meridianPlanePoly_ne_zero h₂)
    omega
  have heqP :=
    (invariantMeridianPlaneSets_cubicTorusField_eq_pair_iff a hf_deg K' 0 0 h₁ h₂ hne).mpr
      ⟨⟨c, hc, hf_eq⟩, rfl, rfl⟩
  have hzero_or (i : Fin 4) :
      (u₁ * Real.cos (θ i) + v₁ * Real.sin (θ i) = 0) ∨
        (u₂ * Real.cos (θ i) + v₂ * Real.sin (θ i) = 0) := by
    have hp := (isInvariantMeridian_rayMeridian_iff ha (hcs i)).mp (hinv i)
    have hp_set : IsInvariantMeridianPlaneSet (cubicTorusField a f K' 0 0)
        (meridianPlaneSet (-Real.sin (θ i)) (Real.cos (θ i))) :=
      (isInvariantMeridianPlaneSet_meridianPlaneSet_iff (isInvariantMeridianPlane_iff.mp hp).1).mpr
        hp
    have hmem : meridianPlaneSet (-Real.sin (θ i)) (Real.cos (θ i)) ∈
        ({meridianPlaneSet u₁ v₁, meridianPlaneSet u₂ v₂} : Set (Set ℝ³)) := by
      rw [← heqP]; exact hp_set
    exact unit_plane_eq_pair_or h₁ h₂ (hcs i) hmem
  have hθ_lt : ∀ {x y : Fin 4}, x < y → θ x < θ y ∧ θ y < θ x + 2 * Real.pi := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : x < y := hxy
    interval_cases x <;> interval_cases y <;> try omega
    · change θ 0 < θ 1 ∧ θ 1 < θ 0 + 2 * Real.pi; exact ⟨h01, by linarith⟩
    · change θ 0 < θ 2 ∧ θ 2 < θ 0 + 2 * Real.pi; exact ⟨h01.trans h12, by linarith⟩
    · change θ 0 < θ 3 ∧ θ 3 < θ 0 + 2 * Real.pi; exact ⟨(h01.trans h12).trans h23, h30⟩
    · change θ 1 < θ 2 ∧ θ 2 < θ 1 + 2 * Real.pi; exact ⟨h12, by linarith⟩
    · change θ 1 < θ 3 ∧ θ 3 < θ 1 + 2 * Real.pi; exact ⟨h12.trans h23, by linarith⟩
    · change θ 2 < θ 3 ∧ θ 3 < θ 2 + 2 * Real.pi; exact ⟨h23, by linarith⟩
  have hcount : ∀ (u v : ℝ), (u ≠ 0 ∨ v ≠ 0) →
      ∀ (i j k : Fin 4), i < j → j < k →
        u * Real.cos (θ i) + v * Real.sin (θ i) = 0 →
        u * Real.cos (θ j) + v * Real.sin (θ j) = 0 →
        u * Real.cos (θ k) + v * Real.sin (θ k) = 0 → False := by
    intro u v huv i j k hij hjk hi hj hk
    have hj_eq := cos_sin_eq_of_unit_plane_same_arc (hθ_lt hij).1 (hθ_lt hij).2 hi hj huv
    have hk_eq := cos_sin_eq_of_unit_plane_same_arc (hθ_lt (hij.trans hjk)).1
      (hθ_lt (hij.trans hjk)).2 hi hk huv
    linarith [(hθ_lt hjk).1]
  have hopp_mem : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧
      Real.cos (θ j) = -Real.cos (θ i) ∧ Real.sin (θ j) = -Real.sin (θ i) := fun i ↦ by
    set χ := cubicTorusField a f K' 0 0
    have hfinP : {H | IsInvariantMeridianPlaneSet χ H}.Finite := by
      rw [heqP]; exact Set.toFinite _
    have hcardM : {N | IsInvariantMeridian a χ N}.ncard = 4 := by
      rw [ncard_invariantMeridians_eq_two_mul_planes ha hfinP, heqP, Set.ncard_pair hne]
    let Mfun : Fin 4 → Set ℝ³ := fun k ↦ rayMeridian a (Real.cos (θ k)) (Real.sin (θ k))
    have hfinN : {N | IsInvariantMeridian a χ N}.Finite :=
      (finite_invariantMeridians_iff_meridianExtacticPoly_ne_zero ha χ).mpr
        ((finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero χ).mp hfinP)
    have hset_eq : {N | IsInvariantMeridian a χ N} = Set.range Mfun := by
      refine (Set.eq_of_subset_of_ncard_le ?_ ?_ hfinN).symm
      · rintro _ ⟨k, rfl⟩; exact hinv k
      · have hinj : Function.Injective Mfun := fun a b hab ↦
          by_contra fun hne_ab ↦ hpair hne_ab hab
        rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin, hcardM]
    have hcs_opp : (-Real.cos (θ i)) ^ 2 + (-Real.sin (θ i)) ^ 2 = 1 := by
      linear_combination hcs i
    have hinv_opp :
        IsInvariantMeridian a χ (rayMeridian a (-Real.cos (θ i)) (-Real.sin (θ i))) := by
      rw [isInvariantMeridian_rayMeridian_iff ha hcs_opp]
      have horig := (isInvariantMeridian_rayMeridian_iff ha (hcs i)).mp (hinv i)
      simpa using horig.smul (lam := -1) (by norm_num)
    have hmem_opp : rayMeridian a (-Real.cos (θ i)) (-Real.sin (θ i)) ∈ Set.range Mfun := by
      rw [← hset_eq]; exact hinv_opp
    obtain ⟨j, hj⟩ := hmem_opp
    obtain ⟨hcj, hsj⟩ := rayMeridian_inj ha (hcs j) hcs_opp hj
    refine ⟨j, fun hij ↦ ?_, hcj, hsj⟩
    subst hij
    have h0cos : Real.cos (θ j) = 0 := by linarith
    have h0sin : Real.sin (θ j) = 0 := by linarith
    linarith [hcs j, show Real.cos (θ j) ^ 2 + Real.sin (θ j) ^ 2 = 0 by rw [h0cos, h0sin]; ring]
  have hopp_pair : ∀ (u v : ℝ) (i j : Fin 4),
      Real.cos (θ j) = -Real.cos (θ i) → Real.sin (θ j) = -Real.sin (θ i) →
      u * Real.cos (θ i) + v * Real.sin (θ i) = 0 →
      u * Real.cos (θ j) + v * Real.sin (θ j) = 0 := fun u v i j hcj hsj h ↦ by
    rw [hcj, hsj]; linear_combination -h
  rcases hzero_or 0 with h10 | h20
  · obtain ⟨j₀, hj₀_ne, hcj₀, hsj₀⟩ := hopp_mem 0
    have h1j₀ := hopp_pair u₁ v₁ 0 j₀ hcj₀ hsj₀ h10
    have hother1 : ∀ k : Fin 4, k ≠ 0 → k ≠ j₀ → u₂ * Real.cos (θ k) + v₂ * Real.sin (θ k) = 0 := by
      intro k hk0 hkj
      refine (hzero_or k).resolve_left fun h1k ↦ ?_
      rcases lt_trichotomy k j₀ with hlt | rfl | hgt
      · exact hcount u₁ v₁ h₁ 0 k j₀ (Fin.pos_of_ne_zero hk0) hlt h10 h1k h1j₀
      · exact hkj rfl
      · exact hcount u₁ v₁ h₁ 0 j₀ k (Fin.pos_of_ne_zero hj₀_ne) hgt h10 h1j₀ h1k
    have hj₀_eq2 : j₀ = 2 := by
      fin_cases j₀
      · exact absurd rfl hj₀_ne
      · have h22 := hother1 2 (by decide) (by decide)
        have h23' := hother1 3 (by decide) (by decide)
        have h2eq := cos_sin_eq_of_unit_plane_same_arc h23 (by linarith) h22 h23' h₂
        have h1eq := cos_sin_eq_of_unit_plane_same_arc h01 (by linarith) h10 h1j₀ h₁
        linarith
      · rfl
      · have h21 := hother1 1 (by decide) (by decide)
        have h22 := hother1 2 (by decide) (by decide)
        have h12_eq := cos_sin_eq_of_unit_plane_same_arc h12 (by linarith) h21 h22 h₂
        have h03_eq := cos_sin_eq_of_unit_plane_same_arc
          (h01.trans (h12.trans h23)) h30 h10 h1j₀ h₁
        linarith
    subst hj₀_eq2
    exact Or.inl ⟨h10, h1j₀, hother1 1 (by decide) (by decide), hother1 3 (by decide) (by decide)⟩
  · obtain ⟨j₀, hj₀_ne, hcj₀, hsj₀⟩ := hopp_mem 0
    have h2j₀ := hopp_pair u₂ v₂ 0 j₀ hcj₀ hsj₀ h20
    have hother2 : ∀ k : Fin 4, k ≠ 0 → k ≠ j₀ → u₁ * Real.cos (θ k) + v₁ * Real.sin (θ k) = 0 := by
      intro k hk0 hkj
      refine (hzero_or k).resolve_right fun h2k ↦ ?_
      rcases lt_trichotomy k j₀ with hlt | rfl | hgt
      · exact hcount u₂ v₂ h₂ 0 k j₀ (Fin.pos_of_ne_zero hk0) hlt h20 h2k h2j₀
      · exact hkj rfl
      · exact hcount u₂ v₂ h₂ 0 j₀ k (Fin.pos_of_ne_zero hj₀_ne) hgt h20 h2j₀ h2k
    have hj₀_eq2 : j₀ = 2 := by
      fin_cases j₀
      · exact absurd rfl hj₀_ne
      · have h12' := hother2 2 (by decide) (by decide)
        have h13' := hother2 3 (by decide) (by decide)
        have h2eq := cos_sin_eq_of_unit_plane_same_arc h23 (by linarith) h12' h13' h₁
        have h1eq := cos_sin_eq_of_unit_plane_same_arc h01 (by linarith) h20 h2j₀ h₂
        linarith
      · rfl
      · have h11' := hother2 1 (by decide) (by decide)
        have h12' := hother2 2 (by decide) (by decide)
        have h12_eq := cos_sin_eq_of_unit_plane_same_arc h12 (by linarith) h11' h12' h₁
        have h03_eq := cos_sin_eq_of_unit_plane_same_arc
          (h01.trans (h12.trans h23)) h30 h20 h2j₀ h₂
        linarith
    subst hj₀_eq2
    exact Or.inr ⟨h20, h2j₀, hother2 1 (by decide) (by decide), hother2 3 (by decide) (by decide)⟩

/-! ### 2. Theorem 2.4 Alternating Orbital Stability -/

/-- For any cubic vector field `cubicTorusField a f K' β γ` (`1 < a`, `deg f ≤ 2`) with four
invariant meridians on which `K'` never vanishes, and for every strictly increasing cyclic angle
enumeration `θ 0 < θ 1 < θ 2 < θ 3 < θ 0 + 2 * π` of the four invariant meridians, all four
invariant meridians are limit cycles and consecutive meridians alternate between orbital asymptotic
stability and orbital instability. -/
theorem four_invariantMeridians_alternating_stability {a : ℝ} (ha : 1 < a)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f.totalDegree ≤ 2) (K' : MvPolynomial (Fin 3) ℝ)
    (β γ : ℝ)
    (hfin : {M | IsInvariantMeridian a (cubicTorusField a f K' β γ) M}.Finite)
    (hcard : {M | IsInvariantMeridian a (cubicTorusField a f K' β γ) M}.ncard = 4)
    (hK : ∀ M, IsInvariantMeridian a (cubicTorusField a f K' β γ) M →
      ∀ p ∈ M, MvPolynomial.evalEuclidean K' p ≠ 0) :
    (∀ (θ : Fin 4 → ℝ), θ 0 < θ 1 → θ 1 < θ 2 → θ 2 < θ 3 → θ 3 < θ 0 + 2 * Real.pi →
      (∀ i : Fin 4, IsInvariantMeridian a (cubicTorusField a f K' β γ)
        (rayMeridian a (Real.cos (θ i)) (Real.sin (θ i)))) →
      Pairwise (fun i j : Fin 4 ↦
        rayMeridian a (Real.cos (θ i)) (Real.sin (θ i)) ≠
          rayMeridian a (Real.cos (θ j)) (Real.sin (θ j))) →
      let v := MvPolynomial.realPolyVecField (cubicTorusField a f K' β γ)
      let M : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)) :=
        fun i ↦ rayMeridian a (Real.cos (θ i)) (Real.sin (θ i))
      (∀ i : Fin 4, Dynamics.IsLimitCycleIn v (torusSet a) (M i)) ∧
      ((Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (M 0) ∧
        Dynamics.IsOrbitallyUnstableIn v (torusSet a) (M 1) ∧
        Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (M 2) ∧
        Dynamics.IsOrbitallyUnstableIn v (torusSet a) (M 3)) ∨
       (Dynamics.IsOrbitallyUnstableIn v (torusSet a) (M 0) ∧
        Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (M 1) ∧
        Dynamics.IsOrbitallyUnstableIn v (torusSet a) (M 2) ∧
        Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (M 3)))) ∧
    (∃ (θ : Fin 4 → ℝ), θ 0 < θ 1 ∧ θ 1 < θ 2 ∧ θ 2 < θ 3 ∧ θ 3 < θ 0 + 2 * Real.pi ∧
      (∀ i : Fin 4, IsInvariantMeridian a (cubicTorusField a f K' β γ)
        (rayMeridian a (Real.cos (θ i)) (Real.sin (θ i)))) ∧
      Pairwise (fun i j : Fin 4 ↦
        rayMeridian a (Real.cos (θ i)) (Real.sin (θ i)) ≠
          rayMeridian a (Real.cos (θ j)) (Real.sin (θ j))) ∧
      let v := MvPolynomial.realPolyVecField (cubicTorusField a f K' β γ)
      let M : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)) :=
        fun i ↦ rayMeridian a (Real.cos (θ i)) (Real.sin (θ i))
      {N | IsInvariantMeridian a (cubicTorusField a f K' β γ) N} = Set.range M ∧
      (∀ i : Fin 4, Dynamics.IsLimitCycleIn v (torusSet a) (M i)) ∧
      Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (M 0) ∧
      Dynamics.IsOrbitallyUnstableIn v (torusSet a) (M 1) ∧
      Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (M 2) ∧
      Dynamics.IsOrbitallyUnstableIn v (torusSet a) (M 3)) := by
  have hlc_all : ∀ N, IsInvariantMeridian a (cubicTorusField a f K' β γ) N →
      IsLimitCycleIn (realPolyVecField (cubicTorusField a f K' β γ)) (torusSet a) N :=
    (four_invariantMeridians_isLimitCycleIn_iff ha hf K' β γ hfin hcard).mpr hK
  obtain ⟨u₁, v₁, u₂, v₂, c, h₁, h₂, hne, hc, hf_eq, rfl, rfl, _⟩ :=
    extract_four_meridian_data ha hf hfin hcard
  have hall_cyc : ∀ (θ : Fin 4 → ℝ), θ 0 < θ 1 → θ 1 < θ 2 → θ 2 < θ 3 →
      θ 3 < θ 0 + 2 * Real.pi →
      (∀ i : Fin 4, IsInvariantMeridian a (cubicTorusField a f K' 0 0)
        (rayMeridian a (Real.cos (θ i)) (Real.sin (θ i)))) →
      Pairwise (fun i j : Fin 4 ↦
        rayMeridian a (Real.cos (θ i)) (Real.sin (θ i)) ≠
          rayMeridian a (Real.cos (θ j)) (Real.sin (θ j))) →
      let v := MvPolynomial.realPolyVecField (cubicTorusField a f K' 0 0)
      let M : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)) :=
        fun i ↦ rayMeridian a (Real.cos (θ i)) (Real.sin (θ i))
      (∀ i : Fin 4, Dynamics.IsLimitCycleIn v (torusSet a) (M i)) ∧
      ((Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (M 0) ∧
        Dynamics.IsOrbitallyUnstableIn v (torusSet a) (M 1) ∧
        Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (M 2) ∧
        Dynamics.IsOrbitallyUnstableIn v (torusSet a) (M 3)) ∨
       (Dynamics.IsOrbitallyUnstableIn v (torusSet a) (M 0) ∧
        Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (M 1) ∧
        Dynamics.IsOrbitallyUnstableIn v (torusSet a) (M 2) ∧
        Dynamics.IsOrbitallyAsymptoticallyStableIn v (torusSet a) (M 3))) := by
    intro θ h01 h12 h23 h30 hinv hpair
    dsimp only
    refine ⟨fun i ↦ hlc_all _ (hinv i), ?_⟩
    have hcs (i : Fin 4) : Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (θ i)
    have hper (i : Fin 4) := (hlc_all _ (hinv i)).isPeriodicOrbitIn
    rcases cyclic_four_angle_pairing ha h₁ h₂ hne hc hf_eq h01 h12 h23 h30 hinv hpair with
        ⟨hz0, hz2, hz1, hz3⟩ | ⟨hz0, hz2, hz1, hz3⟩
    · have hκ0_ne := plane_kappa_ne_zero h₁ h₂ hne hc (hcs 0) hz0
      have h2eq : θ 2 = θ 0 + Real.pi :=
        cos_sin_eq_of_unit_plane_same_arc (h01.trans h12) (by linarith) hz0 hz2 h₁
      have hκ2_eq : c * (v₁ * Real.cos (θ 2) - u₁ * Real.sin (θ 2)) *
            (u₂ * Real.cos (θ 2) + v₂ * Real.sin (θ 2)) =
          c * (v₁ * Real.cos (θ 0) - u₁ * Real.sin (θ 0)) *
            (u₂ * Real.cos (θ 0) + v₂ * Real.sin (θ 0)) := by
        rw [h2eq, Real.cos_add_pi, Real.sin_add_pi]; ring
      have hκ1_eq := mer_kappa_flip (c := c) (hcs 0) (hcs 1) hz0 hz1
      have hκ3_eq := mer_kappa_flip (c := c) (hcs 0) (hcs 3) hz0 hz3
      have hf_swap : f = C c * meridianPlanePoly u₂ v₂ * meridianPlanePoly u₁ v₁ := by
        rw [hf_eq]; ring
      rcases lt_or_gt_of_ne hκ0_ne with hneg | hpos
      · right
        refine ⟨isOrbitallyUnstableIn_of_neg_kappa ha (hcs 0) (hper 0) hf_eq hz0 hneg,
          isOrbitallyAsymptoticallyStableIn_of_pos_kappa ha (hcs 1) (hper 1) hf_swap hz1
            (by linarith),
          isOrbitallyUnstableIn_of_neg_kappa ha (hcs 2) (hper 2) hf_eq hz2 (by linarith),
          isOrbitallyAsymptoticallyStableIn_of_pos_kappa ha (hcs 3) (hper 3) hf_swap hz3
            (by linarith)⟩
      · left
        refine ⟨isOrbitallyAsymptoticallyStableIn_of_pos_kappa ha (hcs 0) (hper 0) hf_eq hz0 hpos,
          isOrbitallyUnstableIn_of_neg_kappa ha (hcs 1) (hper 1) hf_swap hz1 (by linarith),
          isOrbitallyAsymptoticallyStableIn_of_pos_kappa ha (hcs 2) (hper 2) hf_eq hz2
            (by linarith),
          isOrbitallyUnstableIn_of_neg_kappa ha (hcs 3) (hper 3) hf_swap hz3 (by linarith)⟩
    · have hf_swap : f = C c * meridianPlanePoly u₂ v₂ * meridianPlanePoly u₁ v₁ := by
        rw [hf_eq]; ring
      have hκ0_ne := plane_kappa_ne_zero h₂ h₁ hne.symm hc (hcs 0) hz0
      have h2eq : θ 2 = θ 0 + Real.pi :=
        cos_sin_eq_of_unit_plane_same_arc (h01.trans h12) (by linarith) hz0 hz2 h₂
      have hκ2_eq : c * (v₂ * Real.cos (θ 2) - u₂ * Real.sin (θ 2)) *
            (u₁ * Real.cos (θ 2) + v₁ * Real.sin (θ 2)) =
          c * (v₂ * Real.cos (θ 0) - u₂ * Real.sin (θ 0)) *
            (u₁ * Real.cos (θ 0) + v₁ * Real.sin (θ 0)) := by
        rw [h2eq, Real.cos_add_pi, Real.sin_add_pi]; ring
      have hκ1_eq := mer_kappa_flip (c := c) (hcs 0) (hcs 1) hz0 hz1
      have hκ3_eq := mer_kappa_flip (c := c) (hcs 0) (hcs 3) hz0 hz3
      rcases lt_or_gt_of_ne hκ0_ne with hneg | hpos
      · right
        refine ⟨isOrbitallyUnstableIn_of_neg_kappa ha (hcs 0) (hper 0) hf_swap hz0 hneg,
          isOrbitallyAsymptoticallyStableIn_of_pos_kappa ha (hcs 1) (hper 1) hf_eq hz1
            (by linarith),
          isOrbitallyUnstableIn_of_neg_kappa ha (hcs 2) (hper 2) hf_swap hz2 (by linarith),
          isOrbitallyAsymptoticallyStableIn_of_pos_kappa ha (hcs 3) (hper 3) hf_eq hz3
            (by linarith)⟩
      · left
        refine ⟨isOrbitallyAsymptoticallyStableIn_of_pos_kappa ha (hcs 0) (hper 0) hf_swap hz0 hpos,
          isOrbitallyUnstableIn_of_neg_kappa ha (hcs 1) (hper 1) hf_eq hz1 (by linarith),
          isOrbitallyAsymptoticallyStableIn_of_pos_kappa ha (hcs 2) (hper 2) hf_swap hz2
            (by linarith),
          isOrbitallyUnstableIn_of_neg_kappa ha (hcs 3) (hper 3) hf_eq hz3 (by linarith)⟩
  refine ⟨hall_cyc, ?_⟩
  set d₁ := Real.sqrt (u₁ ^ 2 + v₁ ^ 2)
  set d₂ := Real.sqrt (u₂ ^ 2 + v₂ ^ 2)
  set c₁ := -v₁ / d₁; set s₁ := u₁ / d₁
  have hcs₁ : c₁ ^ 2 + s₁ ^ 2 = 1 := by
    dsimp [c₁, s₁]; rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (sq_add_sq_pos h₁).le,
      show (-v₁) ^ 2 + u₁ ^ 2 = u₁ ^ 2 + v₁ ^ 2 by ring, div_self (sq_add_sq_pos h₁).ne']
  have h10 : u₁ * c₁ + v₁ * s₁ = 0 := by dsimp [c₁, s₁]; ring
  set w₂₀ := -v₂ / d₂; set y₂₀ := u₂ / d₂
  have hcs₂₀ : w₂₀ ^ 2 + y₂₀ ^ 2 = 1 := by
    dsimp [w₂₀, y₂₀]; rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (sq_add_sq_pos h₂).le,
      show (-v₂) ^ 2 + u₂ ^ 2 = u₂ ^ 2 + v₂ ^ 2 by ring, div_self (sq_add_sq_pos h₂).ne']
  have hcross_ne : -s₁ * w₂₀ + c₁ * y₂₀ ≠ 0 := by
    intro h0
    have h20₀ : u₂ * w₂₀ + v₂ * y₂₀ = 0 := by dsimp [w₂₀, y₂₀]; ring
    have hrot : (c₁ * w₂₀ + s₁ * y₂₀) ^ 2 + (-s₁ * w₂₀ + c₁ * y₂₀) ^ 2 = 1 := by
      calc _ = (c₁ ^ 2 + s₁ ^ 2) * (w₂₀ ^ 2 + y₂₀ ^ 2) := by ring
        _ = 1 := by rw [hcs₁, hcs₂₀, mul_one]
    rw [h0] at hrot
    have hdot_sq : (c₁ * w₂₀ + s₁ * y₂₀) ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hdot_sq with hd1 | hd1
    · have hwc : w₂₀ = c₁ := by
        calc w₂₀ = (c₁ ^ 2 + s₁ ^ 2) * w₂₀ := by rw [hcs₁, one_mul]
          _ = c₁ * (c₁ * w₂₀ + s₁ * y₂₀) - s₁ * (-s₁ * w₂₀ + c₁ * y₂₀) := by ring
          _ = c₁ := by rw [hd1, h0]; ring
      have hyc : y₂₀ = s₁ := by
        calc y₂₀ = (c₁ ^ 2 + s₁ ^ 2) * y₂₀ := by rw [hcs₁, one_mul]
          _ = s₁ * (c₁ * w₂₀ + s₁ * y₂₀) + c₁ * (-s₁ * w₂₀ + c₁ * y₂₀) := by ring
          _ = s₁ := by rw [hd1, h0]; ring
      have h2_c1 : u₂ * c₁ + v₂ * s₁ = 0 := by rw [← hwc, ← hyc]; exact h20₀
      exact plane_kappa_ne_zero h₁ h₂ hne hc hcs₁ h10 (by rw [h2_c1, mul_zero])
    · have hwc : w₂₀ = -c₁ := by
        calc w₂₀ = (c₁ ^ 2 + s₁ ^ 2) * w₂₀ := by rw [hcs₁, one_mul]
          _ = c₁ * (c₁ * w₂₀ + s₁ * y₂₀) - s₁ * (-s₁ * w₂₀ + c₁ * y₂₀) := by ring
          _ = -c₁ := by rw [hd1, h0]; ring
      have hyc : y₂₀ = -s₁ := by
        calc y₂₀ = (c₁ ^ 2 + s₁ ^ 2) * y₂₀ := by rw [hcs₁, one_mul]
          _ = s₁ * (c₁ * w₂₀ + s₁ * y₂₀) + c₁ * (-s₁ * w₂₀ + c₁ * y₂₀) := by ring
          _ = -s₁ := by rw [hd1, h0]; ring
      have h2_c1 : u₂ * c₁ + v₂ * s₁ = 0 := by
        calc u₂ * c₁ + v₂ * s₁ = -(u₂ * w₂₀ + v₂ * y₂₀) := by rw [hwc, hyc]; ring
          _ = 0 := by rw [h20₀, neg_zero]
      exact plane_kappa_ne_zero h₁ h₂ hne hc hcs₁ h10 (by rw [h2_c1, mul_zero])
  let c₂ := if 0 < -s₁ * w₂₀ + c₁ * y₂₀ then w₂₀ else -w₂₀
  let s₂ := if 0 < -s₁ * w₂₀ + c₁ * y₂₀ then y₂₀ else -y₂₀
  have hcs₂ : c₂ ^ 2 + s₂ ^ 2 = 1 := by
    dsimp [c₂, s₂]; split_ifs <;> linear_combination hcs₂₀
  have h20 : u₂ * c₂ + v₂ * s₂ = 0 := by
    dsimp [c₂, s₂]; split_ifs <;> [dsimp [w₂₀, y₂₀]; dsimp [w₂₀, y₂₀]] <;> ring
  have hcross_pos : 0 < -s₁ * c₂ + c₁ * s₂ := by
    dsimp [c₂, s₂]; split_ifs with hpos
    · exact hpos
    · have hlt := lt_of_le_of_ne (not_lt.mp hpos) hcross_ne; linarith
  let z₁ : ℂ := ⟨c₁, s₁⟩
  have hz₁_norm : ‖z₁‖ = 1 := by
    have hsq : ‖z₁‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; linarith
    exact (sq_eq_sq₀ (norm_nonneg z₁) zero_le_one).mp (by simpa using hsq)
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz₁_norm; norm_num at hz₁_norm
  let zδ : ℂ := ⟨c₁ * c₂ + s₁ * s₂, -s₁ * c₂ + c₁ * s₂⟩
  have hzδ_norm : ‖zδ‖ = 1 := by
    have hsq : ‖zδ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      calc _ = (c₁ ^ 2 + s₁ ^ 2) * (c₂ ^ 2 + s₂ ^ 2) := by ring
        _ = 1 := by rw [hcs₁, hcs₂, mul_one]
    exact (sq_eq_sq₀ (norm_nonneg zδ) zero_le_one).mp (by simpa using hsq)
  have hzδ_ne : zδ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hzδ_norm; norm_num at hzδ_norm
  let θ₁ : ℝ := z₁.arg
  let δθ : ℝ := zδ.arg
  have hcos_θ₁ : Real.cos θ₁ = c₁ := by
    have h := Complex.cos_arg hz₁_ne; rwa [hz₁_norm, div_one] at h
  have hsin_θ₁ : Real.sin θ₁ = s₁ := by have h := Complex.sin_arg z₁; rwa [hz₁_norm, div_one] at h
  have hcos_δθ : Real.cos δθ = c₁ * c₂ + s₁ * s₂ := by
    have h := Complex.cos_arg hzδ_ne; rwa [hzδ_norm, div_one] at h
  have hsin_δθ : Real.sin δθ = -s₁ * c₂ + c₁ * s₂ := by
    have h := Complex.sin_arg zδ; rwa [hzδ_norm, div_one] at h
  have hδθ_pos : 0 < δθ := by
    have hnn : 0 ≤ δθ := Complex.arg_nonneg_iff.mpr hcross_pos.le
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have him := (Complex.arg_eq_zero_iff.mp h0.symm).2
    change -s₁ * c₂ + c₁ * s₂ = 0 at him; linarith
  have hδθ_lt_pi : δθ < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hcross_pos.ne')
  have hcos_sum : Real.cos (θ₁ + δθ) = c₂ := by
    rw [Real.cos_add, hcos_θ₁, hsin_θ₁, hcos_δθ, hsin_δθ]
    calc c₁ * (c₁ * c₂ + s₁ * s₂) - s₁ * (-s₁ * c₂ + c₁ * s₂)
        = (c₁ ^ 2 + s₁ ^ 2) * c₂ := by ring
      _ = c₂ := by rw [hcs₁, one_mul]
  have hsin_sum : Real.sin (θ₁ + δθ) = s₂ := by
    rw [Real.sin_add, hsin_θ₁, hcos_θ₁, hcos_δθ, hsin_δθ]
    calc s₁ * (c₁ * c₂ + s₁ * s₂) + c₁ * (-s₁ * c₂ + c₁ * s₂)
        = (c₁ ^ 2 + s₁ ^ 2) * s₂ := by ring
      _ = s₂ := by rw [hcs₁, one_mul]
  let θ₀ : Fin 4 → ℝ := ![θ₁, θ₁ + δθ, θ₁ + Real.pi, θ₁ + δθ + Real.pi]
  have h01₀ : θ₀ 0 < θ₀ 1 := by dsimp [θ₀]; linarith
  have h12₀ : θ₀ 1 < θ₀ 2 := by dsimp [θ₀]; linarith
  have h23₀ : θ₀ 2 < θ₀ 3 := by dsimp [θ₀]; linarith
  have h30₀ : θ₀ 3 < θ₀ 0 + 2 * Real.pi := by dsimp [θ₀]; linarith
  have hcs_ne : ∀ {cx sx : ℝ}, cx ^ 2 + sx ^ 2 = 1 → -sx ≠ 0 ∨ cx ≠ 0 := fun {cx sx} hcsx ↦ by
    by_contra! h0
    have : cx ^ 2 + sx ^ 2 = 0 := by rw [h0.2, show sx = 0 by linarith [h0.1]]; ring
    linarith
  have hd_dvd : ∀ {u v cx sx : ℝ}, (u ≠ 0 ∨ v ≠ 0) → cx ^ 2 + sx ^ 2 = 1 →
      u * cx + v * sx = 0 → meridianPlanePoly (-sx) cx ∣ meridianPlanePoly u v := by
    intro u v cx sx huv hcsx hperp
    set lam := v * cx - u * sx
    have hlam : lam ≠ 0 := by
      intro h0
      have hsq : (u * cx + v * sx) ^ 2 + lam ^ 2 = u ^ 2 + v ^ 2 := by
        dsimp [lam]; linear_combination (u ^ 2 + v ^ 2) * hcsx
      rw [hperp, h0] at hsq; linarith [sq_add_sq_pos huv]
    have hu : u = lam * (-sx) := by
      dsimp [lam]
      calc u = u * (cx ^ 2 + sx ^ 2) - cx * (u * cx + v * sx) := by rw [hcsx, hperp]; ring
        _ = (v * cx - u * sx) * (-sx) := by ring
    have hv : v = lam * cx := by
      dsimp [lam]
      calc v = v * (cx ^ 2 + sx ^ 2) - sx * (u * cx + v * sx) := by rw [hcsx, hperp]; ring
        _ = (v * cx - u * sx) * cx := by ring
    refine ⟨C lam, ?_⟩
    rw [meridianPlanePoly_def, meridianPlanePoly_def, hu, hv, map_mul, map_mul]; ring
  have hinv₀ : ∀ i : Fin 4, IsInvariantMeridian a (cubicTorusField a f K' 0 0)
      (rayMeridian a (Real.cos (θ₀ i)) (Real.sin (θ₀ i))) := fun i ↦ by
    have hcs_i := Real.cos_sq_add_sin_sq (θ₀ i)
    rw [isInvariantMeridian_rayMeridian_iff ha hcs_i,
      isInvariantMeridianPlane_cubicTorusField_zero_zero_iff a f K' (hcs_ne hcs_i), hf_eq]
    have hdiv_or : (u₁ * Real.cos (θ₀ i) + v₁ * Real.sin (θ₀ i) = 0) ∨
        (u₂ * Real.cos (θ₀ i) + v₂ * Real.sin (θ₀ i) = 0) := by
      fin_cases i
      · left; simpa [θ₀, hcos_θ₁, hsin_θ₁] using h10
      · right; simpa [θ₀, hcos_sum, hsin_sum] using h20
      · left; dsimp [θ₀]; rw [Real.cos_add_pi, Real.sin_add_pi, hcos_θ₁, hsin_θ₁]
        linear_combination -h10
      · right; dsimp [θ₀]; rw [Real.cos_add_pi, Real.sin_add_pi, hcos_sum, hsin_sum]
        linear_combination -h20
    rcases hdiv_or with h1i | h2i
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hd_dvd h₁ hcs_i h1i) _) _
    · exact dvd_mul_of_dvd_right (hd_dvd h₂ hcs_i h2i) _
  have hpair_of_order : ∀ (ψ : Fin 4 → ℝ),
      ψ 0 < ψ 1 → ψ 1 < ψ 2 → ψ 2 < ψ 3 → ψ 3 < ψ 0 + 2 * Real.pi →
      Pairwise fun i j : Fin 4 ↦
        rayMeridian a (Real.cos (ψ i)) (Real.sin (ψ i)) ≠
          rayMeridian a (Real.cos (ψ j)) (Real.sin (ψ j)) := by
    intro ψ h01 h12 h23 h30 i j hij heq
    obtain ⟨hc_eq, hs_eq⟩ :=
      rayMeridian_inj ha (Real.cos_sq_add_sin_sq (ψ i)) (Real.cos_sq_add_sin_sq (ψ j)) heq
    have hd_lt : ∀ {x y : Fin 4}, x < y → ψ x < ψ y ∧ ψ y < ψ x + 2 * Real.pi := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hxy' : x < y := hxy
      interval_cases x <;> interval_cases y <;> try omega
      · change ψ 0 < ψ 1 ∧ ψ 1 < ψ 0 + 2 * Real.pi; exact ⟨h01, by linarith⟩
      · change ψ 0 < ψ 2 ∧ ψ 2 < ψ 0 + 2 * Real.pi; exact ⟨h01.trans h12, by linarith⟩
      · change ψ 0 < ψ 3 ∧ ψ 3 < ψ 0 + 2 * Real.pi; exact ⟨(h01.trans h12).trans h23, h30⟩
      · change ψ 1 < ψ 2 ∧ ψ 2 < ψ 1 + 2 * Real.pi; exact ⟨h12, by linarith⟩
      · change ψ 1 < ψ 3 ∧ ψ 3 < ψ 1 + 2 * Real.pi; exact ⟨h12.trans h23, by linarith⟩
      · change ψ 2 < ψ 3 ∧ ψ 3 < ψ 2 + 2 * Real.pi; exact ⟨h23, by linarith⟩
    have hdiff_false : ∀ {x y : Fin 4}, x < y →
        Real.cos (ψ x) = Real.cos (ψ y) → Real.sin (ψ x) = Real.sin (ψ y) → False :=
      fun {x y} hxy hcx hsx ↦ by
        have hs0 : Real.sin (ψ y - ψ x) = 0 := by rw [Real.sin_sub, hcx, hsx]; ring
        have hc1 : Real.cos (ψ y - ψ x) = 1 := by
          rw [Real.cos_sub, hcx, hsx]; linear_combination Real.cos_sq_add_sin_sq (ψ y)
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs0
        have h1 := (hd_lt hxy).1
        have h2 := (hd_lt hxy).2
        have hk_gt : (0 : ℤ) < k := Int.cast_pos.mp ((mul_pos_iff.mp (by linarith :
          0 < (k : ℝ) * Real.pi)).elim (fun h ↦ h.1) (fun h ↦ absurd Real.pi_pos h.2.not_gt))
        have hk_lt : k < 2 := by
          have : (k : ℝ) * Real.pi < 2 * Real.pi := by linarith
          exact_mod_cast (mul_lt_mul_iff_left₀ Real.pi_pos).mp this
        have hk1 : k = 1 := by omega
        rw [hk1, Int.cast_one, one_mul] at hk
        rw [← hk, Real.cos_pi] at hc1; norm_num at hc1
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hdiff_false hlt hc_eq hs_eq
    · exact hij rfl
    · exact hdiff_false hgt hc_eq.symm hs_eq.symm
  have hpair₀ := hpair_of_order θ₀ h01₀ h12₀ h23₀ h30₀
  have hrange_eq : ∀ (ψ : Fin 4 → ℝ),
      (∀ i : Fin 4, IsInvariantMeridian a (cubicTorusField a f K' 0 0)
        (rayMeridian a (Real.cos (ψ i)) (Real.sin (ψ i)))) →
      Pairwise (fun i j : Fin 4 ↦
        rayMeridian a (Real.cos (ψ i)) (Real.sin (ψ i)) ≠
          rayMeridian a (Real.cos (ψ j)) (Real.sin (ψ j))) →
      {N | IsInvariantMeridian a (cubicTorusField a f K' 0 0) N} =
        Set.range (fun i ↦ rayMeridian a (Real.cos (ψ i)) (Real.sin (ψ i))) := by
    intro ψ hψ_inv hψ_pair
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ hfin).symm
    · rintro _ ⟨i, rfl⟩; exact hψ_inv i
    · have hinj : Function.Injective (fun i ↦ rayMeridian a (Real.cos (ψ i)) (Real.sin (ψ i))) :=
        fun a b hab ↦ by_contra fun hne_ab ↦ hψ_pair hne_ab hab
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin, hcard]
  obtain ⟨hlc₀, hor₀⟩ := hall_cyc θ₀ h01₀ h12₀ h23₀ h30₀ hinv₀ hpair₀
  rcases hor₀ with ⟨hs0, hu1, hs2, hu3⟩ | ⟨hu0, hs1, hu2, hs3⟩
  · exact ⟨θ₀, h01₀, h12₀, h23₀, h30₀, hinv₀, hpair₀,
      hrange_eq θ₀ hinv₀ hpair₀, hlc₀, hs0, hu1, hs2, hu3⟩
  · let θ' : Fin 4 → ℝ := ![θ₀ 1, θ₀ 2, θ₀ 3, θ₀ 0 + 2 * Real.pi]
    have h01' : θ' 0 < θ' 1 := h12₀
    have h12' : θ' 1 < θ' 2 := h23₀
    have h23' : θ' 2 < θ' 3 := h30₀
    have h30' : θ' 3 < θ' 0 + 2 * Real.pi := by dsimp [θ']; linarith
    have hM_shift : ∀ i : Fin 4,
        rayMeridian a (Real.cos (θ' i)) (Real.sin (θ' i)) =
          rayMeridian a (Real.cos (θ₀ (i + 1))) (Real.sin (θ₀ (i + 1))) := fun i ↦ by
      fin_cases i
      · rfl
      · rfl
      · rfl
      · change rayMeridian a (Real.cos (θ₀ 0 + 2 * Real.pi)) (Real.sin (θ₀ 0 + 2 * Real.pi)) =
          rayMeridian a (Real.cos (θ₀ 0)) (Real.sin (θ₀ 0))
        simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hinv' : ∀ i : Fin 4, IsInvariantMeridian a (cubicTorusField a f K' 0 0)
        (rayMeridian a (Real.cos (θ' i)) (Real.sin (θ' i))) := fun i ↦ by
      rw [hM_shift i]; exact hinv₀ (i + 1)
    have hpair' := hpair_of_order θ' h01' h12' h23' h30'
    have hlc' : ∀ i : Fin 4, IsLimitCycleIn (realPolyVecField (cubicTorusField a f K' 0 0))
        (torusSet a) (rayMeridian a (Real.cos (θ' i)) (Real.sin (θ' i))) := fun i ↦ by
      rw [hM_shift i]; exact hlc₀ (i + 1)
    refine ⟨θ', h01', h12', h23', h30', hinv', hpair', hrange_eq θ' hinv' hpair', hlc',
      ?_, ?_, ?_, ?_⟩
    · dsimp only; exact hs1
    · dsimp only; exact hu2
    · dsimp only; exact hs3
    · dsimp only; rw [hM_shift 3]; exact hu0

end Papers.arxiv_2401_07843
