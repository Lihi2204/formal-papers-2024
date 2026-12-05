module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Schulz, "Banach algebra mappings
   preserving the invertibility of linear pencils", arXiv:2402.03950,
   https://arxiv.org/abs/2402.03950, DOI: https://doi.org/10.1016/j.laa.2024.03.017. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.InvertibilityJordan
public import PaperLib.Analysis.BanachAlgebra.OperatorJordan
public import Papers.arxiv_2402_03950.SoclePreservers

import Mathlib.Analysis.Matrix.Normed

/-!
# Classification of Mappings Preserving the Invertibility of Linear Pencils

This module completes the formalization of Section 3 of Francois Schulz,
*Banach algebra mappings preserving the invertibility of linear pencils* (`arXiv:2402.03950`),
establishing the main classification theorem for pairs of surjective mappings preserving the
invertibility of linear pencils in both directions, its operator-algebra corollary, and
intended-domain non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2402_03950.exists_unit_mul_jordanEquiv_of_preservesLinearPencilInvertibility`:
  main classification theorem: if `A` is semisimple with essential socle and
  surjective `φ, ψ : A → B` preserve linear pencil invertibility in both directions, then there
  exist `u : Bˣ` and a unital Jordan isomorphism `J : A ≃ₗ[ℂ] B` (`J 1 = 1` and
  `∀ x, J (x ^ 2) = J x ^ 2`) such that `φ x = ψ x = u * J x` for all `x : A`.
* `Papers.arxiv_2402_03950.exists_operator_pencil_form_of_preservesLinearPencilInvertibility`:
  operator-algebra corollary: for surjective
  `φ, ψ : (X →L[ℂ] X) → (Y →L[ℂ] Y)` preserving linear pencil invertibility in both directions
  between Banach-space operator algebras, either `φ S = ψ S = T ∘ S ∘ U` for bounded invertible
  `T : X ≃L[ℂ] Y`, `U : Y ≃L[ℂ] X`, or `φ S = ψ S = V ∘ S* ∘ W` for bounded invertible
  `V : StrongDual ℂ X ≃L[ℂ] Y`, `W : Y ≃L[ℂ] StrongDual ℂ X`.
* `Papers.arxiv_2402_03950.nonvacuity_matrix_fin_two`: non-vacuity witness for the main theorem
  on the noncommutative complex Banach algebra `Matrix (Fin 2) (Fin 2) ℂ` using left-multiplied
  matrix transposition.
* `Papers.arxiv_2402_03950.nonvacuity_operator_fin_two`: non-vacuity witness for the operator
  corollary on `(Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2402.03950`, Section 3):
- `\label{main}`: `exists_unit_mul_jordanEquiv_of_preservesLinearPencilInvertibility`
- `\label{operator}`: `exists_operator_pencil_form_of_preservesLinearPencilInvertibility`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_03950

open BanachAlgebra

section MainTheorem

variable {A B : Type*}
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- For bijective inverse maps `f, g : B → A` preserving linear pencil invertibility with
`A` semisimple and essential socle, `f (u + a) = f u + g a` for every unit `u : B` and every
rank-one element `a : B`. -/
private lemma inv_map_add_rankOne {f g : B → A}
    (hJB : Ring.jacobson B = ⊥) (hJA : Ring.jacobson A = ⊥)
    (hessA : TauCeti.IsEssential (TauCeti.socle A A))
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfg : PreservesLinearPencilInvertibility f g)
    {u a : B} (hu : IsUnit u) (ha : spectralRank a = 1) :
    f (u + a) = f u + g a := by
  have hunit := isUnit_iff_isUnit_of_preservesLinearPencilInvertibility hJB hf hg hfg
  have hhom := homogeneous_of_preservesLinearPencilInvertibility hJB hf hg hfg
  have hrank := spectralRank_eq_of_preservesLinearPencilInvertibility hJB hf hg hfg
  have ha_soc : a ∈ TauCeti.socle B B :=
    (mem_socle_iff_spectralRank_ne_top hJB).mpr (by rw [ha]; exact ENat.natCast_ne_top 1)
  have hfu : IsUnit (f u) := (hunit.1 u).mp hu
  have hfua_sub : IsUnit (f (u + a) - g a) := by
    have h1 : IsUnit ((1 : ℂ) • (u + a) + (-a)) := by simpa [one_smul, add_assoc] using hu
    have h2 := (hfg (u + a) (-a) 1).mp h1
    have hgneg : g (-a) = -g a := by
      simpa [neg_one_smul] using hhom.2 (-1 : ℂ) a
    simpa [one_smul, hgneg, sub_eq_add_neg] using h2
  have heq : f u = f (u + a) - g a := by
    apply eq_of_forall_spectralRank_one_add_isUnit_iff hJA hessA hfu hfua_sub
    intro x hx
    obtain ⟨b, rfl⟩ := hg x
    have hb_rank : spectralRank b = 1 := by
      have := (hrank b).2; exact this.trans hx
    have hb_soc : b ∈ TauCeti.socle B B :=
      (mem_socle_iff_spectralRank_ne_top hJB).mpr (by rw [hb_rank]; exact ENat.natCast_ne_top 1)
    have hneg_a_soc : -a ∈ TauCeti.socle B B := (TauCeti.socle B B).neg_mem ha_soc
    have hgneg : g (-a) = -g a := by
      simpa [neg_one_smul] using hhom.2 (-1 : ℂ) a
    have hg_lin : g (-a + b) = -g a + g b := by
      rw [(map_add_on_socle_of_preservesLinearPencilInvertibility hJB hf hg hfg
        hneg_a_soc hb_soc).2, hgneg]
    calc IsUnit (g b + f u)
        ↔ IsUnit ((1 : ℂ) • f u + g b) := by rw [one_smul, add_comm]
      _ ↔ IsUnit ((1 : ℂ) • u + b) := (hfg u b 1).symm
      _ ↔ IsUnit ((1 : ℂ) • (u + a) + (-a + b)) := by
          simp only [one_smul]; rw [show u + b = (u + a) + (-a + b) by abel]
      _ ↔ IsUnit ((1 : ℂ) • f (u + a) + g (-a + b)) := hfg (u + a) (-a + b) 1
      _ ↔ IsUnit (g b + (f (u + a) - g a)) := by
          rw [one_smul, hg_lin, show f (u + a) + (-g a + g b) = g b + (f (u + a) - g a) by abel]
  exact eq_add_of_sub_eq heq.symm

/-- For bijective inverse maps `f, g : B → A` preserving linear pencil invertibility with
`A` semisimple and essential socle, `g (u + v) = f u + f v` for all units `u, v : B`. -/
private lemma inv_map_add_units {f g : B → A}
    (hJB : Ring.jacobson B = ⊥) (hJA : Ring.jacobson A = ⊥)
    (hessA : TauCeti.IsEssential (TauCeti.socle A A))
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfg : PreservesLinearPencilInvertibility f g)
    {u v : B} (hu : IsUnit u) (hv : IsUnit v) :
    g (u + v) = f u + f v := by
  have hunit := isUnit_iff_isUnit_of_preservesLinearPencilInvertibility hJB hf hg hfg
  have hhom := homogeneous_of_preservesLinearPencilInvertibility hJB hf hg hfg
  have hrank := spectralRank_eq_of_preservesLinearPencilInvertibility hJB hf hg hfg
  have hswap := preservesLinearPencilInvertibility_swap hJB hf hg hfg
  have hfu : IsUnit (f u) := (hunit.1 u).mp hu
  have hguv_sub : IsUnit (g (u + v) - f v) := by
    have h1 : IsUnit ((-1 : ℂ) • v + (u + v)) := by
      simpa [neg_one_smul, neg_add_cancel_comm] using hu
    have h2 := (hfg v (u + v) (-1)).mp h1
    simpa [neg_one_smul, sub_eq_add_neg, add_comm] using h2
  have heq : g (u + v) - f v = f u := by
    apply eq_of_forall_spectralRank_one_add_isUnit_iff hJA hessA hguv_sub hfu
    intro x hx
    obtain ⟨b, rfl⟩ := hg x
    have hb_rank : spectralRank b = 1 := by
      have := (hrank b).2; exact this.trans hx
    have hnegv : IsUnit (-v) := hv.neg
    have hfneg : f (-v) = -f v := by
      simpa [neg_one_smul] using hhom.1 (-1 : ℂ) v
    have hstep : f (-v + b) = -f v + g b := by
      rw [inv_map_add_rankOne hJB hJA hessA hf hg hfg hnegv hb_rank, hfneg]
    calc IsUnit (g b + (g (u + v) - f v))
        ↔ IsUnit ((1 : ℂ) • g (u + v) + (-f v + g b)) := by
          rw [one_smul, show g b + (g (u + v) - f v) = g (u + v) + (-f v + g b) by abel]
      _ ↔ IsUnit ((1 : ℂ) • g (u + v) + f (-v + b)) := by rw [hstep]
      _ ↔ IsUnit ((1 : ℂ) • (u + v) + (-v + b)) := (hswap (u + v) (-v + b) 1).symm
      _ ↔ IsUnit ((1 : ℂ) • u + b) := by
          simp only [one_smul]; rw [show (u + v) + (-v + b) = u + b by abel]
      _ ↔ IsUnit ((1 : ℂ) • f u + g b) := hfg u b 1
      _ ↔ IsUnit (g b + f u) := by rw [one_smul, add_comm]
  exact eq_add_of_sub_eq heq

/-- **Main classification theorem**: let `A` and `B` be complex unital Banach
algebras with `A` semisimple and `TauCeti.socle A A` essential. If surjective mappings
`φ, ψ : A → B` preserve the invertibility of linear pencils in both directions, then there exist an
invertible element `u : Bˣ` and a unital `ℂ`-linear Jordan isomorphism `J : A ≃ₗ[ℂ] B`
(`J 1 = 1` and `∀ x, J (x ^ 2) = J x ^ 2`) such that `φ x = (u : B) * J x` and
`ψ x = (u : B) * J x` for all `x : A`. -/
theorem exists_unit_mul_jordanEquiv_of_preservesLinearPencilInvertibility
    {φ ψ : A → B} (hJA : Ring.jacobson A = ⊥)
    (hessA : TauCeti.IsEssential (TauCeti.socle A A))
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) :
    ∃ (u : Bˣ) (J : A ≃ₗ[ℂ] B), J 1 = 1 ∧ (∀ x : A, J (x ^ 2) = J x ^ 2) ∧
      ∀ x : A, φ x = (u : B) * J x ∧ ψ x = (u : B) * J x := by
  have hinj := injective_of_preservesLinearPencilInvertibility hJA h
  have hinv := invert_properties_of_preservesLinearPencilInvertibility hJA hφ hψ h
  have hJB : Ring.jacobson B = ⊥ := hinv.2.1
  let eφ : A ≃ B := Equiv.ofBijective φ ⟨hinj.1, hφ⟩
  let eψ : A ≃ B := Equiv.ofBijective ψ ⟨hinj.2, hψ⟩
  have hfg : PreservesLinearPencilInvertibility eφ.symm eψ.symm := h.symm
  have hgf : PreservesLinearPencilInvertibility eψ.symm eφ.symm :=
    preservesLinearPencilInvertibility_swap hJB eφ.symm.surjective eψ.symm.surjective hfg
  have hhom_inv := homogeneous_of_preservesLinearPencilInvertibility
    hJB eφ.symm.surjective eψ.symm.surjective hfg
  have hunit_inv := isUnit_iff_isUnit_of_preservesLinearPencilInvertibility
    hJB eφ.symm.surjective eψ.symm.surjective hfg
  -- (EQ1) and (EQ2)
  have hEQ1 : ∀ {u v : B}, IsUnit u → IsUnit v → eψ.symm (u + v) = eφ.symm u + eφ.symm v :=
    fun hu hv ↦ inv_map_add_units hJB hJA hessA eφ.symm.surjective eψ.symm.surjective hfg hu hv
  have hEQ2 : ∀ {u v : B}, IsUnit u → IsUnit v → eφ.symm (u + v) = eψ.symm u + eψ.symm v :=
    fun hu hv ↦ inv_map_add_units hJB hJA hessA eψ.symm.surjective eφ.symm.surjective hgf hu hv
  -- (EQ3): eφ.symm u = eψ.symm u for all u ∈ G(B)
  have hEQ3 : ∀ {u : B}, IsUnit u → eφ.symm u = eψ.symm u := fun {u} hu ↦ by
    have h2 : eφ.symm ((2 : ℂ) • u) = eψ.symm u + eψ.symm u := by
      simpa [two_smul] using hEQ2 hu hu
    rw [hhom_inv.1 (2 : ℂ) u, two_smul] at h2
    have h2' : (2 : ℂ) • eφ.symm u = (2 : ℂ) • eψ.symm u := by
      simpa [two_smul] using h2
    exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) h2'
  -- eφ.symm = eψ.symm on all of B
  have hinv_eq : ∀ x : B, eφ.symm x = eψ.symm x := fun x ↦ by
    let c : ℂ := ((‖x‖ + 1 : ℝ) : ℂ)
    have hc_pos : (0 : ℝ) < ‖x‖ + 1 := by linarith [norm_nonneg x]
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hneg_c : IsUnit ((-c) • (1 : B)) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (IsUnit.mk0 (-c) (neg_ne_zero.mpr hc_ne)).map (algebraMap ℂ B)
    have hcx : IsUnit (c • (1 : B) + x) := by
      have hsub : ‖(-c⁻¹) • x‖ < 1 := by
        rw [norm_smul, norm_neg, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le, inv_mul_lt_iff₀ hc_pos, mul_one]
        linarith
      have h1u : IsUnit (1 - (-c⁻¹) • x) := isUnit_one_sub_of_norm_lt_one hsub
      have hcu : IsUnit (algebraMap ℂ B c) :=
        (IsUnit.mk0 c hc_ne).map (algebraMap ℂ B)
      have hmul : algebraMap ℂ B c * (1 - (-c⁻¹) • x) = c • (1 : B) + x := by
        rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
          one_mul, smul_smul, neg_mul, inv_mul_cancel₀ hc_ne, neg_one_smul, sub_neg_eq_add]
      rw [← hmul]
      exact hcu.mul h1u
    have hdecomp : (-c) • (1 : B) + (c • (1 : B) + x) = x := by
      rw [neg_smul]; abel
    calc eφ.symm x
        = eφ.symm ((-c) • (1 : B) + (c • (1 : B) + x)) := by rw [hdecomp]
      _ = eψ.symm ((-c) • (1 : B)) + eψ.symm (c • (1 : B) + x) := hEQ2 hneg_c hcx
      _ = eφ.symm ((-c) • (1 : B)) + eφ.symm (c • (1 : B) + x) := by
          rw [hEQ3 hneg_c, hEQ3 hcx]
      _ = eψ.symm ((-c) • (1 : B) + (c • (1 : B) + x)) := (hEQ1 hneg_c hcx).symm
      _ = eψ.symm x := by rw [hdecomp]
  -- Additivity of eφ.symm on x + v for v ∈ G(B)
  have hadd_unit : ∀ (x v : B), IsUnit v → eφ.symm (x + v) = eφ.symm x + eφ.symm v := by
    intro x v hv
    have heq : eφ.symm (x + v) - eφ.symm v = eφ.symm x := by
      apply eq_of_forall_isUnit_add_iff hJA
      intro w hw
      obtain ⟨u, rfl⟩ := eφ.symm.surjective w
      have hu : IsUnit u := (hunit_inv.1 u).mpr hw
      have hnegv : IsUnit (-v) := hv.neg
      have hfneg : eφ.symm (-v) = -eφ.symm v := by
        simpa [neg_one_smul] using hhom_inv.1 (-1 : ℂ) v
      have hstep : eφ.symm (-v + u) = -eφ.symm v + eφ.symm u := by
        rw [hinv_eq (-v + u), hEQ1 hnegv hu, hfneg]
      calc IsUnit (eφ.symm u + (eφ.symm (x + v) - eφ.symm v))
          ↔ IsUnit ((1 : ℂ) • eφ.symm (x + v) + (-eφ.symm v + eφ.symm u)) := by
            rw [one_smul, show eφ.symm u + (eφ.symm (x + v) - eφ.symm v) =
              eφ.symm (x + v) + (-eφ.symm v + eφ.symm u) by abel]
        _ ↔ IsUnit ((1 : ℂ) • eφ.symm (x + v) + eψ.symm (-v + u)) := by
            rw [← hstep, hinv_eq (-v + u)]
        _ ↔ IsUnit ((1 : ℂ) • (x + v) + (-v + u)) := (hfg (x + v) (-v + u) 1).symm
        _ ↔ IsUnit ((1 : ℂ) • x + u) := by
            simp only [one_smul]; rw [show (x + v) + (-v + u) = x + u by abel]
        _ ↔ IsUnit ((1 : ℂ) • eφ.symm x + eψ.symm u) := hfg x u 1
        _ ↔ IsUnit (eφ.symm u + eφ.symm x) := by
            rw [one_smul, ← hinv_eq u, add_comm]
    exact eq_add_of_sub_eq heq
  -- Full additivity of eφ.symm on B
  have hadd_all : ∀ (x v : B), eφ.symm (x + v) = eφ.symm x + eφ.symm v := by
    intro x v
    have heq : eφ.symm (x + v) - eφ.symm v = eφ.symm x := by
      apply eq_of_forall_isUnit_add_iff hJA
      intro w hw
      obtain ⟨u, rfl⟩ := eφ.symm.surjective w
      have hu : IsUnit u := (hunit_inv.1 u).mpr hw
      have hfneg : eφ.symm (-v) = -eφ.symm v := by
        simpa [neg_one_smul] using hhom_inv.1 (-1 : ℂ) v
      have hstep : eφ.symm (-v + u) = -eφ.symm v + eφ.symm u := by
        rw [hadd_unit (-v) u hu, hfneg]
      calc IsUnit (eφ.symm u + (eφ.symm (x + v) - eφ.symm v))
          ↔ IsUnit ((1 : ℂ) • eφ.symm (x + v) + (-eφ.symm v + eφ.symm u)) := by
            rw [one_smul, show eφ.symm u + (eφ.symm (x + v) - eφ.symm v) =
              eφ.symm (x + v) + (-eφ.symm v + eφ.symm u) by abel]
        _ ↔ IsUnit ((1 : ℂ) • eφ.symm (x + v) + eψ.symm (-v + u)) := by
            rw [← hstep, hinv_eq (-v + u)]
        _ ↔ IsUnit ((1 : ℂ) • (x + v) + (-v + u)) := (hfg (x + v) (-v + u) 1).symm
        _ ↔ IsUnit ((1 : ℂ) • x + u) := by
            simp only [one_smul]; rw [show (x + v) + (-v + u) = x + u by abel]
        _ ↔ IsUnit ((1 : ℂ) • eφ.symm x + eψ.symm u) := hfg x u 1
        _ ↔ IsUnit (eφ.symm u + eφ.symm x) := by
            rw [one_smul, ← hinv_eq u, add_comm]
    exact eq_add_of_sub_eq heq
  -- Therefore φ = ψ and φ is a ℂ-linear bijection
  have hφψ_eq : ∀ x : A, φ x = ψ x := fun x ↦ by
    have hx := hinv_eq (φ x)
    have h1 : eφ.symm (φ x) = x := eφ.symm_apply_apply x
    rw [h1] at hx
    have h2 : eψ x = φ x := by simpa using congrArg eψ hx
    exact h2.symm
  let L_inv : B ≃ₗ[ℂ] A :=
    { toEquiv := eφ.symm
      map_add' := hadd_all
      map_smul' := fun c x ↦ hhom_inv.1 c x }
  let L : A ≃ₗ[ℂ] B := L_inv.symm
  have hL_apply : ∀ x : A, L x = φ x := fun _ ↦ rfl
  have hunit := isUnit_iff_isUnit_of_preservesLinearPencilInvertibility hJA hφ hψ h
  have hu_isUnit : IsUnit (φ 1) := (hunit.1 1).mp isUnit_one
  let u : Bˣ := hu_isUnit.unit
  let mulLeftEquiv : B ≃ₗ[ℂ] B :=
    { toFun := fun b ↦ (↑u⁻¹ : B) * b
      invFun := fun b ↦ (u : B) * b
      left_inv := fun b ↦ by simp [← mul_assoc]
      right_inv := fun b ↦ by simp [← mul_assoc]
      map_add' := fun b₁ b₂ ↦ mul_add _ _ _
      map_smul' := fun c b ↦ by simp }
  let J : A ≃ₗ[ℂ] B := L.trans mulLeftEquiv
  have hJ_apply : ∀ x : A, J x = (↑u⁻¹ : B) * φ x := fun _ ↦ rfl
  have hJ1 : J 1 = 1 := by
    rw [hJ_apply, show φ 1 = (u : B) from hu_isUnit.unit_spec.symm]
    exact u.inv_mul
  have hJunit : ∀ x : A, IsUnit x ↔ IsUnit (J x) := fun x ↦ by
    rw [hJ_apply]
    refine (hunit.1 x).trans ⟨fun hφx ↦ u⁻¹.isUnit.mul hφx, fun huφx ↦ ?_⟩
    simpa [← mul_assoc] using u.isUnit.mul huφx
  have hJsq : ∀ x : A, J (x ^ 2) = J x ^ 2 :=
    map_sq_of_isUnit_iff_of_isEssential_socle hJA hJB hessA hJ1 hJunit
  refine ⟨u, J, hJ1, hJsq, fun x ↦ ?_⟩
  have hux : (u : B) * J x = φ x := by
    rw [hJ_apply, ← mul_assoc, Units.mul_inv, one_mul]
  exact ⟨hux.symm, (hφψ_eq x).symm.trans hux.symm⟩

end MainTheorem

section OperatorCorollary

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **Operator-algebra classification corollary**: let `X` and `Y` be complex
Banach spaces, and let `φ, ψ : (X →L[ℂ] X) → (Y →L[ℂ] Y)` be surjective mappings preserving the
invertibility of linear pencils in both directions. Then either there exist bounded invertible
operators `T : X ≃L[ℂ] Y` and `U : Y ≃L[ℂ] X` such that `φ S = ψ S = T ∘ S ∘ U` for all
`S : X →L[ℂ] X`, or there exist bounded invertible operators `V : StrongDual ℂ X ≃L[ℂ] Y` and
`W : Y ≃L[ℂ] StrongDual ℂ X` such that `φ S = ψ S = V ∘ dualOp S ∘ W` for all
`S : X →L[ℂ] X`. -/
theorem exists_operator_pencil_form_of_preservesLinearPencilInvertibility
    {φ ψ : (X →L[ℂ] X) → (Y →L[ℂ] Y)}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) :
    (∃ (T : X ≃L[ℂ] Y) (U : Y ≃L[ℂ] X), ∀ S : X →L[ℂ] X,
        φ S = T.toContinuousLinearMap.comp (S.comp U.toContinuousLinearMap) ∧
        ψ S = T.toContinuousLinearMap.comp (S.comp U.toContinuousLinearMap)) ∨
    (∃ (V : StrongDual ℂ X ≃L[ℂ] Y) (W : Y ≃L[ℂ] StrongDual ℂ X), ∀ S : X →L[ℂ] X,
        φ S = V.toContinuousLinearMap.comp ((dualOp S).comp W.toContinuousLinearMap) ∧
        ψ S = V.toContinuousLinearMap.comp ((dualOp S).comp W.toContinuousLinearMap)) := by
  have hJX : Ring.jacobson (X →L[ℂ] X) = ⊥ := jacobson_continuousLinearMap_eq_bot
  have hessX : TauCeti.IsEssential (TauCeti.socle (X →L[ℂ] X) (X →L[ℂ] X)) :=
    isEssential_socle_continuousLinearMap
  obtain ⟨u, J, hJ1, hJsq, hrepr⟩ :=
    exists_unit_mul_jordanEquiv_of_preservesLinearPencilInvertibility hJX hessX hφ hψ h
  let uEquiv : Y ≃L[ℂ] Y := ContinuousLinearEquiv.ofUnit u
  have hu_coe : uEquiv.toContinuousLinearMap = (u : Y →L[ℂ] Y) := rfl
  rcases exists_conj_or_dual_conj_of_jordanEquiv J hJ1 hJsq with ⟨T, hT⟩ | ⟨V, hV⟩
  · left
    refine ⟨T.trans uEquiv, T.symm, fun S ↦ ?_⟩
    have hcomp :
        (T.trans uEquiv).toContinuousLinearMap.comp (S.comp T.symm.toContinuousLinearMap) =
          (u : Y →L[ℂ] Y) * J S := by
      rw [hT S]
      ext y
      rfl
    rw [hcomp]
    exact hrepr S
  · right
    refine ⟨V.trans uEquiv, V.symm, fun S ↦ ?_⟩
    have hcomp :
        (V.trans uEquiv).toContinuousLinearMap.comp
            ((dualOp S).comp V.symm.toContinuousLinearMap) =
          (u : Y →L[ℂ] Y) * J S := by
      rw [hV S]
      ext y
      rfl
    rw [hcomp]
    exact hrepr S

end OperatorCorollary

section NonVacuityWitnesses

open scoped Matrix.Norms.Operator

/-- Intended-domain non-vacuity witness for the main classification theorem on the noncommutative
complex Banach algebra `Matrix (Fin 2) (Fin 2) ℂ`: left multiplication of matrix transposition by a
non-scalar invertible matrix satisfies all hypotheses of
`exists_unit_mul_jordanEquiv_of_preservesLinearPencilInvertibility` and is not multiplicative. -/
theorem nonvacuity_matrix_fin_two :
    ∃ (φ ψ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      Ring.jacobson (Matrix (Fin 2) (Fin 2) ℂ) = ⊥ ∧
      TauCeti.IsEssential (TauCeti.socle (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      Function.Surjective φ ∧ Function.Surjective ψ ∧
      PreservesLinearPencilInvertibility φ ψ ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, φ (A * B) ≠ φ A * φ B := by
  let uMat : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  let uInv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (2 : ℂ)⁻¹ else if i = 1 ∧ j = 1 then 1 else 0
  have hu_mul : uMat * uInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uMat, uInv, Matrix.mul_apply]
  have hu_mul' : uInv * uMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uMat, uInv, Matrix.mul_apply]
  have hu_unit : IsUnit uMat := ⟨⟨uMat, uInv, hu_mul, hu_mul'⟩, rfl⟩
  let φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun M ↦ uMat * M.transpose
  have hsurj : Function.Surjective φ := fun N ↦
    ⟨(uInv * N).transpose, by simp [φ, Matrix.transpose_transpose, ← Matrix.mul_assoc, hu_mul]⟩
  have hpres : PreservesLinearPencilInvertibility φ φ := by
    intro X Y c
    have hEq : c • φ X + φ Y = uMat * (c • X + Y).transpose := by
      simp [φ, Matrix.transpose_add, Matrix.transpose_smul, mul_add]
    rw [hEq]
    have hmul_iff : IsUnit (uMat * (c • X + Y).transpose) ↔ IsUnit (c • X + Y).transpose := by
      have huInv : IsUnit uInv := ⟨⟨uInv, uMat, hu_mul', hu_mul⟩, rfl⟩
      refine ⟨fun h ↦ ?_, fun h ↦ hu_unit.mul h⟩
      simpa [← Matrix.mul_assoc, hu_mul'] using huInv.mul h
    rw [hmul_iff]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨⟨v.val.transpose, v.inv.transpose, ?_, ?_⟩, by simp [hv]⟩
      · rw [← Matrix.transpose_mul, v.inv_val, Matrix.transpose_one]
      · rw [← Matrix.transpose_mul, v.val_inv, Matrix.transpose_one]
    · rintro ⟨v, hv⟩
      refine ⟨⟨v.val.transpose, v.inv.transpose, ?_, ?_⟩, ?_⟩
      · rw [← Matrix.transpose_mul, v.inv_val, Matrix.transpose_one]
      · rw [← Matrix.transpose_mul, v.val_inv, Matrix.transpose_one]
      · simpa [Matrix.transpose_transpose] using congrArg Matrix.transpose hv
  have hjac : Ring.jacobson (Matrix (Fin 2) (Fin 2) ℂ) = ⊥ := by
    rw [eq_bot_iff]
    intro M hM
    rw [Submodule.mem_bot]
    ext i j
    by_contra hij
    let Y : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun r s ↦ if r = j ∧ s = i then (M i j)⁻¹ else 0
    have h1 := (mem_jacobson_iff_forall_isUnit_one_sub_mul.mp hM) Y
    rcases h1 with ⟨v, hv⟩
    have hdet := congrArg Matrix.det (hv ▸ v.val_inv)
    have hdet0 : Matrix.det (1 - Y * M) = 0 := by
      fin_cases i <;> fin_cases j <;>
        simpa [Matrix.det_fin_two, Y, Matrix.mul_apply] using
          sub_eq_zero.mpr (inv_mul_cancel₀ hij).symm
    rw [Matrix.det_mul, Matrix.det_one, hdet0, zero_mul] at hdet
    exact zero_ne_one hdet
  have hess : TauCeti.IsEssential
      (TauCeti.socle (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [isEssential_socle_iff_forall_mul_eq_zero hjac]
    intro X hX
    let E0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let E1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    have hE0 : IsMinimalIdempotent E0 := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [E0, Matrix.mul_apply],
        fun h ↦ by have := congrFun (congrFun h 0) 0; simp [E0] at this, fun Z ↦ ⟨Z 0 0, ?_⟩⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [E0, Matrix.mul_apply]
    have hE1 : IsMinimalIdempotent E1 := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [E1, Matrix.mul_apply],
        fun h ↦ by have := congrFun (congrFun h 1) 1; simp [E1] at this, fun Z ↦ ⟨Z 1 1, ?_⟩⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [E1, Matrix.mul_apply]
    have hE0_mem : E0 ∈ TauCeti.socle (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [socle_eq_span_isMinimalIdempotent hjac]
      exact Ideal.subset_span hE0
    have hE1_mem : E1 ∈ TauCeti.socle (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [socle_eq_span_isMinimalIdempotent hjac]
      exact Ideal.subset_span hE1
    have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        TauCeti.socle (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ) := by
      have hsum : E0 + E1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [E0, E1]
      rw [← hsum]
      exact (TauCeti.socle _ _).add_mem hE0_mem hE1_mem
    simpa using hX 1 h1_mem
  refine ⟨φ, φ, hjac, hess, hsurj, hsurj, hpres, ?_⟩
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let E11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨E01, E11, fun heq ↦ ?_⟩
  have h10 := congrFun (congrFun heq 1) 0
  simp [φ, uMat, E01, E11, Matrix.mul_apply, Fin.sum_univ_two] at h10

/-- Intended-domain non-vacuity witness for the operator-algebra corollary on
`(Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)` realized by conjugation with a non-trivial invertible operator. -/
theorem nonvacuity_operator_fin_two :
    ∃ (φ ψ : ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) → ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))),
      Function.Surjective φ ∧ Function.Surjective ψ ∧
      PreservesLinearPencilInvertibility φ ψ ∧
      ∃ S : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ), φ S ≠ S := by
  let sw : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin 2 ↦ ℂ) (Equiv.swap (0 : Fin 2) 1)
  let φEquiv : ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ≃+* ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :=
    { toFun := fun S ↦ sw.toContinuousLinearMap.comp (S.comp sw.symm.toContinuousLinearMap)
      invFun := fun T ↦ sw.symm.toContinuousLinearMap.comp (T.comp sw.toContinuousLinearMap)
      left_inv := fun S ↦ by ext v i; simp [sw]
      right_inv := fun T ↦ by ext v i; simp [sw]
      map_mul' := fun S T ↦ by
        ext v i
        change sw (S (T (sw.symm v))) i = sw (S (sw.symm (sw (T (sw.symm v))))) i
        simp
      map_add' := fun S T ↦ by ext v i; simp [sw] }
  have hpres : PreservesLinearPencilInvertibility φEquiv φEquiv := by
    intro S T c
    have hEq : c • φEquiv S + φEquiv T = φEquiv (c • S + T) := by
      ext v i; simp [φEquiv, sw]
    rw [hEq]
    exact ⟨fun h ↦ h.map φEquiv.toRingHom,
      fun h ↦ by simpa using h.map φEquiv.symm.toRingHom⟩
  refine ⟨φEquiv, φEquiv, φEquiv.surjective, φEquiv.surjective, hpres, ?_⟩
  let e0 : Fin 2 → ℂ := Pi.single (0 : Fin 2) (1 : ℂ)
  let P0 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).smulRight e0
  refine ⟨P0, fun heq ↦ ?_⟩
  have h0 := congrFun (congrArg (fun f : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) ↦ f e0) heq) 0
  have hsw0 : sw.symm e0 0 = 0 := by
    change e0 (Equiv.swap (0 : Fin 2) 1 0) = 0
    simp [e0]
  have hP0_eq : P0 e0 0 = 1 := by simp [P0, e0]
  have hφP0 : φEquiv P0 e0 0 = 0 := by
    change (sw (P0 (sw.symm e0))) 0 = 0
    have hP0_zero : P0 (sw.symm e0) = 0 := by
      ext i; simp [P0, hsw0]
    simp [hP0_zero]
  rw [hφP0, hP0_eq] at h0
  exact zero_ne_one h0

end NonVacuityWitnesses

end Papers.arxiv_2402_03950
