module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v1), https://arxiv.org/abs/2404.19305v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_19305.GravitySpecies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Automorphisms and Dilation Isomorphisms of the Gravity Species `ΣN`

Formalizes Section 5.2–5.3 (`sec:NGIA`, `SSPDRevision.tex`, lines 1393–1517, `arXiv:2404.19305v1`)
automorphisms and dilation isomorphisms on the Bourbaki species of structure `ΣN`
(`gravitySpecies`), together with domain faithfulness of `encodeGravExp`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2404_19305.spaceIsometryAut`, `Papers.arxiv_2404_19305.spaceTranslationAut`,
  `Papers.arxiv_2404_19305.timeIsometryAut`, `Papers.arxiv_2404_19305.timeTranslationAut`, and
  `Papers.arxiv_2404_19305.timeReflectionAut`: spatial and temporal Euclidean automorphisms in
  `AutGroup` of `gravStructure M`.
* `Papers.arxiv_2404_19305.pureDilationEquiv`,
  `Papers.arxiv_2404_19305.gravExpPart_pureDilationEquiv`,
  `Papers.arxiv_2404_19305.gravityScheme_map_pureDilationEquiv`,
  `Papers.arxiv_2404_19305.pureDilationEquiv_aut_iff`, and
  `Papers.arxiv_2404_19305.pureDilationEquiv_transport_const`: pure range dilations
  `(λ, τ, μ)` as non-automorphism isomorphisms transforming `Γ ↦ λ³ τ⁻² μ⁻¹ Γ`.
* `Papers.arxiv_2404_19305.gravityDilationEquiv`,
  `Papers.arxiv_2404_19305.transportGravExp_gravityDilationEquiv`,
  `Papers.arxiv_2404_19305.gravityDilationEquiv_in_aut_iff`,
  `Papers.arxiv_2404_19305.gravitySimilarityAut`,
  `Papers.arxiv_2404_19305.keplerSimilarityAut`, and
  `Papers.arxiv_2404_19305.pure_mass_dilation_not_in_AutGroup`: similarity automorphisms
  (`λ³ τ⁻² μ⁻¹ = 1`), Kepler specialization (`μ = 1`, `λ³ = τ²`), and exclusion of pure mass
  dilations `(1, 1, μ)` (`μ ≠ 1`).
* `Papers.arxiv_2404_19305.satisfiesGravAxiom_congr_on_timeDomain`,
  `Papers.arxiv_2404_19305.satisfiesGravAxiom_congr_of_encodeGravExp_eq`, and
  `Papers.arxiv_2404_19305.encodeGravExp_mem_image_experiments_iff`: domain faithfulness of
  `encodeGravExp` with respect to `SatisfiesGravAxiom` and `M.experiments`.
* `Papers.arxiv_2404_19305.gravitySimilarityAut_two_witness`,
  `Papers.arxiv_2404_19305.pure_mass_dilation_two_not_aut_witness`, and
  `Papers.arxiv_2404_19305.pureDilationEquiv_non_aut_witness`: concrete non-vacuity witnesses
  on `canonicalNewtonianGravityModel`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

universe u v

open Module TensorProduct Filter Topology
open EchelonScheme (ofAux ofPrin ofProd ofSet toProd toSet)

/-! ### Private component-transport helpers -/

private theorem gravMass_map_eq {B : Fin 8 → Type v} (f : ∀ j, B j ≃ B j)
    {Pℳ : Set (B 2)} (mass : B 3 → {m : B 2 // m ∈ Pℳ})
    (hf : ∀ p : B 3, f 2 (mass p).1 = (mass (f 3 p)).1) :
    gravMassScheme.map f (ofSet {p : (EchelonScheme.prod (.prin 3) (.prin 2)).eval ohmAux B |
        (mass p.1.down).1 = p.2.down} : gravMassScheme.eval ohmAux B) =
      (ofSet {p : (EchelonScheme.prod (.prin 3) (.prin 2)).eval ohmAux B |
        (mass p.1.down).1 = p.2.down} : gravMassScheme.eval ohmAux B) := by
  refine Set.ext fun ⟨⟨p⟩, ⟨m⟩⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_
  change (mass ((f 3).symm p)).1 = (f 2).symm m ↔ (mass p).1 = m
  rw [(f 2).eq_symm_apply, hf ((f 3).symm p), (f 3).apply_symm_apply]

private theorem mkGravInner_map_pureScale {d : ℕ} {B : Fin 8 → Type v} (f : ∀ j, B j ≃ B j)
    (jV jS : Fin 8) [AddCommGroup (B jS)] [Module ℝ (B jS)] [AddCommGroup (B jV)]
    [Module ℝ (B jV)] {P𝒱 : Set (B jS)} (E : DimEuclideanSpace d P𝒱 (B jV))
    (c : PosReal) (hfV : f jV = Equiv.refl (B jV)) (hfS : f jS = smulEquiv c) :
    (gravInnerScheme jV jS).map f (mkGravInner jV jS E) =
      mkGravInner jV jS (dilateEuclideanSpace E c) := by
  refine Set.ext fun ⟨⟨⟨v₁⟩, ⟨v₂⟩⟩, ⟨⟨s₁⟩, ⟨s₂⟩⟩⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_
  change E.inner ((f jV).symm v₁) ((f jV).symm v₂) = (f jS).symm s₁ ⊗ₜ[ℝ] (f jS).symm s₂ ↔
    (dilateEuclideanSpace E c).inner v₁ v₂ = s₁ ⊗ₜ[ℝ] s₂
  simp only [hfV, hfS, Equiv.refl_symm, Equiv.coe_refl, id_eq, smulEquiv_symm_apply,
    smul_tmul_smul, dilateEuclideanSpace_inner]
  have hc2 : (c.1 ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 c.2.ne'
  rw [← (smul_right_injective (B jS ⊗[ℝ] B jS) hc2).eq_iff, smul_smul,
    show c.1 ^ 2 * ((c⁻¹).1 * (c⁻¹).1) = 1 by
      change c.1 ^ 2 * (c.1⁻¹ * c.1⁻¹) = 1; field_simp [c.2.ne'],
    one_smul, eq_comm]

private theorem mkGravInner_dilate_eq_iff {d : ℕ} (hd : 0 < d) {B : Fin 8 → Type v}
    (jV jS : Fin 8) [AddCommGroup (B jS)] [Module ℝ (B jS)] [AddCommGroup (B jV)]
    [Module ℝ (B jV)] {P𝒱 : Set (B jS)} (E : DimEuclideanSpace d P𝒱 (B jV)) (c : PosReal) :
    mkGravInner (B := B) jV jS (dilateEuclideanSpace E c) = mkGravInner jV jS E ↔ c = 1 := by
  constructor
  · intro h
    have : Nontrivial (B jV) :=
      Module.nontrivial_of_finrank_eq_succ (by rw [E.finrank_V, Nat.succ_pred_eq_of_pos hd])
    obtain ⟨v, hv⟩ := exists_ne (0 : B jV)
    let s := E.dimNorm v
    have hsP : s ∈ P𝒱 := E.dimNorm_mem_pos hv
    have hss_ne : (s ⊗ₜ[ℝ] s : B jS ⊗[ℝ] B jS) ≠ 0 :=
      (isOneDimPosRay_tensorPos E.posRay_𝒱 E.posRay_𝒱).ne_zero_of_mem
        (tmul_mem_tensorPos hsP hsP)
    have hmem : ofProd (ofProd (ofPrin v, ofPrin v), ofProd (ofPrin s, ofPrin s)) ∈
        toSet (mkGravInner (B := B) jV jS E) :=
      (E.dimNorm_tmul_self v).symm
    rw [← h] at hmem
    change (dilateEuclideanSpace E c).inner v v = s ⊗ₜ[ℝ] s at hmem
    rw [dilateEuclideanSpace_inner, ← E.dimNorm_tmul_self v] at hmem
    have hc2 : c.1 ^ 2 = 1 := smul_left_injective ℝ hss_ne (hmem.trans (one_smul ℝ _).symm)
    exact Subtype.ext ((sq_eq_one_iff.mp hc2).resolve_right (by linarith [c.2]))
  · rintro rfl
    refine Set.ext fun ⟨⟨⟨v₁⟩, ⟨v₂⟩⟩, ⟨⟨s₁⟩, ⟨s₂⟩⟩⟩ ↦ ?_
    change (dilateEuclideanSpace E 1).inner v₁ v₂ = s₁ ⊗ₜ[ℝ] s₂ ↔ E.inner v₁ v₂ = s₁ ⊗ₜ[ℝ] s₂
    simp

/-! ### Euclidean isometries in `AutGroup` (`L1399–1402`) -/

section EuclideanAut

variable {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
  [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
  [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
  {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}

/-- Spatial Euclidean isometries form elements of `AutGroup` for `gravStructure M`
(`L1399–1401`). -/
def spaceIsometryAut (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (φ : A ≃ᵃ[ℝ] A)
    (hφ : ∀ v₁ v₂ : V, M.spaceMetric.inner (φ.linear v₁) (φ.linear v₂) =
      M.spaceMetric.inner v₁ v₂) :
    AutGroup ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      gravityScheme (gravStructure M) where
  val := spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ
  property := by
    let f := spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ
    refine gravStructure_map_eq M f
      (mkGravVecPos_map_smul f 0 M.spaceMetric.posRay_𝒱 1 (fun _ ↦ (one_smul ℝ _).symm))
      (mkGravVecPos_map_smul f 1 M.timeMetric.posRay_𝒱 1 (fun _ ↦ (one_smul ℝ _).symm))
      (mkGravVecPos_map_smul f 2 M.posRay_ℳ 1 (fun _ ↦ (one_smul ℝ _).symm))
      (mkGravVecOps_map_linear f 5 φ.linear (fun _ ↦ rfl))
      (mkGravTorsor_map_affine f 5 4 φ (fun _ ↦ rfl) (fun _ ↦ rfl))
      (mkGravInner_map_scale f 5 0 M.spaceMetric 1 one_ne_zero φ.linear (fun _ ↦ rfl)
        (fun _ ↦ (one_smul ℝ _).symm) (fun v₁ v₂ ↦ by simp [hφ v₁ v₂]))
      (mkGravVecOps_map_linear f 7 (LinearEquiv.refl ℝ T) (fun _ ↦ rfl))
      (mkGravTorsor_map_affine f 7 6 (AffineEquiv.refl ℝ mathsfT) (fun _ ↦ rfl) (fun _ ↦ rfl))
      (mkGravInner_map_scale f 7 1 M.timeMetric 1 one_ne_zero (LinearEquiv.refl ℝ T)
        (fun _ ↦ rfl) (fun _ ↦ (one_smul ℝ _).symm) (fun _ _ ↦ by simp))
      (gravMass_map_eq f M.mass (fun _ ↦ rfl))
      (gravExpSet_map_eq f M.experiments fun exp ↦ ?_)
    obtain ⟨Γ, _, hax⟩ := M.axTN
    have htr : transportGravExp (f 3) (f 6) (f 4) exp =
        ⟨exp.numParticles, exp.particles, exp.timeDomain, fun i t ↦ φ (exp.trajectory i t)⟩ := by
      rw [transportGravExp_def]; simp [f]
    rw [htr, hax _, hax exp]
    exact satisfiesGravAxiom_map_spaceEquiv M.spaceMetric M.timeMetric M.posRay_ℳ M.mass φ hφ Γ exp

@[simp] theorem spaceIsometryAut_coe
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (φ : A ≃ᵃ[ℝ] A)
    (hφ : ∀ v₁ v₂ : V, M.spaceMetric.inner (φ.linear v₁) (φ.linear v₂) =
      M.spaceMetric.inner v₁ v₂) :
    (spaceIsometryAut M φ hφ).1 = spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ := by
  unfold spaceIsometryAut; rfl

/-- Spatial translations `a ↦ v₀ +ᵥ a` as elements of `AutGroup` for `gravStructure M`. -/
def spaceTranslationAut (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (v₀ : V) :
    AutGroup ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      gravityScheme (gravStructure M) :=
  spaceIsometryAut M (AffineEquiv.constVAdd ℝ A v₀) (fun _ _ ↦ rfl)

@[simp] theorem spaceTranslationAut_coe
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (v₀ : V) :
    (spaceTranslationAut M v₀).1 =
      spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T (AffineEquiv.constVAdd ℝ A v₀) := by
  unfold spaceTranslationAut; exact spaceIsometryAut_coe _ _ _

theorem spaceTranslationAut_apply_four
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (v₀ : V) (a : A) :
    ((spaceTranslationAut M v₀).1 4) a = v₀ +ᵥ a := by
  simp

/-- Temporal Euclidean isometries form elements of `AutGroup` for `gravStructure M`
(`L1401–1402`). -/
def timeIsometryAut (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT)
    (hψ : ∀ t₁ t₂ : T, M.timeMetric.inner (ψ.linear t₁) (ψ.linear t₂) =
      M.timeMetric.inner t₁ t₂) :
    AutGroup ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      gravityScheme (gravStructure M) where
  val := timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ
  property := by
    let f := timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ
    refine gravStructure_map_eq M f
      (mkGravVecPos_map_smul f 0 M.spaceMetric.posRay_𝒱 1 (fun _ ↦ (one_smul ℝ _).symm))
      (mkGravVecPos_map_smul f 1 M.timeMetric.posRay_𝒱 1 (fun _ ↦ (one_smul ℝ _).symm))
      (mkGravVecPos_map_smul f 2 M.posRay_ℳ 1 (fun _ ↦ (one_smul ℝ _).symm))
      (mkGravVecOps_map_linear f 5 (LinearEquiv.refl ℝ V) (fun _ ↦ rfl))
      (mkGravTorsor_map_affine f 5 4 (AffineEquiv.refl ℝ A) (fun _ ↦ rfl) (fun _ ↦ rfl))
      (mkGravInner_map_scale f 5 0 M.spaceMetric 1 one_ne_zero (LinearEquiv.refl ℝ V)
        (fun _ ↦ rfl) (fun _ ↦ (one_smul ℝ _).symm) (fun _ _ ↦ by simp))
      (mkGravVecOps_map_linear f 7 ψ.linear (fun _ ↦ rfl))
      (mkGravTorsor_map_affine f 7 6 ψ (fun _ ↦ rfl) (fun _ ↦ rfl))
      (mkGravInner_map_scale f 7 1 M.timeMetric 1 one_ne_zero ψ.linear (fun _ ↦ rfl)
        (fun _ ↦ (one_smul ℝ _).symm) (fun t₁ t₂ ↦ by simp [hψ t₁ t₂]))
      (gravMass_map_eq f M.mass (fun _ ↦ rfl))
      (gravExpSet_map_eq f M.experiments fun exp ↦ ?_)
    obtain ⟨Γ, _, hax⟩ := M.axTN
    have htr : transportGravExp (f 3) (f 6) (f 4) exp =
        ⟨exp.numParticles, exp.particles, ψ '' exp.timeDomain,
          fun i t ↦ exp.trajectory i (ψ.symm t)⟩ := by
      rw [transportGravExp_def]; simp [f]
    rw [htr, hax _, hax exp]
    exact satisfiesGravAxiom_map_timeEquiv M.spaceMetric M.timeMetric M.posRay_ℳ M.mass ψ hψ Γ exp

@[simp] theorem timeIsometryAut_coe
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT)
    (hψ : ∀ t₁ t₂ : T, M.timeMetric.inner (ψ.linear t₁) (ψ.linear t₂) =
      M.timeMetric.inner t₁ t₂) :
    (timeIsometryAut M ψ hψ).1 = timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ := by
  unfold timeIsometryAut; rfl

/-- Temporal translations `t ↦ τ₀ +ᵥ t` as elements of `AutGroup` for `gravStructure M`. -/
def timeTranslationAut (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (τ₀ : T) :
    AutGroup ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      gravityScheme (gravStructure M) :=
  timeIsometryAut M (AffineEquiv.constVAdd ℝ mathsfT τ₀) (fun _ _ ↦ rfl)

@[simp] theorem timeTranslationAut_coe
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (τ₀ : T) :
    (timeTranslationAut M τ₀).1 =
      timeIsometryEquiv ℒ 𝒯 ℳ Particles A V (AffineEquiv.constVAdd ℝ mathsfT τ₀) := by
  unfold timeTranslationAut; exact timeIsometryAut_coe _ _ _

/-- Time reflections `t ↦ (-1 : ℝ) • (t -ᵥ t₀) +ᵥ t₀` as elements of `AutGroup` for
`gravStructure M` (`L1401–1402`). -/
def timeReflectionAut (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (t₀ : mathsfT) :
    AutGroup ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      gravityScheme (gravStructure M) :=
  timeIsometryAut M (AffineEquiv.pointReflection ℝ t₀) fun t₁ t₂ ↦ by
    have hl (w : T) : (AffineEquiv.pointReflection ℝ t₀).linear w = -w := by
      rw [← vadd_vsub ((AffineEquiv.pointReflection ℝ t₀).linear w)
          ((AffineEquiv.pointReflection ℝ t₀) t₀), ← AffineEquiv.map_vadd,
        AffineEquiv.pointReflection_apply, AffineEquiv.pointReflection_apply, vsub_self,
        zero_vadd, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, vadd_vsub]
    simp [hl]

@[simp] theorem timeReflectionAut_coe
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (t₀ : mathsfT) :
    (timeReflectionAut M t₀).1 =
      timeIsometryEquiv ℒ 𝒯 ℳ Particles A V (AffineEquiv.pointReflection ℝ t₀) := by
  unfold timeReflectionAut; exact timeIsometryAut_coe _ _ _

theorem timeReflectionAut_apply_six
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (t₀ t : mathsfT) :
    ((timeReflectionAut M t₀).1 6) t = (-1 : ℝ) • (t -ᵥ t₀) +ᵥ t₀ := by
  simp only [timeReflectionAut_coe, timeIsometryEquiv_apply_six, AffineEquiv.coe_toEquiv,
    AffineEquiv.pointReflection_apply, neg_one_smul, neg_vsub_eq_vsub_rev]

end EuclideanAut

/-! ### Pure range dilation isomorphism `f = (λ, τ, μ)` on `ΣN` (`L1431–1466`) -/

section PureDilation

/-- Pure range dilation bijection tuple `f = (λ·, τ·, μ·, id, id, id, id, id)` acting on the
fundamental ranges `(ℒ, 𝒯, ℳ)` and fixing `(𝖯, 𝖠, V, 𝖳, T)` (`L1431–1435`). -/
@[expose] noncomputable def pureDilationEquiv
    (ℒ 𝒯 ℳ Particles A V mathsfT T : Type v)
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    (lam tau mu : PosReal) :
    ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j
  | 0 => smulEquiv lam | 1 => smulEquiv tau | 2 => smulEquiv mu | 3 => Equiv.refl Particles
  | 4 => Equiv.refl A | 5 => Equiv.refl V | 6 => Equiv.refl mathsfT | 7 => Equiv.refl T

theorem pureDilationEquiv_def
    (ℒ 𝒯 ℳ Particles A V mathsfT T : Type v)
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    (lam tau mu : PosReal) :
    pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu = fun
      | 0 => smulEquiv lam | 1 => smulEquiv tau | 2 => smulEquiv mu
      | 3 => Equiv.refl Particles | 4 => Equiv.refl A | 5 => Equiv.refl V
      | 6 => Equiv.refl mathsfT | 7 => Equiv.refl T := rfl

section PureDilationEquivSimp
variable {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
  [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
  (lam tau mu : PosReal)

@[simp] theorem pureDilationEquiv_apply_0 :
    pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu 0 = smulEquiv lam := rfl
@[simp] theorem pureDilationEquiv_apply_1 :
    pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu 1 = smulEquiv tau := rfl
@[simp] theorem pureDilationEquiv_apply_2 :
    pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu 2 = smulEquiv mu := rfl
@[simp] theorem pureDilationEquiv_apply_3 :
    pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu 3 = Equiv.refl Particles := rfl
@[simp] theorem pureDilationEquiv_apply_4 :
    pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu 4 = Equiv.refl A := rfl
@[simp] theorem pureDilationEquiv_apply_5 :
    pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu 5 = Equiv.refl V := rfl
@[simp] theorem pureDilationEquiv_apply_6 :
    pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu 6 = Equiv.refl mathsfT := rfl
@[simp] theorem pureDilationEquiv_apply_7 :
    pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu 7 = Equiv.refl T := rfl
end PureDilationEquivSimp

section PureDilationModel
variable {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
  [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
  [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
  {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}

/-- Pure range dilations fix the experiment-set structural component `𝐗^f = 𝐗` (`L1437–1438`). -/
theorem gravExpPart_pureDilationEquiv
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (lam tau mu : PosReal) :
    gravExpPart (gravityScheme.map
        (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu) (gravStructure M)) =
      gravExpPart (gravStructure M) := by
  refine gravExpSet_map_eq (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu)
    M.experiments fun exp ↦ ?_
  have htr : transportGravExp (Equiv.refl Particles) (Equiv.refl mathsfT) (Equiv.refl A) exp =
      exp := by
    rcases exp with ⟨N, P, I, x⟩; rw [transportGravExp_def]; simp
  simp only [pureDilationEquiv_apply_3, pureDilationEquiv_apply_6, pureDilationEquiv_apply_4, htr]

/-- Transporting `gravStructure M` along `pureDilationEquiv lam tau mu` produces
`gravStructure (dilateModel M lam tau mu)` (`L1436–1462`). -/
theorem gravityScheme_map_pureDilationEquiv
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (lam tau mu : PosReal) :
    gravityScheme.map
        (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu) (gravStructure M) =
      gravStructure (dilateModel M lam tau mu) := by
  let f := pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu
  have hm : gravMassScheme.map f
        (ofSet {p : (EchelonScheme.prod (.prin 3) (.prin 2)).eval ohmAux _ |
          (M.mass p.1.down).1 = p.2.down} : gravMassScheme.eval ohmAux _) =
      (ofSet {p : (EchelonScheme.prod (.prin 3) (.prin 2)).eval ohmAux _ |
        ((dilateModel M lam tau mu).mass p.1.down).1 = p.2.down} :
        gravMassScheme.eval ohmAux _) := by
    refine Set.ext fun ⟨⟨p⟩, ⟨m⟩⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_
    change (M.mass ((f 3).symm p)).1 = (f 2).symm m ↔
      ((dilateModel M lam tau mu).mass p).1 = m
    simp only [f, pureDilationEquiv_apply_3, pureDilationEquiv_apply_2, Equiv.refl_symm,
      Equiv.coe_refl, id_eq, smulEquiv_symm_apply, dilateModel_mass, dilateMass_apply]
    have hinv : (mu⁻¹).1 = mu.1⁻¹ := rfl
    constructor <;> intro h
    · rw [h, smul_smul, hinv, mul_inv_cancel₀ mu.2.ne', one_smul]
    · rw [← h, smul_smul, hinv, inv_mul_cancel₀ mu.2.ne', one_smul]
  have hexp : gravExpSetScheme.map f (ofSet (encodeGravExp '' M.experiments)) =
      ofSet (encodeGravExp '' (dilateModel M lam tau mu).experiments) := by
    rw [dilateModel_experiments]
    exact gravExpPart_pureDilationEquiv M lam tau mu
  change gravityScheme.map f (gravStructure M) = gravStructure (dilateModel M lam tau mu)
  simp only [gravStructure_def, EchelonScheme.map_ofProd, gravRealScheme_map,
    mkGravVecPos_map_smul f 0 M.spaceMetric.posRay_𝒱 lam (fun _ ↦ rfl),
    mkGravVecPos_map_smul f 1 M.timeMetric.posRay_𝒱 tau (fun _ ↦ rfl),
    mkGravVecPos_map_smul f 2 M.posRay_ℳ mu (fun _ ↦ rfl),
    mkGravVecOps_map_linear f 5 (LinearEquiv.refl ℝ V) (fun _ ↦ rfl),
    mkGravTorsor_map_affine f 5 4 (AffineEquiv.refl ℝ A) (fun _ ↦ rfl) (fun _ ↦ rfl),
    mkGravInner_map_pureScale f 5 0 M.spaceMetric lam rfl rfl,
    mkGravVecOps_map_linear f 7 (LinearEquiv.refl ℝ T) (fun _ ↦ rfl),
    mkGravTorsor_map_affine f 7 6 (AffineEquiv.refl ℝ mathsfT) (fun _ ↦ rfl) (fun _ ↦ rfl),
    mkGravInner_map_pureScale f 7 1 M.timeMetric tau rfl rfl, hm, hexp,
    dilateModel_spaceMetric, dilateModel_timeMetric]

/-- Under `pureDilationEquiv`, the mass component is fixed iff `μ = 1` (`L1439–1440`). -/
theorem gravMassPart_pureDilationEquiv_eq_iff
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (lam tau mu : PosReal) :
    gravMassPart (gravityScheme.map
        (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu) (gravStructure M)) =
      gravMassPart (gravStructure M) ↔ mu = 1 := by
  rw [gravityScheme_map_pureDilationEquiv]
  constructor
  · intro h
    obtain ⟨m₀, hm₀⟩ := M.posRay_ℳ.nonempty
    obtain ⟨p₀, hp₀⟩ := M.mass_bijective.2 ⟨m₀, hm₀⟩
    have hm_mem : ofProd (ofPrin p₀, ofPrin m₀) ∈ toSet (gravMassPart (gravStructure M)) := by
      change (M.mass p₀).1 = m₀; exact congrArg Subtype.val hp₀
    rw [← h] at hm_mem
    change ((dilateModel M lam tau mu).mass p₀).1 = m₀ at hm_mem
    rw [dilateModel_mass, dilateMass_apply, congrArg Subtype.val hp₀] at hm_mem
    exact Subtype.ext (smul_left_injective ℝ (M.posRay_ℳ.ne_zero_of_mem hm₀)
      (hm_mem.trans (one_smul ℝ m₀).symm))
  · rintro rfl
    refine Set.ext fun ⟨⟨p⟩, ⟨m⟩⟩ ↦ ?_
    change ((dilateModel M lam tau 1).mass p).1 = m ↔ (M.mass p).1 = m
    simp

/-- Under `pureDilationEquiv`, the spatial inner product component is fixed iff `λ = 1`
(`L1441–1444`). -/
theorem gravVInnerPart_pureDilationEquiv_eq_iff
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (lam tau mu : PosReal) :
    gravVInnerPart (gravityScheme.map
        (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu) (gravStructure M)) =
      gravVInnerPart (gravStructure M) ↔ lam = 1 := by
  rw [gravityScheme_map_pureDilationEquiv]
  change mkGravInner (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) 5 0
      (dilateModel M lam tau mu).spaceMetric =
    mkGravInner 5 0 M.spaceMetric ↔ lam = 1
  rw [dilateModel_spaceMetric]
  exact mkGravInner_dilate_eq_iff (d := 3) (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
    (by decide) 5 0 M.spaceMetric lam

/-- Under `pureDilationEquiv`, the temporal inner product component is fixed iff `τ = 1`
(`L1441–1444`). -/
theorem gravTInnerPart_pureDilationEquiv_eq_iff
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (lam tau mu : PosReal) :
    gravTInnerPart (gravityScheme.map
        (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu) (gravStructure M)) =
      gravTInnerPart (gravStructure M) ↔ tau = 1 := by
  rw [gravityScheme_map_pureDilationEquiv]
  change mkGravInner (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) 7 1
      (dilateModel M lam tau mu).timeMetric =
    mkGravInner 7 1 M.timeMetric ↔ tau = 1
  rw [dilateModel_timeMetric]
  exact mkGravInner_dilate_eq_iff (d := 1) (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
    (by decide) 7 1 M.timeMetric tau

/-- A pure range dilation `pureDilationEquiv lam tau mu` is an automorphism of `gravStructure M`
iff `λ = 1 ∧ τ = 1 ∧ μ = 1` (`L1444–1446`). -/
theorem pureDilationEquiv_aut_iff
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) (lam tau mu : PosReal) :
    gravityScheme.map
        (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu) (gravStructure M) =
      gravStructure M ↔ lam = 1 ∧ tau = 1 ∧ mu = 1 := by
  constructor
  · intro h
    refine ⟨(gravVInnerPart_pureDilationEquiv_eq_iff M lam tau mu).mp (congrArg gravVInnerPart h),
      (gravTInnerPart_pureDilationEquiv_eq_iff M lam tau mu).mp (congrArg gravTInnerPart h),
      (gravMassPart_pureDilationEquiv_eq_iff M lam tau mu).mp (congrArg gravMassPart h)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hrefl : pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T 1 1 1 =
        fun j ↦ Equiv.refl (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j) := by
      funext j; fin_cases j <;> first | rfl | (ext x; simp [smulEquiv_apply])
    rw [hrefl, EchelonScheme.map_refl, Equiv.refl_apply]

/-- Transportability of `ΣN` under `pureDilationEquiv lam tau mu`: the transported structure
satisfies `gravitySpecies.axiomPred` and its unique gravitational constant equals
`dilateGamma lam tau mu Γ = (λ³ τ⁻² μ⁻¹) • Γ` (`L1445–1465`). -/
theorem pureDilationEquiv_transport_const
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (lam tau mu : PosReal) {Γ Γ' : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim)
    (hax : ∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ exp)
    (hax' : ∀ exp, exp ∈ (dilateModel M lam tau mu).experiments ↔
      SatisfiesGravAxiom (dilateSpaceMetric M.spaceMetric lam)
        (dilateTimeMetric M.timeMetric tau) M.posRay_ℳ (dilateMass M.posRay_ℳ M.mass mu)
        Γ' exp) :
    gravitySpecies.axiomPred (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravityScheme.map (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu)
          (gravStructure M)) ∧
      Γ' = dilateGamma lam tau mu Γ ∧
      dilateGamma lam tau mu Γ = (lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ)) • Γ := by
  refine ⟨(gravitySpecies.transportable
      (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu) (gravStructure M)).mp
      (gravStructure_mem_axiomPred M), ?_, dilateGamma_def lam tau mu Γ⟩
  exact dilateModel_gravitationalConstant M lam tau mu hΓ hax fun exp ↦ by
    simpa [dilateModel_spaceMetric, dilateModel_timeMetric, dilateModel_posRay_ℳ,
      dilateModel_mass] using hax' exp

end PureDilationModel
end PureDilation

/-! ### Candidate similarity automorphism `g = (λ, τ, μ)` on `ΣN` (`L1467–1507`) -/

section SimilarityAut

/-- Particle mass-rescaling bijection `p ↦ m⁻¹(μ • m(p))` on `Particles` (`L1471–1473`). -/
@[expose] noncomputable def particleMassDilateEquiv {ℳ Particles : Type v}
    [AddCommGroup ℳ] [Module ℝ ℳ] {Pℳ : Set ℳ} (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (mu : PosReal) : Particles ≃ Particles where
  toFun p := (Equiv.ofBijective mass hm_bij).symm
    ⟨mu.1 • (mass p).1, hPℳ.smul_mem mu.2 (mass p).2⟩
  invFun p := (Equiv.ofBijective mass hm_bij).symm
    ⟨mu.1⁻¹ • (mass p).1, hPℳ.smul_mem (inv_pos.mpr mu.2) (mass p).2⟩
  left_inv p := by
    apply hm_bij.1; apply Subtype.ext
    let e := Equiv.ofBijective mass hm_bij
    have happly (q : ℳ) (hq : q ∈ Pℳ) : (mass (e.symm ⟨q, hq⟩)).1 = q :=
      congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
    change (mass (e.symm ⟨mu.1⁻¹ • (mass (e.symm ⟨mu.1 • (mass p).1, _⟩)).1, _⟩)).1 = (mass p).1
    rw [happly, happly, smul_smul, inv_mul_cancel₀ mu.2.ne', one_smul]
  right_inv p := by
    apply hm_bij.1; apply Subtype.ext
    let e := Equiv.ofBijective mass hm_bij
    have happly (q : ℳ) (hq : q ∈ Pℳ) : (mass (e.symm ⟨q, hq⟩)).1 = q :=
      congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
    change (mass (e.symm ⟨mu.1 • (mass (e.symm ⟨mu.1⁻¹ • (mass p).1, _⟩)).1, _⟩)).1 = (mass p).1
    rw [happly, happly, smul_smul, mul_inv_cancel₀ mu.2.ne', one_smul]

theorem particleMassDilateEquiv_def {ℳ Particles : Type v}
    [AddCommGroup ℳ] [Module ℝ ℳ] {Pℳ : Set ℳ} (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (mu : PosReal) (p : Particles) :
    particleMassDilateEquiv hPℳ mass hm_bij mu p =
      (Equiv.ofBijective mass hm_bij).symm
        ⟨mu.1 • (mass p).1, hPℳ.smul_mem mu.2 (mass p).2⟩ := rfl

@[simp] theorem mass_particleMassDilateEquiv {ℳ Particles : Type v}
    [AddCommGroup ℳ] [Module ℝ ℳ] {Pℳ : Set ℳ} (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (mu : PosReal) (p : Particles) :
    (mass (particleMassDilateEquiv hPℳ mass hm_bij mu p)).1 = mu.1 • (mass p).1 := by
  rw [particleMassDilateEquiv_def]
  exact congrArg Subtype.val ((Equiv.ofBijective mass hm_bij).apply_symm_apply _)

theorem particleMassDilateEquiv_symm_def {ℳ Particles : Type v}
    [AddCommGroup ℳ] [Module ℝ ℳ] {Pℳ : Set ℳ} (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (mu : PosReal) (p : Particles) :
    (particleMassDilateEquiv hPℳ mass hm_bij mu).symm p =
      (Equiv.ofBijective mass hm_bij).symm
        ⟨mu.1⁻¹ • (mass p).1, hPℳ.smul_mem (inv_pos.mpr mu.2) (mass p).2⟩ := rfl

@[simp] theorem mass_particleMassDilateEquiv_symm {ℳ Particles : Type v}
    [AddCommGroup ℳ] [Module ℝ ℳ] {Pℳ : Set ℳ} (hPℳ : IsOneDimPosRay Pℳ)
    (mass : Particles → {m : ℳ // m ∈ Pℳ}) (hm_bij : Function.Bijective mass)
    (mu : PosReal) (p : Particles) :
    (mass ((particleMassDilateEquiv hPℳ mass hm_bij mu).symm p)).1 = mu.1⁻¹ • (mass p).1 := by
  rw [particleMassDilateEquiv_symm_def]
  exact congrArg Subtype.val ((Equiv.ofBijective mass hm_bij).apply_symm_apply _)

/-- Candidate similarity bijection tuple `g = (λ·, τ·, μ·, m⁻¹(μ m(·)), λ_A₀, λ·, τ_t₀, τ·)`
on `gravityPrincipal` (`L1467–1482`). -/
@[expose] noncomputable def gravityDilationEquiv
    (ℒ 𝒯 ℳ Particles A V mathsfT T : Type v)
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℳ : Set ℳ} (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (hm_bij : Function.Bijective mass) (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal) :
    ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j
  | 0 => smulEquiv lam | 1 => smulEquiv tau | 2 => smulEquiv mu
  | 3 => particleMassDilateEquiv hPℳ mass hm_bij mu
  | 4 => (affineDilate A₀ lam).toEquiv | 5 => smulEquiv lam
  | 6 => (affineDilate t₀ tau).toEquiv | 7 => smulEquiv tau

theorem gravityDilationEquiv_def
    (ℒ 𝒯 ℳ Particles A V mathsfT T : Type v)
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℳ : Set ℳ} (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (hm_bij : Function.Bijective mass) (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal) :
    gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T hPℳ mass hm_bij A₀ t₀ lam tau mu = fun
      | 0 => smulEquiv lam | 1 => smulEquiv tau | 2 => smulEquiv mu
      | 3 => particleMassDilateEquiv hPℳ mass hm_bij mu
      | 4 => (affineDilate A₀ lam).toEquiv | 5 => smulEquiv lam
      | 6 => (affineDilate t₀ tau).toEquiv | 7 => smulEquiv tau := rfl

section GravityDilationEquivSimp
variable {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
  [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
  [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
  {Pℳ : Set ℳ} (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
  (hm_bij : Function.Bijective mass) (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal)

@[simp] theorem gravityDilationEquiv_apply_0 :
    gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T hPℳ mass hm_bij A₀ t₀ lam tau mu 0 =
      smulEquiv lam := rfl
@[simp] theorem gravityDilationEquiv_apply_1 :
    gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T hPℳ mass hm_bij A₀ t₀ lam tau mu 1 =
      smulEquiv tau := rfl
@[simp] theorem gravityDilationEquiv_apply_2 :
    gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T hPℳ mass hm_bij A₀ t₀ lam tau mu 2 =
      smulEquiv mu := rfl
@[simp] theorem gravityDilationEquiv_apply_3 :
    gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T hPℳ mass hm_bij A₀ t₀ lam tau mu 3 =
      particleMassDilateEquiv hPℳ mass hm_bij mu := rfl
@[simp] theorem gravityDilationEquiv_apply_4 :
    gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T hPℳ mass hm_bij A₀ t₀ lam tau mu 4 =
      (affineDilate A₀ lam).toEquiv := rfl
@[simp] theorem gravityDilationEquiv_apply_5 :
    gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T hPℳ mass hm_bij A₀ t₀ lam tau mu 5 =
      smulEquiv lam := rfl
@[simp] theorem gravityDilationEquiv_apply_6 :
    gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T hPℳ mass hm_bij A₀ t₀ lam tau mu 6 =
      (affineDilate t₀ tau).toEquiv := rfl
@[simp] theorem gravityDilationEquiv_apply_7 :
    gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T hPℳ mass hm_bij A₀ t₀ lam tau mu 7 =
      smulEquiv tau := rfl

/-- Transporting an experiment along `gravityDilationEquiv` coincides with `simTransformExp`. -/
theorem transportGravExp_gravityDilationEquiv
    (exp : GravitationalExperiment Particles mathsfT A) :
    transportGravExp
        (gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
          hPℳ mass hm_bij A₀ t₀ lam tau mu 3)
        (gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
          hPℳ mass hm_bij A₀ t₀ lam tau mu 6)
        (gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
          hPℳ mass hm_bij A₀ t₀ lam tau mu 4)
        exp =
      simTransformExp hPℳ mass hm_bij A₀ t₀ lam tau mu exp := by
  rw [transportGravExp_def, simTransformExp_def]
  simp only [gravityDilationEquiv_apply_3, gravityDilationEquiv_apply_6,
    gravityDilationEquiv_apply_4, particleMassDilateEquiv_def,
    AffineEquiv.coe_toEquiv, AffineEquiv.coe_symm_toEquiv]
end GravityDilationEquivSimp

section GravityDilationAut
variable {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
  [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
  [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
  {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}

/-- **`gravityDilationEquiv_in_aut_iff`** (`\label{lineinv}`, `L1467–1496`): the candidate
similarity bijection `g = (λ, τ, μ)` preserves `gravStructure M` iff `λ τ⁻² = λ⁻² μ`. -/
theorem gravityDilationEquiv_in_aut_iff
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal) :
    gravityScheme.map
        (gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
          M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu)
        (gravStructure M) = gravStructure M ↔
      lam.1 * tau.1 ^ (-2 : ℤ) = lam.1 ^ (-2 : ℤ) * mu.1 := by
  let g := gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
    M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu
  constructor
  · intro hmap
    have hexp_set : toSet (gravExpPart (gravityScheme.map g (gravStructure M))) =
        toSet (gravExpPart (gravStructure M)) :=
      congrArg (fun σ ↦ toSet (gravExpPart σ)) hmap
    change gravExpItemScheme.map g '' (encodeGravExp '' M.experiments) =
      encodeGravExp '' M.experiments at hexp_set
    rw [← Set.image_comp, show gravExpItemScheme.map g ∘ encodeGravExp =
        encodeGravExp ∘ simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu from
        funext fun e ↦ (encodeGravExp_map g e).trans
          (congrArg encodeGravExp (transportGravExp_gravityDilationEquiv
            M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu e)),
      Set.image_comp] at hexp_set
    obtain ⟨Γ, hΓ, hax⟩ := M.axTN
    obtain ⟨m₀, hm₀⟩ := M.posRay_ℳ.nonempty
    obtain ⟨p₀, _⟩ := M.mass_bijective.2 ⟨m₀, hm₀⟩
    let exp0 := circularTwoBodyOrbit (A := A) (mathsfT := mathsfT)
      M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ p₀ p₀
    have hexp0 : exp0 ∈ M.experiments :=
      (hax exp0).mpr (satisfiesGravAxiom_circularTwoBodyOrbit
        M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ hΓ p₀ p₀)
    have him : encodeGravExp (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu exp0) ∈
        encodeGravExp (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) '' M.experiments := by
      rw [← hexp_set]
      exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hexp0)
    obtain ⟨exp1, hexp1, heq⟩ := him
    have huniv : (simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu
        exp0).timeDomain = Set.univ := by
      rw [simTransformExp_timeDomain, circularTwoBodyOrbit_timeDomain, Set.image_univ]
      exact (affineDilate t₀ tau).surjective.range_eq
    have hsim0 : SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ
        (simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu exp0) :=
      (hax _).mp (encodeGravExp_eq_of_timeDomain_univ huniv heq ▸ hexp1)
    have hsat0 : SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ exp0 :=
      (hax exp0).mp hexp0
    have hN : exp0.numParticles = 2 := circularTwoBodyOrbit_numParticles _ _ _ _ _ _ _
    have hexp_univ : exp0.timeDomain = Set.univ :=
      circularTwoBodyOrbit_timeDomain _ _ _ _ _ _ _
    rcases hexp : exp0 with ⟨N, P, I, x⟩
    rw [hexp] at hN hsat0 hsim0 hexp_univ
    subst hN
    let t₁ : mathsfT := Classical.arbitrary mathsfT
    have ht₁ : t₁ ∈ I := by dsimp only at hexp_univ; rw [hexp_univ]; exact Set.mem_univ t₁
    rw [satisfiesGravAxiom_def] at hsat0 hsim0
    let sim := simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu ⟨2, P, I, x⟩
    have heom_s := hsim0.2.2.2.2.1 (affineDilate t₀ tau t₁)
      (by rw [simTransformExp_timeDomain]; exact ⟨t₁, ht₁, rfl⟩)
      (Fin.cast (simTransformExp_numParticles M.posRay_ℳ M.mass M.mass_bijective
        A₀ t₀ lam tau mu ⟨2, P, I, x⟩).symm 0)
    have htraj : sim.trajectory (Fin.cast (simTransformExp_numParticles M.posRay_ℳ M.mass
          M.mass_bijective A₀ t₀ lam tau mu ⟨2, P, I, x⟩).symm 0) =
        fun t' ↦ affineDilate A₀ lam (x 0 ((affineDilate t₀ tau).symm t')) :=
      funext fun t' ↦ simTransformExp_trajectory M.posRay_ℳ M.mass M.mass_bijective
        A₀ t₀ lam tau mu ⟨2, P, I, x⟩ 0 t'
    have hacc_l : accelerationOf M.timeMetric (sim.trajectory (Fin.cast
          (simTransformExp_numParticles M.posRay_ℳ M.mass M.mass_bijective
            A₀ t₀ lam tau mu ⟨2, P, I, x⟩).symm 0)) (affineDilate t₀ tau t₁) =
        (lam.1 * tau.1 ^ (-2 : ℤ)) • accelerationOf M.timeMetric (x 0) t₁ := by
      rw [htraj, accelerationOf_simTransformExp]
    have hacc_r : gravAcc M.spaceMetric M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass Γ sim.particles
          sim.trajectory (affineDilate t₀ tau t₁)
          (Fin.cast (simTransformExp_numParticles M.posRay_ℳ M.mass M.mass_bijective
            A₀ t₀ lam tau mu ⟨2, P, I, x⟩).symm 0) =
        (lam.1 ^ (-2 : ℤ) * mu.1) •
          gravAcc M.spaceMetric M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass Γ P x t₁ 0 :=
      gravAcc_simTransformExp M.spaceMetric M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass
        M.mass_bijective A₀ t₀ lam tau mu Γ P I x t₁ 0
    change accelerationOf M.timeMetric (sim.trajectory (Fin.cast
          (simTransformExp_numParticles M.posRay_ℳ M.mass M.mass_bijective
            A₀ t₀ lam tau mu ⟨2, P, I, x⟩).symm 0)) (affineDilate t₀ tau t₁) =
        gravAcc M.spaceMetric M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass Γ sim.particles
          sim.trajectory (affineDilate t₀ tau t₁)
          (Fin.cast (simTransformExp_numParticles M.posRay_ℳ M.mass M.mass_bijective
            A₀ t₀ lam tau mu ⟨2, P, I, x⟩).symm 0) at heom_s
    rw [hacc_l, hacc_r, hsat0.2.2.2.2.1 t₁ ht₁ 0] at heom_s
    exact smul_left_injective ℝ (gravAcc_ne_zero_of_numParticles_two M.spaceMetric
      M.timeMetric.posRay_𝒱 M.posRay_ℳ M.mass hΓ P x t₁ (hsat0.2.2.2.1 t₁ ht₁ 0 1 zero_ne_one) 0)
      heom_s
  · intro hline
    refine gravStructure_map_eq M g
      (mkGravVecPos_map_smul g 0 M.spaceMetric.posRay_𝒱 lam (fun _ ↦ rfl))
      (mkGravVecPos_map_smul g 1 M.timeMetric.posRay_𝒱 tau (fun _ ↦ rfl))
      (mkGravVecPos_map_smul g 2 M.posRay_ℳ mu (fun _ ↦ rfl))
      (mkGravVecOps_map_linear g 5 (smulLinearEquiv lam.2.ne') (fun _ ↦ rfl))
      (mkGravTorsor_map_affine g 5 4 (affineDilate A₀ lam) (fun _ ↦ rfl)
        (fun v ↦ (affineDilate_linear_apply A₀ lam v).symm))
      (mkGravInner_map_scale g 5 0 M.spaceMetric lam.1 lam.2.ne' (smulLinearEquiv lam.2.ne')
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun v₁ v₂ ↦ by simp [smul_smul]))
      (mkGravVecOps_map_linear g 7 (smulLinearEquiv tau.2.ne') (fun _ ↦ rfl))
      (mkGravTorsor_map_affine g 7 6 (affineDilate t₀ tau) (fun _ ↦ rfl)
        (fun w ↦ (affineDilate_linear_apply t₀ tau w).symm))
      (mkGravInner_map_scale g 7 1 M.timeMetric tau.1 tau.2.ne' (smulLinearEquiv tau.2.ne')
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun t₁ t₂ ↦ by simp [smul_smul]))
      (gravMass_map_eq g M.mass (fun p ↦ by simp [g, mass_particleMassDilateEquiv]))
      (gravExpSet_map_eq g M.experiments fun exp ↦ ?_)
    rw [show transportGravExp (g 3) (g 6) (g 4) exp =
        simTransformExp M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu exp from
      transportGravExp_gravityDilationEquiv M.posRay_ℳ M.mass M.mass_bijective
        A₀ t₀ lam tau mu exp]
    exact (similarity_automorphism_iff_lineinv M A₀ t₀ lam tau mu).mpr hline exp

/-- Equivalent `AutGroup` criterion: `λ³ τ⁻² μ⁻¹ = 1` (`L1494`). -/
theorem gravityDilationEquiv_in_aut_iff_dilate_eq_one
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal) :
    gravityScheme.map
        (gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
          M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu)
        (gravStructure M) = gravStructure M ↔
      lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ) = 1 :=
  (gravityDilationEquiv_in_aut_iff M A₀ t₀ lam tau mu).trans (lineinv_iff lam tau mu)

/-- Two-dimensional subgroup of similarity automorphisms in `AutGroup` satisfying
`λ³ τ⁻² μ⁻¹ = 1` (`L1493–1501`). -/
noncomputable def gravitySimilarityAut
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal)
    (hsim : lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ) = 1) :
    AutGroup ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      gravityScheme (gravStructure M) where
  val := gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
    M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu
  property := (gravityDilationEquiv_in_aut_iff_dilate_eq_one M A₀ t₀ lam tau mu).mpr hsim

@[simp] theorem gravitySimilarityAut_coe
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) (lam tau mu : PosReal)
    (hsim : lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ) = 1) :
    (gravitySimilarityAut M A₀ t₀ lam tau mu hsim).1 =
      gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
        M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu := by
  unfold gravitySimilarityAut; rfl

/-- Kepler specialization (`μ = 1`, `λ³ = τ²`) inside `AutGroup` (`L1502–1503`). -/
noncomputable def keplerSimilarityAut
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) (lam tau : PosReal) (hkepler : lam.1 ^ 3 = tau.1 ^ 2) :
    AutGroup ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      gravityScheme (gravStructure M) :=
  gravitySimilarityAut M A₀ t₀ lam tau 1 <| by
    rw [hkepler, Positive.val_one, one_zpow, mul_one, zpow_neg, zpow_two]
    field_simp [tau.2.ne']

@[simp] theorem keplerSimilarityAut_coe
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) (lam tau : PosReal) (hkepler : lam.1 ^ 3 = tau.1 ^ 2) :
    (keplerSimilarityAut M A₀ t₀ lam tau hkepler).1 =
      gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
        M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau 1 := by
  unfold keplerSimilarityAut; exact gravitySimilarityAut_coe M A₀ t₀ lam tau 1 _

/-- Exclusion of pure mass dilations `(1, 1, μ)` (`μ ≠ 1`) from `AutGroup` (`L1504–1506`). -/
theorem pure_mass_dilation_not_in_AutGroup
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (A₀ : A) (t₀ : mathsfT) {mu : PosReal} (hmu : mu ≠ 1) :
    gravityScheme.map
        (gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
          M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu)
        (gravStructure M) ≠ gravStructure M ∧
      ¬ ∃ f : AutGroup ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
          gravityScheme (gravStructure M),
        f.1 = gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
          M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu := by
  have hne : gravityScheme.map
      (gravityDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T
        M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu)
      (gravStructure M) ≠ gravStructure M := by
    intro h
    have h1 := (gravityDilationEquiv_in_aut_iff_dilate_eq_one M A₀ t₀ 1 1 mu).mp h
    simp only [Positive.val_one, one_pow, one_zpow, one_mul, zpow_neg, zpow_one, inv_one] at h1
    rw [inv_eq_one] at h1
    exact hmu (Subtype.ext h1)
  exact ⟨hne, fun ⟨f, hf⟩ ↦ hne (hf ▸ f.2)⟩

end GravityDilationAut
end SimilarityAut

/-! ### `encodeGravExp` domain faithfulness -/

section DomainFaithfulness

private lemma mem_nhds_zero_of_isOpenTimeInterval
    {𝒯 : Type u} {T mathsfT : Type*} [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup T] [Module ℝ T]
    [AddTorsor T mathsfT] {P𝒯 : Set 𝒯} (ET : OneDimEuclideanSpace P𝒯 T)
    {PT : Set T} (hPT : IsOneDimPosRay PT) {I : Set mathsfT} (hI : IsOpenTimeInterval T I)
    {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {t : mathsfT} (ht : t ∈ I) :
    {s : ℝ | s • unitTimeVec ET hPT hu𝒯 +ᵥ t ∈ I} ∈ 𝓝 (0 : ℝ) := by
  obtain ⟨_, a, b, rfl⟩ := (isOpenTimeInterval_iff_of_orient hPT I).mp hI
  set e := unitTimeVec ET hPT hu𝒯
  have he : e ∈ PT := unitTimeVec_mem ET hPT hu𝒯
  rw [mem_openTimeInterval_iff] at ht
  have h_bot : ∃ δa : ℝ, 0 < δa ∧ ∀ s : ℝ, |s| < δa →
      ∀ t_a : mathsfT, a = (t_a : WithBot mathsfT) → (s • e +ᵥ t) -ᵥ t_a ∈ PT := by
    cases a with
    | bot => exact ⟨1, one_pos, fun _ _ _ h ↦ absurd h (by simp)⟩
    | coe t_a =>
      obtain ⟨c₁, hc₁, hc₁_eq⟩ := (hPT.mem_iff_exists_pos_smul he (t -ᵥ t_a)).mp ht.1
      refine ⟨c₁, hc₁, fun s hs t_a' h ↦ ?_⟩
      obtain rfl : t_a = t_a' := Option.some.inj h
      have hs1 : 0 < s + c₁ := by linarith [(abs_lt.mp hs).1]
      rw [vadd_vsub_assoc, hc₁_eq, ← add_smul]
      exact hPT.smul_mem hs1 he
  have h_top : ∃ δb : ℝ, 0 < δb ∧ ∀ s : ℝ, |s| < δb →
      ∀ t_b : mathsfT, b = (t_b : WithTop mathsfT) → t_b -ᵥ (s • e +ᵥ t) ∈ PT := by
    cases b with
    | top => exact ⟨1, one_pos, fun _ _ _ h ↦ absurd h (by simp)⟩
    | coe t_b =>
      obtain ⟨c₂, hc₂, hc₂_eq⟩ := (hPT.mem_iff_exists_pos_smul he (t_b -ᵥ t)).mp ht.2
      refine ⟨c₂, hc₂, fun s hs t_b' h ↦ ?_⟩
      obtain rfl : t_b = t_b' := Option.some.inj h
      have hs2 : 0 < c₂ - s := by linarith [(abs_lt.mp hs).2]
      rw [vsub_vadd_eq_vsub_sub, hc₂_eq, ← sub_smul]
      exact hPT.smul_mem hs2 he
  obtain ⟨δa, hδa_pos, hδa⟩ := h_bot
  obtain ⟨δb, hδb_pos, hδb⟩ := h_top
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) (lt_min hδa_pos hδb_pos)) ?_
  intro s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [Set.mem_ofPred_eq, mem_openTimeInterval_iff]
  refine ⟨?_, ?_⟩
  · cases a with
    | bot => trivial
    | coe t_a => exact hδa s (lt_of_lt_of_le hs (min_le_left _ _)) t_a rfl
  · cases b with
    | top => trivial
    | coe t_b => exact hδb s (lt_of_lt_of_le hs (min_le_right _ _)) t_b rfl

private lemma hasVelocityAt_congr_on_isOpenTimeInterval
    {𝒯 : Type u} {T mathsfT W P_sp : Type*} [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup T]
    [Module ℝ T] [AddTorsor T mathsfT] [AddCommGroup W] [Module ℝ W] [AddTorsor W P_sp]
    {P𝒯 : Set 𝒯} (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    {I : Set mathsfT} (hI : IsOpenTimeInterval T I) (y₁ y₂ : mathsfT → P_sp)
    (hy : ∀ t ∈ I, y₁ t = y₂ t) {t : mathsfT} (ht : t ∈ I) (v : W ⊗[ℝ] Dual ℝ 𝒯) :
    HasVelocityAt ET hPT y₁ t v ↔ HasVelocityAt ET hPT y₂ t v := by
  simp only [hasVelocityAt_def]
  refine forall₃_congr fun u𝒯 hu𝒯 φ ↦ ?_
  have hev : (fun s : ℝ ↦ φ (y₁ (s • unitTimeVec ET hPT hu𝒯 +ᵥ t) -ᵥ y₁ t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ φ (y₂ (s • unitTimeVec ET hPT hu𝒯 +ᵥ t) -ᵥ y₂ t)) := by
    refine Filter.eventually_of_mem (mem_nhds_zero_of_isOpenTimeInterval ET hPT hI hu𝒯 ht) ?_
    intro s hs
    dsimp only
    rw [hy _ hs, hy _ ht]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq hev.symm, fun h ↦ h.congr_of_eventuallyEq hev⟩

private lemma velocity_congr_on_isOpenTimeInterval
    {𝒯 : Type u} {T mathsfT W P_sp : Type*} [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup T]
    [Module ℝ T] [AddTorsor T mathsfT] [AddCommGroup W] [Module ℝ W] [AddTorsor W P_sp]
    {P𝒯 : Set 𝒯} (ET : OneDimEuclideanSpace P𝒯 T) {PT : Set T} (hPT : IsOneDimPosRay PT)
    {I : Set mathsfT} (hI : IsOpenTimeInterval T I) (y₁ y₂ : mathsfT → P_sp)
    (hy : ∀ t ∈ I, y₁ t = y₂ t) {t : mathsfT} (ht : t ∈ I) :
    velocity ET hPT y₁ t = velocity ET hPT y₂ t := by
  classical
  by_cases hex : ∃ v, HasVelocityAt ET hPT y₁ t v
  · obtain ⟨v, hv⟩ := hex
    rw [hv.velocity_eq,
      ((hasVelocityAt_congr_on_isOpenTimeInterval ET hPT hI y₁ y₂ hy ht v).mp hv).velocity_eq]
  · rw [velocity_eq_zero_of_not_exists hex, velocity_eq_zero_of_not_exists]
    rintro ⟨v, hv⟩
    exact hex ⟨v, (hasVelocityAt_congr_on_isOpenTimeInterval ET hPT hI y₁ y₂ hy ht v).mpr hv⟩

private lemma accelerationOf_congr_on_isOpenTimeInterval
    {𝒯 : Type u} {T mathsfT V A : Type*} [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup T]
    [Module ℝ T] [AddTorsor T mathsfT] [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    {P𝒯 : Set 𝒯} (ET : OneDimEuclideanSpace P𝒯 T) {I : Set mathsfT}
    (hI : IsOpenTimeInterval T I) (y₁ y₂ : mathsfT → A) (hy : ∀ t ∈ I, y₁ t = y₂ t)
    {t : mathsfT} (ht : t ∈ I) :
    accelerationOf ET y₁ t = accelerationOf ET y₂ t := by
  obtain ⟨PT, hPT⟩ := exists_timeOrientation ET
  rw [← acceleration_eq_accelerationOf ET hPT, ← acceleration_eq_accelerationOf ET hPT,
    acceleration_def, acceleration_def]
  have hvel : ∀ s ∈ I, velocity ET hPT y₁ s = velocity ET hPT y₂ s := fun s hs ↦
    velocity_congr_on_isOpenTimeInterval ET hPT hI y₁ y₂ hy hs
  rw [velocity_congr_on_isOpenTimeInterval ET hPT hI (velocity ET hPT y₁)
    (velocity ET hPT y₂) hvel ht]

/-- `encodeGravExp exp₁ = encodeGravExp exp₂` implies equal particle counts. -/
theorem encodeGravExp_numParticles_eq {B : Fin 8 → Type v}
    {exp₁ exp₂ : GravitationalExperiment (B 3) (B 6) (B 4)}
    (h : encodeGravExp exp₁ = encodeGravExp exp₂) :
    exp₁.numParticles = exp₂.numParticles := by
  rw [encodeGravExp_def, encodeGravExp_def] at h
  exact Nat.cast_injective (congrArg ULift.down (Prod.mk.inj (congrArg toProd h)).1)

/-- `encodeGravExp exp₁ = encodeGravExp exp₂` implies equal time domains. -/
theorem encodeGravExp_timeDomain_eq {B : Fin 8 → Type v}
    {exp₁ exp₂ : GravitationalExperiment (B 3) (B 6) (B 4)}
    (h : encodeGravExp exp₁ = encodeGravExp exp₂) :
    exp₁.timeDomain = exp₂.timeDomain := by
  rw [encodeGravExp_def, encodeGravExp_def] at h
  have h1 := Prod.mk.inj (congrArg toProd h)
  have h2 := Prod.mk.inj (congrArg toProd h1.2)
  have h3 := Prod.mk.inj (congrArg toProd h2.2)
  have hI_eq := congrArg toSet h3.1
  simp only [EchelonScheme.toSet_ofSet] at hI_eq
  exact Set.ext fun t ↦ iff_of_eq (congrArg (ofPrin (a := 1) (A := ohmAux) (B := B) t ∈ ·) hI_eq)

/-- `encodeGravExp exp₁ = encodeGravExp exp₂` implies equal particle assignments. -/
theorem encodeGravExp_particles_eq {B : Fin 8 → Type v}
    {exp₁ exp₂ : GravitationalExperiment (B 3) (B 6) (B 4)}
    (h : encodeGravExp exp₁ = encodeGravExp exp₂) (i : Fin exp₁.numParticles) :
    exp₁.particles i = exp₂.particles (i.cast (encodeGravExp_numParticles_eq h)) := by
  have hN := encodeGravExp_numParticles_eq h
  rcases exp₁ with ⟨N₁, P₁, I₁, x₁⟩
  rcases exp₂ with ⟨N₂, P₂, I₂, x₂⟩
  dsimp only at hN i ⊢
  subst hN
  rw [encodeGravExp_def, encodeGravExp_def] at h
  have h1 := Prod.mk.inj (congrArg toProd h)
  have h2 := Prod.mk.inj (congrArg toProd h1.2)
  have hP_eq := congrArg toSet h2.1
  simp only [EchelonScheme.toSet_ofSet] at hP_eq
  have hi : ofProd (ofAux (i : ℝ), ofPrin (P₁ i)) ∈ ({p | ∃ j : Fin N₁,
      p.1.down = (j : ℝ) ∧ p.2.down = P₁ j} :
        Set ((EchelonScheme.prod (.aux 0) (.prin 3)).eval ohmAux B)) := ⟨i, rfl, rfl⟩
  rw [hP_eq] at hi
  obtain ⟨j, hj, hpj⟩ := hi
  change (i : ℝ) = (j : ℝ) at hj
  change P₁ i = P₂ j at hpj
  obtain rfl : i = j := Fin.ext (Nat.cast_injective hj)
  exact hpj

/-- `encodeGravExp exp₁ = encodeGravExp exp₂` implies trajectory agreement on `timeDomain`. -/
theorem encodeGravExp_trajectory_eq_on {B : Fin 8 → Type v}
    {exp₁ exp₂ : GravitationalExperiment (B 3) (B 6) (B 4)}
    (h : encodeGravExp exp₁ = encodeGravExp exp₂) (i : Fin exp₁.numParticles)
    {t : B 6} (ht : t ∈ exp₁.timeDomain) :
    exp₁.trajectory i t = exp₂.trajectory (i.cast (encodeGravExp_numParticles_eq h)) t := by
  have hN := encodeGravExp_numParticles_eq h
  rcases exp₁ with ⟨N₁, P₁, I₁, x₁⟩
  rcases exp₂ with ⟨N₂, P₂, I₂, x₂⟩
  dsimp only at hN ht i ⊢
  subst hN
  rw [encodeGravExp_def, encodeGravExp_def] at h
  have h1 := Prod.mk.inj (congrArg toProd h)
  have h2 := Prod.mk.inj (congrArg toProd h1.2)
  have h3 := Prod.mk.inj (congrArg toProd h2.2)
  have hx_eq := congrArg toSet h3.2
  simp only [EchelonScheme.toSet_ofSet] at hx_eq
  have hi : ofProd (ofAux (i : ℝ), ofProd (ofPrin t, ofPrin (x₁ i t))) ∈ ({q | ∃ j : Fin N₁,
      q.1.down = (j : ℝ) ∧ q.2.1.down ∈ I₁ ∧ q.2.2.down = x₁ j q.2.1.down} :
        Set ((EchelonScheme.prod (.aux 0) (.prod (.prin 6) (.prin 4))).eval ohmAux B)) :=
    ⟨i, rfl, ht, rfl⟩
  rw [hx_eq] at hi
  obtain ⟨j, hj, _, hxj⟩ := hi
  change (i : ℝ) = (j : ℝ) at hj
  change x₁ i t = x₂ j t at hxj
  obtain rfl : i = j := Fin.ext (Nat.cast_injective hj)
  exact hxj

/-- Domain faithfulness of `SatisfiesGravAxiom`: trajectories agreeing on `I` satisfy Axiom `TN` 1
simultaneously. -/
theorem satisfiesGravAxiom_congr_on_timeDomain
    {ℒ 𝒯 ℳ : Type u} {Particles A V mathsfT T : Type*}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (EV : ThreeDimEuclideanSpace Pℒ V) (ET : OneDimEuclideanSpace P𝒯 T)
    (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    {N : ℕ} (P : Fin N → Particles) (I : Set mathsfT) (x₁ x₂ : Fin N → mathsfT → A)
    (hx : ∀ i, ∀ t ∈ I, x₁ i t = x₂ i t) :
    SatisfiesGravAxiom EV ET hPℳ mass Γ ⟨N, P, I, x₁⟩ ↔
      SatisfiesGravAxiom EV ET hPℳ mass Γ ⟨N, P, I, x₂⟩ := by
  have hcongr : ∀ {x y : Fin N → mathsfT → A}, (∀ i, ∀ t ∈ I, x i t = y i t) →
      SatisfiesGravAxiom EV ET hPℳ mass Γ ⟨N, P, I, x⟩ →
      SatisfiesGravAxiom EV ET hPℳ mass Γ ⟨N, P, I, y⟩ := by
    intro x y hxy hsat
    have : FiniteDimensional ℝ V := EV.finiteDimensional_of_pos (by decide)
    have : Nontrivial T := Module.nontrivial_of_finrank_eq_succ ET.finrank_V
    obtain ⟨e, he⟩ := exists_ne (0 : T)
    obtain ⟨b, _, _⟩ := EV.exists_orthogonal_basis_of_equal_norm EV.posRay_𝒱.nonempty.some_mem
    rw [satisfiesGravAxiom_def] at hsat ⊢
    dsimp only at hsat ⊢
    obtain ⟨hN, hI, hreg, hcoll, heom, hmax⟩ := hsat
    refine ⟨hN, hI, fun i ↦ ?_, fun t ht i j hij ↦ ?_, fun t ht i ↦ ?_, ?_⟩
    · rw [isContDiffTrajectoryOn_iff ET.finrank_V (Classical.arbitrary mathsfT)
          (Classical.arbitrary A) he b]
      have hr := hreg i
      rw [isContDiffTrajectoryOn_iff ET.finrank_V (Classical.arbitrary mathsfT)
          (Classical.arbitrary A) he b] at hr
      exact hr.congr fun s hs ↦ by
        change s • e +ᵥ Classical.arbitrary mathsfT ∈ I at hs
        rw [hxy i _ hs]
    · rw [← hxy i t ht, ← hxy j t ht]
      exact hcoll t ht i j hij
    · have hacc := accelerationOf_congr_on_isOpenTimeInterval ET hI (x i) (y i) (hxy i) ht
      have hgrav : gravAcc EV ET.posRay_𝒱 hPℳ mass Γ P x t i =
          gravAcc EV ET.posRay_𝒱 hPℳ mass Γ P y t i := by
        have huℒ := EV.posRay_𝒱.nonempty.some_mem
        have hu𝒯 := ET.posRay_𝒱.nonempty.some_mem
        have huℳ := hPℳ.nonempty.some_mem
        rw [gravAcc_def, gravAcc_def, gravSum_eq_sum_units EV ET.posRay_𝒱 hPℳ mass huℒ hu𝒯 huℳ,
          gravSum_eq_sum_units EV ET.posRay_𝒱 hPℳ mass huℒ hu𝒯 huℳ]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hxy j t ht, hxy i t ht]
      rw [← hacc, ← hgrav, heom t ht i]
    · rw [isMaximalCollisionFree_def] at hmax ⊢
      intro PT hPT a b hIab
      have hend (t_e : mathsfT) :
          EndpointCollisionAt T V I x t_e → EndpointCollisionAt T V I y t_e := by
        rw [endpointCollisionAt_def, endpointCollisionAt_def]
        rintro ⟨i, j, hij, p, hi, hj⟩
        have hfl (k : Fin N) : x k =ᶠ[affNhdsW T mathsfT t_e I] y k := by
          let _ : TopologicalSpace mathsfT := canonicalAffineTopology T mathsfT
          exact Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hxy k s hs
        exact ⟨i, j, hij, p, hi.congr' (hfl i), hj.congr' (hfl j)⟩
      obtain ⟨ha, hb⟩ := hmax PT hPT a b hIab
      exact ⟨by cases a with | bot => trivial | coe t_a => exact hend t_a ha,
        by cases b with | top => trivial | coe t_b => exact hend t_b hb⟩
  exact ⟨hcongr hx, hcongr fun i t ht ↦ (hx i t ht).symm⟩

/-- `encodeGravExp exp₁ = encodeGravExp exp₂` implies `SatisfiesGravAxiom` equivalence
(`exp₁` and `exp₂` agree on `timeDomain`). -/
theorem satisfiesGravAxiom_congr_of_encodeGravExp_eq
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (EV : ThreeDimEuclideanSpace Pℒ V) (ET : OneDimEuclideanSpace P𝒯 T)
    (hPℳ : IsOneDimPosRay Pℳ) (mass : Particles → {m : ℳ // m ∈ Pℳ})
    (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)
    {exp₁ exp₂ : GravitationalExperiment Particles mathsfT A}
    (h : encodeGravExp (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) exp₁ =
      encodeGravExp (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) exp₂) :
    SatisfiesGravAxiom EV ET hPℳ mass Γ exp₁ ↔ SatisfiesGravAxiom EV ET hPℳ mass Γ exp₂ := by
  have hN := encodeGravExp_numParticles_eq h
  have hP := encodeGravExp_particles_eq h
  have hI := encodeGravExp_timeDomain_eq h
  have hx := encodeGravExp_trajectory_eq_on h
  rcases exp₁ with ⟨N₁, P₁, I₁, x₁⟩
  rcases exp₂ with ⟨N₂, P₂, I₂, x₂⟩
  dsimp only at hN hP hI hx
  subst hN
  obtain rfl : P₁ = P₂ := funext hP
  subst hI
  exact satisfiesGravAxiom_congr_on_timeDomain EV ET hPℳ mass Γ P₁ I₁ x₁ x₂ hx

/-- Membership in `encodeGravExp '' M.experiments` recovers exact membership in `M.experiments`. -/
theorem encodeGravExp_mem_image_experiments_iff
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (exp : GravitationalExperiment Particles mathsfT A) :
    encodeGravExp (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) exp ∈
        encodeGravExp (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) '' M.experiments ↔
      exp ∈ M.experiments := by
  refine ⟨fun ⟨exp', hexp', heq⟩ ↦ ?_, fun h ↦ Set.mem_image_of_mem _ h⟩
  obtain ⟨Γ, _, hax⟩ := M.axTN
  exact (hax exp).mpr
    ((satisfiesGravAxiom_congr_of_encodeGravExp_eq M.spaceMetric M.timeMetric
      M.posRay_ℳ M.mass Γ heq).mp ((hax exp').mp hexp'))

/-- Transportability of `ΣN` under `pureDilationEquiv` stated directly via `gravExpPart` and
`encodeGravExp` domain faithfulness. -/
theorem pureDilationEquiv_transport_const_of_gravExpPart
    {ℒ 𝒯 ℳ Particles A V mathsfT T : Type v}
    [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (lam tau mu : PosReal) {Γ Γ' : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim}
    (hΓ : Γ ∈ derivedPos (mechPos Pℒ P𝒯 Pℳ) gammaDim)
    (hax : ∀ exp, exp ∈ M.experiments ↔
      SatisfiesGravAxiom M.spaceMetric M.timeMetric M.posRay_ℳ M.mass Γ exp)
    (hax' : ∀ exp, encodeGravExp (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) exp ∈
        toSet (gravExpPart (gravityScheme.map
          (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu) (gravStructure M))) ↔
      SatisfiesGravAxiom (dilateSpaceMetric M.spaceMetric lam)
        (dilateTimeMetric M.timeMetric tau) M.posRay_ℳ (dilateMass M.posRay_ℳ M.mass mu)
        Γ' exp) :
    gravitySpecies.axiomPred (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
        (gravityScheme.map (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu)
          (gravStructure M)) ∧
      Γ' = dilateGamma lam tau mu Γ ∧
      dilateGamma lam tau mu Γ = (lam.1 ^ 3 * tau.1 ^ (-2 : ℤ) * mu.1 ^ (-1 : ℤ)) • Γ := by
  refine pureDilationEquiv_transport_const M lam tau mu hΓ hax fun exp ↦ ?_
  rw [dilateModel_experiments, ← encodeGravExp_mem_image_experiments_iff M exp]
  have hpart : toSet (gravExpPart (gravityScheme.map
        (pureDilationEquiv ℒ 𝒯 ℳ Particles A V mathsfT T lam tau mu) (gravStructure M))) =
      encodeGravExp (B := gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) '' M.experiments := by
    rw [gravExpPart_pureDilationEquiv, gravStructure_def]; rfl
  rw [← hpart]
  exact hax' exp

end DomainFaithfulness

/-! ### Non-vacuous concrete witnesses on `canonicalNewtonianGravityModel` -/

section Witnesses

/-- Concrete similarity automorphism `(λ, τ, μ) = (2, 2, 2)` in `AutGroup` of
`gravStructure canonicalNewtonianGravityModel`. -/
theorem gravitySimilarityAut_two_witness :
    let M := canonicalNewtonianGravityModel
    let lam : PosReal := ⟨2, by norm_num⟩
    let tau : PosReal := ⟨2, by norm_num⟩
    let mu : PosReal := ⟨2, by norm_num⟩
    let A₀ : Fin 3 → ℝ := 0
    let t₀ : Fin 1 → ℝ := 0
    let f := gravitySimilarityAut M A₀ t₀ lam tau mu (by
      norm_num [lam, tau, mu, zpow_neg])
    f ≠ 1 ∧
      f.1 = gravityDilationEquiv ℝ ℝ ℝ {m : ℝ // m ∈ posRay ℝ} (Fin 3 → ℝ) (Fin 3 → ℝ)
        (Fin 1 → ℝ) (Fin 1 → ℝ) M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ lam tau mu ∧
      (f.1 0) 1 = 2 ∧ (f.1 1) 1 = 2 ∧ (f.1 2) 1 = 2 ∧
      ((f.1 3) ⟨1, mem_posRay_iff.mpr one_pos⟩).1 = 2 := by
  intro M lam tau mu A₀ t₀ f
  have hf0 : (f.1 0) 1 = 2 := by simp [f, lam]
  have hf3 : ((f.1 3) ⟨1, mem_posRay_iff.mpr one_pos⟩).1 = 2 := by
    have hmid : ((f.1 3) ⟨1, mem_posRay_iff.mpr one_pos⟩).1 =
        (M.mass ((f.1 3) ⟨1, mem_posRay_iff.mpr one_pos⟩)).1 := by
      simp [M, canonicalNewtonianGravityModel_mass]
    rw [hmid]
    simp only [f, gravitySimilarityAut_coe, gravityDilationEquiv_apply_3,
      mass_particleMassDilateEquiv]
    simp [mu, M, canonicalNewtonianGravityModel_mass]
  refine ⟨fun h1 ↦ by
    have := congrArg (fun g : AutGroup _ _ _ _ ↦ (g.1 0) 1) h1
    rw [AutGroup.one_apply, hf0] at this; norm_num at this,
    gravitySimilarityAut_coe M A₀ t₀ lam tau mu _, hf0,
    by simp [f, tau], by simp [f, mu], hf3⟩

/-- Concrete non-membership of the pure mass dilation `(1, 1, 2)` in `AutGroup` of
`gravStructure canonicalNewtonianGravityModel`. -/
theorem pure_mass_dilation_two_not_aut_witness :
    let M := canonicalNewtonianGravityModel
    let mu : PosReal := ⟨2, by norm_num⟩
    let A₀ : Fin 3 → ℝ := 0
    let t₀ : Fin 1 → ℝ := 0
    gravityScheme.map
        (gravityDilationEquiv ℝ ℝ ℝ {m : ℝ // m ∈ posRay ℝ} (Fin 3 → ℝ) (Fin 3 → ℝ)
          (Fin 1 → ℝ) (Fin 1 → ℝ) M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu)
        (gravStructure M) ≠ gravStructure M ∧
      ¬ ∃ f : AutGroup ohmAux
          (gravityPrincipal ℝ ℝ ℝ {m : ℝ // m ∈ posRay ℝ} (Fin 3 → ℝ) (Fin 3 → ℝ)
            (Fin 1 → ℝ) (Fin 1 → ℝ))
          gravityScheme (gravStructure M),
        f.1 = gravityDilationEquiv ℝ ℝ ℝ {m : ℝ // m ∈ posRay ℝ} (Fin 3 → ℝ) (Fin 3 → ℝ)
          (Fin 1 → ℝ) (Fin 1 → ℝ) M.posRay_ℳ M.mass M.mass_bijective A₀ t₀ 1 1 mu :=
  pure_mass_dilation_not_in_AutGroup canonicalNewtonianGravityModel 0 0 (mu := ⟨2, by norm_num⟩)
    (fun h ↦ by have := congrArg Subtype.val h; norm_num at this)

/-- Concrete non-automorphism pure range dilation `(2, 3, 5)` on
`canonicalNewtonianGravityModel`, transporting `Γ₀` to `(8 / 45) • Γ₀`. -/
theorem pureDilationEquiv_non_aut_witness :
    let M := canonicalNewtonianGravityModel
    let hP := isOneDimPosRay_posRay ℝ
    let hu : (1 : ℝ) ∈ posRay ℝ := mem_posRay_iff.mpr one_pos
    let Γ₀ := mechUnitMonomial hP hP hP hu hu hu gammaDim
    let lam : PosReal := ⟨2, by norm_num⟩
    let tau : PosReal := ⟨3, by norm_num⟩
    let mu : PosReal := ⟨5, by norm_num⟩
    let σ' := gravityScheme.map
      (pureDilationEquiv ℝ ℝ ℝ {m : ℝ // m ∈ posRay ℝ} (Fin 3 → ℝ) (Fin 3 → ℝ)
        (Fin 1 → ℝ) (Fin 1 → ℝ) lam tau mu) (gravStructure M)
    gravitySpecies.axiomPred
        (gravityPrincipal ℝ ℝ ℝ {m : ℝ // m ∈ posRay ℝ} (Fin 3 → ℝ) (Fin 3 → ℝ)
          (Fin 1 → ℝ) (Fin 1 → ℝ)) σ' ∧
      σ' ≠ gravStructure M ∧
      gravExpPart σ' = gravExpPart (gravStructure M) ∧
      dilateGamma lam tau mu Γ₀ = (8 / 45 : ℝ) • Γ₀ := by
  intro M hP hu Γ₀ lam tau mu σ'
  refine ⟨(gravitySpecies.transportable _ (gravStructure M)).mp (gravStructure_mem_axiomPred M),
    fun h ↦ by
      have hlam := ((pureDilationEquiv_aut_iff M lam tau mu).mp h).1
      have := congrArg Subtype.val hlam; norm_num [lam] at this,
    gravExpPart_pureDilationEquiv M lam tau mu, ?_⟩
  rw [dilateGamma_def]
  congr 1
  norm_num [lam, tau, mu, zpow_neg]

/-- Concrete nontrivial spatial translation and temporal reflection automorphisms in `AutGroup` of
`gravStructure canonicalNewtonianGravityModel`. -/
theorem euclideanSymmetry_two_witness :
    let M := canonicalNewtonianGravityModel
    let f_sp := spaceTranslationAut M ![1, 0, 0]
    let f_tm := timeReflectionAut M (0 : Fin 1 → ℝ)
    f_sp ≠ 1 ∧ f_tm ≠ 1 ∧
      (f_sp.1 4) (0 : Fin 3 → ℝ) = ![1, 0, 0] ∧
      (f_tm.1 6) (fun _ ↦ 1) = (fun _ ↦ -1) := by
  intro M f_sp f_tm
  have hsp : (f_sp.1 4) (0 : Fin 3 → ℝ) = ![1, 0, 0] := by
    rw [spaceTranslationAut_apply_four, vadd_eq_add, add_zero]
  have htm : (f_tm.1 6) (fun _ ↦ 1) = (fun _ ↦ -1) := by
    rw [timeReflectionAut_apply_six]; ext i; simp
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, hsp, htm⟩
  · have h10 : (f_sp.1 4) (0 : Fin 3 → ℝ) 0 = 0 := by
      conv_lhs => rw [h1, AutGroup.one_apply]
      rfl
    rw [hsp] at h10; norm_num at h10
  · have h10 : (f_tm.1 6) (fun _ ↦ 1) 0 = 1 := by
      conv_lhs => rw [h1, AutGroup.one_apply]
    rw [htm] at h10; norm_num at h10

end Witnesses

end Papers.arxiv_2404_19305
