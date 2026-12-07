module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v3), https://arxiv.org/abs/2404.19305v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_19305.GravityScheme
public import Papers.arxiv_2404_19305.GravityDilations
public import Papers.arxiv_2404_19305.GravitySymmetries
public import Papers.arxiv_2404_19305.NewtonianGravity
public import Papers.arxiv_2404_19305.SpeciesOfStructure
import Mathlib.Tactic.FieldSimp

/-!
# Species of Structure `ΣN` for Newtonian Gravitation

Formalizes transportability of `IsGravityStructure`, `gravitySpecies` (`ΣN`), principal-base
equivalences, and `gravStructure` (`SSPDRevision.tex`, Sections 5.1–5.3, `arXiv:2404.19305v3`)
under standard Lean axioms. Scheme definitions and `IsGravityStructure` live in `GravityScheme`;
`AutGroup` automorphisms live in `GravitySpeciesAut`; Section 6 observational reports live in
`GravityInterpretations`.

## Main declarations

* `Papers.arxiv_2404_19305.isGravityStructure_transportable` and
  `Papers.arxiv_2404_19305.gravitySpecies`: transportability of `IsGravityStructure` and `ΣN`.
* `Papers.arxiv_2404_19305.spaceIsometryEquiv` and
  `Papers.arxiv_2404_19305.timeIsometryEquiv`: spatial and temporal principal-base equivalences.
* `Papers.arxiv_2404_19305.gravStructure`,
  `Papers.arxiv_2404_19305.gravStructure_mem_axiomPred`, and
  `Papers.arxiv_2404_19305.gravStructure_map_eq`: canonical encoding of a
  `NewtonianGravityModel`, axiom membership, and equivariance criterion.

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2404_19305

universe u v w
open Module TensorProduct
open EchelonScheme (ofAux ofPrin ofProd ofSet toProd toSet)

@[instance_reducible]
private def transferAddCommGroup {X Y : Type*} [AddCommGroup X] (e : X ≃ Y) : AddCommGroup Y :=
  e.symm.addCommGroup
private def transferAddEquiv {X Y : Type*} [AddCommGroup X] (e : X ≃ Y) :
    let _ := transferAddCommGroup e; X ≃+ Y :=
  let _ := transferAddCommGroup e
  ⟨e, fun a b ↦ by change e (a + b) = e (e.symm (e a) + e.symm (e b)); simp⟩
@[instance_reducible]
private def transferModule {X Y : Type*} [AddCommGroup X] [Module ℝ X] (e : X ≃ Y) :
    let _ := transferAddCommGroup e; Module ℝ Y :=
  let _ := transferAddCommGroup e; (transferAddEquiv e).symm.module ℝ
private def transferLinearEquiv {X Y : Type*} [AddCommGroup X] [Module ℝ X] (e : X ≃ Y) :
    let _ := transferAddCommGroup e; let _ := transferModule e; X ≃ₗ[ℝ] Y :=
  let _ := transferAddCommGroup e; let _ := transferModule e
  ((transferAddEquiv e).symm.linearEquiv ℝ).symm
@[instance_reducible]
private def transferAddTorsor {V A V' A' : Type*} [AddCommGroup V] [AddTorsor V A]
    (eV : V ≃ V') (eA : A ≃ A') : let _ := transferAddCommGroup eV; AddTorsor V' A' :=
  let _ := transferAddCommGroup eV; let eAdd := transferAddEquiv eV
  { vadd := fun v' a' ↦ eA (eAdd.symm v' +ᵥ eA.symm a')
    zero_vadd := fun a' ↦ by
      change eA (eAdd.symm (0 : V') +ᵥ eA.symm a') =
        a'; rw [map_zero, zero_vadd, eA.apply_symm_apply]
    add_vadd := fun v₁' v₂' a' ↦ by
      change eA (eAdd.symm (v₁' + v₂') +ᵥ eA.symm a') = eA (eAdd.symm v₁' +ᵥ
        eA.symm (eA (eAdd.symm v₂' +ᵥ eA.symm a'))); rw [map_add, add_vadd, eA.symm_apply_apply]
    nonempty := ⟨eA (Classical.arbitrary A)⟩
    vsub := fun a₁' a₂' ↦ eAdd (eA.symm a₁' -ᵥ eA.symm a₂')
    vsub_vadd' := fun a₁' a₂' ↦ by
      change eA (eAdd.symm (eAdd (eA.symm a₁' -ᵥ eA.symm a₂')) +ᵥ eA.symm a₂') = a₁'
      rw [eAdd.symm_apply_apply, vsub_vadd, eA.apply_symm_apply]
    vadd_vsub' := fun v' a' ↦ by
      change eAdd (eA.symm (eA (eAdd.symm v' +ᵥ eA.symm a')) -ᵥ eA.symm a') = v'
      rw [eA.symm_apply_apply, vadd_vsub, eAdd.apply_symm_apply] }
private def transferAffineEquiv {V A V' A' : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    (eV : V ≃ V') (eA : A ≃ A') : let _ := transferAddCommGroup eV; let _ := transferModule eV
    let _ := transferAddTorsor eV eA; A ≃ᵃ[ℝ] A' :=
  let _ := transferAddCommGroup eV; let _ := transferModule eV; let _ := transferAddTorsor eV eA
  { toEquiv := eA, linear := transferLinearEquiv eV
    map_vadd' := fun a v ↦ by change eA (v +ᵥ a) = eA (eV.symm (eV v) +ᵥ eA.symm (eA a)); simp }
private lemma gravTorsorSet_map {B : Fin 8 → Type v} {B' : Fin 8 → Type w}
    (f : ∀ k, B k ≃ B' k) (jV jA : Fin 8) [AddCommGroup (B jV)] [AddTorsor (B jV) (B jA)]
    {σT : (gravTorsorScheme jV jA).eval ohmAux B}
    (hT : gravTorsorSet σT = {p | p.1 +ᵥ p.2.1 = p.2.2}) :
    let _ := transferAddCommGroup (f jV); let _ := transferAddTorsor (f jV) (f jA)
    gravTorsorSet ((gravTorsorScheme jV jA).map f σT) = {p | p.1 +ᵥ p.2.1 = p.2.2} := by
  refine Set.ext fun ⟨v', a', b'⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_
  change ((f jV).symm v', (f jA).symm a', (f jA).symm b') ∈ gravTorsorSet σT ↔ _; rw [hT]
  change (f jV).symm v' +ᵥ (f jA).symm a' = (f jA).symm b' ↔
    f jA ((f jV).symm v' +ᵥ (f jA).symm a') = b'; exact (f jA).eq_symm_apply

section TransferEuclidean
variable {d : ℕ} {𝒱 V 𝒱' V' : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup 𝒱'] [Module ℝ 𝒱'] [AddCommGroup V'] [Module ℝ V'] {P𝒱 : Set 𝒱}
  (E : DimEuclideanSpace d P𝒱 V) (eS : 𝒱 ≃ₗ[ℝ] 𝒱') (eV : V ≃ₗ[ℝ] V')
private noncomputable def transferDimEuclidean : DimEuclideanSpace d (eS '' P𝒱) V' where
  posRay_𝒱 := isOneDimPosRay_image_linearEquiv' eS E.posRay_𝒱
  finrank_V := by rw [← LinearEquiv.finrank_eq eV, E.finrank_V]
  inner :=
    { toFun := fun v₁ ↦
        { toFun := fun v₂ ↦ (TensorProduct.congr eS eS) (E.inner (eV.symm v₁) (eV.symm v₂))
          map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  inner_symm v₁ v₂ := by simp [E.inner_symm]
  inner_self_mem v hv := by
    have hv0 : eV.symm v ≠ 0 := fun h ↦ hv (eV.symm.injective (by simpa using h))
    obtain ⟨q₁, hq₁, q₂, hq₂, hvv⟩ := mem_tensorPos_iff.mp (E.inner_self_mem _ hv0)
    change (TensorProduct.congr eS eS) (E.inner (eV.symm v) (eV.symm v)) ∈ _
    rw [hvv, TensorProduct.congr_tmul]; exact tmul_mem_tensorPos ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
private theorem transport_inner_eval (v₁ v₂ : V') (s₁ s₂ : 𝒱') :
    (transferDimEuclidean E eS eV).inner v₁ v₂ = s₁ ⊗ₜ[ℝ] s₂ ↔
      E.inner (eV.symm v₁) (eV.symm v₂) = eS.symm s₁ ⊗ₜ[ℝ] eS.symm s₂ := by
  change (TensorProduct.congr eS eS) (E.inner (eV.symm v₁) (eV.symm v₂)) = s₁ ⊗ₜ[ℝ] s₂ ↔ _
  rw [← (TensorProduct.congr eS eS).symm.injective.eq_iff, LinearEquiv.symm_apply_apply]; simp
private lemma dimNorm_transferDimEuclidean (v : V) :
    (transferDimEuclidean E eS eV).dimNorm (eV v) = eS (E.dimNorm v) := by
  by_cases hv : v = 0; · subst hv; simp
  have hev : eV v ≠ 0 := fun h ↦ hv (eV.injective (by simpa using h))
  rw [(transferDimEuclidean E eS eV).dimNorm_of_ne_zero hev]
  refine sqrtQuantity_eq_of_tmul_self _ ((transferDimEuclidean E eS eV).inner_self_mem _ hev)
    (Set.mem_image_of_mem eS (E.dimNorm_mem_pos hv)) ?_
  change _ = (TensorProduct.congr eS eS) (E.inner (eV.symm (eV v)) (eV.symm (eV v)))
  rw [eV.symm_apply_apply, ← E.dimNorm_tmul_self v, TensorProduct.congr_tmul]
end TransferEuclidean

section TransportModel
private lemma rayRatio_map_linearEquiv {W W' : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W'] [Module ℝ W'] {P : Set W} (hP : IsOneDimPosRay P) (e : W ≃ₗ[ℝ] W')
    {u : W} (hu : u ∈ P) (w : W) :
    rayRatio (isOneDimPosRay_image_linearEquiv' e hP) ⟨u, hu, rfl⟩ (e w) = rayRatio hP hu w := by
  change rayRatio _ (Set.mem_image_of_mem e hu) (e w) = _
  rw [rayRatio_eq_iff, ← map_smul, rayRatio_smul_right]
private lemma dualInv_map_linearEquiv {W W' : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W'] [Module ℝ W'] (hdim : Module.finrank ℝ W = 1)
    (hdim' : Module.finrank ℝ W' = 1) (e : W ≃ₗ[ℝ] W') {w : W} (hw : w ≠ 0) :
    e.dualMap.symm (dualInv hdim w hw) =
      dualInv hdim' (e w) (fun h ↦ hw (e.injective (by simpa using h))) := by
  apply dualInv_unique hdim'
  change (dualInv hdim w hw) (e.symm (e w)) = 1; rw [e.symm_apply_apply, dualInv_apply_self]
private lemma unitTimeVec_transferDimEuclidean {𝒯 T 𝒯' T' : Type*}
    [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup T] [Module ℝ T] [AddCommGroup 𝒯'] [Module ℝ 𝒯']
    [AddCommGroup T'] [Module ℝ T'] {P𝒯 : Set 𝒯} (ET : OneDimEuclideanSpace P𝒯 T)
    (eT : 𝒯 ≃ₗ[ℝ] 𝒯') (eTv : T ≃ₗ[ℝ] T') {PT : Set T} (hPT : IsOneDimPosRay PT) {u𝒯 : 𝒯}
    (hu𝒯 : u𝒯 ∈ P𝒯) : unitTimeVec (transferDimEuclidean ET eT eTv)
      (isOneDimPosRay_image_linearEquiv' eTv hPT) ⟨u𝒯, hu𝒯, rfl⟩ = eTv (unitTimeVec ET hPT hu𝒯) :=
  (unitTimeVec_eq_of_mem_of_dimNorm (transferDimEuclidean ET eT eTv)
    (isOneDimPosRay_image_linearEquiv' eTv hPT) (Set.mem_image_of_mem eT hu𝒯)
    (Set.mem_image_of_mem eTv (unitTimeVec_mem ET hPT hu𝒯))
    (by rw [dimNorm_transferDimEuclidean, dimNorm_unitTimeVec])).symm
private lemma velUnitEquiv_symm_congr {W W' 𝒯 𝒯' : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W'] [Module ℝ W'] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup 𝒯'] [Module ℝ 𝒯']
    {P𝒯 : Set 𝒯} (hP𝒯 : IsOneDimPosRay P𝒯) (eW : W ≃ₗ[ℝ] W') (eT : 𝒯 ≃ₗ[ℝ] 𝒯') {u𝒯 : 𝒯}
    (hu𝒯 : u𝒯 ∈ P𝒯) (v : W ⊗[ℝ] Module.Dual ℝ 𝒯) :
    (velUnitEquiv W' (isOneDimPosRay_image_linearEquiv' eT hP𝒯) ⟨u𝒯, hu𝒯, rfl⟩).symm
        (TensorProduct.congr eW eT.dualMap.symm v) = eW ((velUnitEquiv W hP𝒯 hu𝒯).symm v) := by
  conv_lhs => rw [← (velUnitEquiv W hP𝒯 hu𝒯).apply_symm_apply v]
  rw [velUnitEquiv_apply W hP𝒯 hu𝒯, TensorProduct.congr_tmul, dualInv_map_linearEquiv
    hP𝒯.finrank_eq_one (isOneDimPosRay_image_linearEquiv' eT hP𝒯).finrank_eq_one eT
    (hP𝒯.ne_zero_of_mem hu𝒯), ← velUnitEquiv_apply W' (isOneDimPosRay_image_linearEquiv' eT hP𝒯)
    (Set.mem_image_of_mem eT hu𝒯), LinearEquiv.symm_apply_apply]

section VelAcc
variable {𝒯 T mathsfT W P_sp : Type v} {𝒯' T' mathsfT' W' P_sp' : Type w}
  [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
  [AddCommGroup W] [Module ℝ W] [AddTorsor W P_sp] [AddCommGroup 𝒯'] [Module ℝ 𝒯']
  [AddCommGroup T'] [Module ℝ T'] [AddTorsor T' mathsfT'] [AddCommGroup W'] [Module ℝ W']
  [AddTorsor W' P_sp'] {P𝒯 : Set 𝒯} (ET : OneDimEuclideanSpace P𝒯 T) (eT : 𝒯 ≃ₗ[ℝ] 𝒯')
  {PT : Set T} (hPT : IsOneDimPosRay PT) (Φ : P_sp ≃ᵃ[ℝ] P_sp') (ψ : mathsfT ≃ᵃ[ℝ] mathsfT')
  (x : mathsfT → P_sp) (t : mathsfT)
private lemma hasVelocityAt_map_general (v : W ⊗[ℝ] Module.Dual ℝ 𝒯) :
    HasVelocityAt (transferDimEuclidean ET eT ψ.linear)
        (isOneDimPosRay_image_linearEquiv' ψ.linear hPT) (fun s ↦ Φ (x (ψ.symm s))) (ψ t)
        (TensorProduct.congr Φ.linear eT.dualMap.symm v) ↔ HasVelocityAt ET hPT x t v := by
  simp only [hasVelocityAt_def]
  have harg (u𝒯 : 𝒯) (hu𝒯 : u𝒯 ∈ P𝒯) (s : ℝ) :
      ψ.symm (s • unitTimeVec (transferDimEuclidean ET eT ψ.linear)
        (isOneDimPosRay_image_linearEquiv' ψ.linear hPT) ⟨u𝒯, hu𝒯, rfl⟩ +ᵥ ψ t) =
      s • unitTimeVec ET hPT hu𝒯 +ᵥ t := by
    rw [unitTimeVec_transferDimEuclidean, ← map_smul, ← AffineEquiv.map_vadd, ψ.symm_apply_apply]
  refine ⟨fun h u𝒯 hu𝒯 χ ↦ ?_, ?_⟩
  · have h' := h (Set.mem_image_of_mem eT hu𝒯) (χ.comp Φ.linear.symm.toLinearMap)
    rw [velUnitEquiv_symm_congr ET.posRay_𝒱 Φ.linear eT hu𝒯 v] at h'
    convert h' using 1 <;> [ext s; skip] <;> simp [harg u𝒯 hu𝒯, affineEquiv_vsub]
  · rintro h _ ⟨u𝒯, hu𝒯, rfl⟩ χ'
    have h' := h hu𝒯 (χ'.comp Φ.linear.toLinearMap)
    rw [velUnitEquiv_symm_congr ET.posRay_𝒱 Φ.linear eT hu𝒯 v]
    convert h' using 1; ext s; simp [harg u𝒯 hu𝒯, affineEquiv_vsub]
private lemma velocity_map_general :
    velocity (transferDimEuclidean ET eT ψ.linear)
        (isOneDimPosRay_image_linearEquiv' ψ.linear hPT) (fun s ↦ Φ (x (ψ.symm s))) (ψ t) =
      TensorProduct.congr Φ.linear eT.dualMap.symm (velocity ET hPT x t) := by
  classical
  let eqv := TensorProduct.congr Φ.linear eT.dualMap.symm
  by_cases hex : ∃ v, HasVelocityAt ET hPT x t v
  · obtain ⟨v, hv⟩ := hex; rw [hv.velocity_eq]
    exact ((hasVelocityAt_map_general ET eT hPT Φ ψ x t v).mpr hv).velocity_eq
  · rw [velocity_eq_zero_of_not_exists hex, map_zero, velocity_eq_zero_of_not_exists]
    rintro ⟨v', hv'⟩; exact hex ⟨eqv.symm v', (hasVelocityAt_map_general ET eT hPT Φ ψ x t
      (eqv.symm v')).mp ((eqv.apply_symm_apply v').symm ▸ hv')⟩
end VelAcc

private noncomputable def intPowNegTwoEquiv {𝒯 𝒯' : Type*} [AddCommGroup 𝒯] [Module ℝ 𝒯]
    [AddCommGroup 𝒯'] [Module ℝ 𝒯'] (hdim : Module.finrank ℝ 𝒯 = 1)
    (hdim' : Module.finrank ℝ 𝒯' = 1) (eT : 𝒯 ≃ₗ[ℝ] 𝒯') :
    intTensorPow 𝒯 (-2) ≃ₗ[ℝ] intTensorPow 𝒯' (-2) :=
  let e1 := (intPowNegOneEquiv 𝒯) ≪≫ₗ eT.dualMap.symm ≪≫ₗ (intPowNegOneEquiv 𝒯').symm
  have hcast : (-1 : ℤ) + (-1 : ℤ) = -2 := by decide
  (intPowCast 𝒯 hcast).symm ≪≫ₗ (cancelPow hdim (-1) (-1)).symm ≪≫ₗ
    TensorProduct.congr e1 e1 ≪≫ₗ cancelPow hdim' (-1) (-1) ≪≫ₗ intPowCast 𝒯' hcast
private lemma intPowNegTwoEquiv_zpowQuantity {𝒯 𝒯' : Type*} [AddCommGroup 𝒯] [Module ℝ 𝒯]
    [AddCommGroup 𝒯'] [Module ℝ 𝒯'] (hdim : Module.finrank ℝ 𝒯 = 1)
    (hdim' : Module.finrank ℝ 𝒯' = 1) (eT : 𝒯 ≃ₗ[ℝ] 𝒯') {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ≠ 0) :
    intPowNegTwoEquiv hdim hdim' eT (zpowQuantity hdim u𝒯 hu𝒯 (-2)) =
      zpowQuantity hdim' (eT u𝒯) (fun h ↦ hu𝒯 (eT.injective (by simpa using h))) (-2) := by
  have hu𝒯' : eT u𝒯 ≠ 0 := fun h ↦ hu𝒯 (eT.injective (by simpa using h))
  have hcast : (-1 : ℤ) + (-1 : ℤ) = -2 := by decide
  dsimp only [intPowNegTwoEquiv, LinearEquiv.trans_apply]
  rw [← intPowCast_zpowQuantity hdim hu𝒯 hcast, LinearEquiv.symm_apply_apply,
    ← cancelPow_zpowQuantity hdim hu𝒯 (-1) (-1), LinearEquiv.symm_apply_apply,
    TensorProduct.congr_tmul]
  simp only [LinearEquiv.trans_apply, intPowNegOneEquiv_zpowQuantity,
    dualInv_map_linearEquiv hdim hdim' eT hu𝒯]
  rw [show (intPowNegOneEquiv 𝒯').symm (dualInv hdim' (eT u𝒯) hu𝒯') =
      zpowQuantity hdim' (eT u𝒯) hu𝒯' (-1) from (intPowNegOneEquiv 𝒯').injective (by simp),
    cancelPow_zpowQuantity hdim' hu𝒯' (-1) (-1), intPowCast_zpowQuantity]
private lemma dualSquareToIntPowNegTwo_congr {V V' 𝒯 𝒯' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup 𝒯'] [Module ℝ 𝒯']
    (eV : V ≃ₗ[ℝ] V') (eT : 𝒯 ≃ₗ[ℝ] 𝒯') (hdim : Module.finrank ℝ 𝒯 = 1)
    (hdim' : Module.finrank ℝ 𝒯' = 1) (z : (V ⊗[ℝ] Module.Dual ℝ 𝒯) ⊗[ℝ] Module.Dual ℝ 𝒯) :
    dualSquareToIntPowNegTwo V' hdim'
        ((TensorProduct.congr (TensorProduct.congr eV eT.dualMap.symm) eT.dualMap.symm) z) =
      (TensorProduct.congr eV (intPowNegTwoEquiv hdim hdim' eT))
        (dualSquareToIntPowNegTwo V hdim z) := by
  have : Nontrivial 𝒯 := Module.nontrivial_of_finrank_eq_succ hdim
  have : FiniteDimensional ℝ 𝒯 := FiniteDimensional.of_finrank_eq_succ hdim
  obtain ⟨u𝒯, hu𝒯⟩ := exists_ne (0 : 𝒯)
  have hu𝒯' : eT u𝒯 ≠ 0 := fun h ↦ hu𝒯 (eT.injective (by simpa using h))
  have hdimDual : Module.finrank ℝ (Module.Dual ℝ 𝒯) = 1 := by rw [Subspace.dual_finrank_eq, hdim]
  refine TensorProduct.inductionOn z (fun w f ↦ ?_)
    (fun _ _ hz₁ hz₂ ↦ by simp only [map_add]; rw [hz₁, hz₂])
  refine TensorProduct.inductionOn w (fun v g ↦ ?_)
    (fun _ _ hx₁ hx₂ ↦ by simp only [add_tmul, map_add]; rw [hx₁, hx₂])
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdimDual (dualInv_ne_zero hdim u𝒯 hu𝒯) g
  obtain ⟨b, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdimDual (dualInv_ne_zero hdim u𝒯 hu𝒯) f
  simp only [tmul_smul, smul_tmul, map_smul]; congr 3
  rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, dualInv_map_linearEquiv hdim hdim' eT hu𝒯,
    dualSquareToIntPowNegTwo_tmul_dualInv V' hdim' (eV v) hu𝒯',
    dualSquareToIntPowNegTwo_tmul_dualInv V hdim v hu𝒯, TensorProduct.congr_tmul,
    intPowNegTwoEquiv_zpowQuantity]
private lemma accelerationOf_map_general {𝒯 T mathsfT V A : Type v} {𝒯' T' mathsfT' V' A' : Type w}
    [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A] [AddCommGroup 𝒯'] [Module ℝ 𝒯']
    [AddCommGroup T'] [Module ℝ T'] [AddTorsor T' mathsfT'] [AddCommGroup V'] [Module ℝ V']
    [AddTorsor V' A'] {P𝒯 : Set 𝒯} (ET : OneDimEuclideanSpace P𝒯 T) (eT : 𝒯 ≃ₗ[ℝ] 𝒯')
    (φ : A ≃ᵃ[ℝ] A') (ψ : mathsfT ≃ᵃ[ℝ] mathsfT') (x : mathsfT → A) (t : mathsfT) :
    accelerationOf (transferDimEuclidean ET eT ψ.linear) (fun s ↦ φ (x (ψ.symm s))) (ψ t) =
      (TensorProduct.congr φ.linear (intPowNegTwoEquiv ET.posRay_𝒱.finrank_eq_one
        (transferDimEuclidean ET eT ψ.linear).posRay_𝒱.finrank_eq_one eT))
        (accelerationOf ET x t) := by
  let ET' := transferDimEuclidean ET eT ψ.linear; obtain ⟨PT, hPT⟩ := exists_timeOrientation ET
  rw [← acceleration_eq_accelerationOf ET' (isOneDimPosRay_image_linearEquiv' ψ.linear hPT),
    ← acceleration_eq_accelerationOf ET hPT, acceleration_def, acceleration_def]
  let e := TensorProduct.congr φ.linear eT.dualMap.symm
  have hvel : velocity ET' (isOneDimPosRay_image_linearEquiv' ψ.linear hPT)
      (fun s ↦ φ (x (ψ.symm s))) = fun s ↦ e.toAffineEquiv (velocity ET hPT x (ψ.symm s)) := by
    ext s; conv_lhs => rw [← ψ.apply_symm_apply s]
    exact (velocity_map_general ET eT hPT φ ψ x _).trans rfl
  rw [hvel, velocity_map_general ET eT hPT e.toAffineEquiv ψ (velocity ET hPT x) t]
  exact dualSquareToIntPowNegTwo_congr φ.linear eT ET.posRay_𝒱.finrank_eq_one
    ET'.posRay_𝒱.finrank_eq_one _

section GravModelMap
variable {ℒ 𝒯 ℳ V A T mathsfT Particles : Type v} {ℒ' 𝒯' ℳ' V' A' T' mathsfT' Particles' : Type w}
  [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ]
  [AddCommGroup V] [Module ℝ V] [AddTorsor V A] [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]
  [AddCommGroup ℒ'] [Module ℝ ℒ'] [AddCommGroup 𝒯'] [Module ℝ 𝒯'] [AddCommGroup ℳ'] [Module ℝ ℳ']
  [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' A'] [AddCommGroup T'] [Module ℝ T']
  [AddTorsor T' mathsfT'] {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  (EV : ThreeDimEuclideanSpace Pℒ V) (ET : OneDimEuclideanSpace P𝒯 T) (hPℳ : IsOneDimPosRay Pℳ)
  (eL : ℒ ≃ₗ[ℝ] ℒ') (eT : 𝒯 ≃ₗ[ℝ] 𝒯') (eM : ℳ ≃ₗ[ℝ] ℳ') (φ : A ≃ᵃ[ℝ] A')
  (ψ : mathsfT ≃ᵃ[ℝ] mathsfT') (eP : Particles ≃ Particles')
  (mass : Particles → {m : ℳ // m ∈ Pℳ}) (mass' : Particles' → {m' : ℳ' // m' ∈ eM '' Pℳ})
  (hmass : ∀ p', (mass' p').1 = eM (mass (eP.symm p')).1) {uℒ : ℒ} (huℒ : uℒ ∈ Pℒ)
  {u𝒯 : 𝒯} (hu𝒯 : u𝒯 ∈ P𝒯) {uℳ : ℳ} (huℳ : uℳ ∈ Pℳ)
  (Γ : derivedRange (mechRanges ℒ 𝒯 ℳ) gammaDim)

include hmass in
private lemma gravAcc_map_general {N : ℕ} (P : Fin N → Particles) (x : Fin N → mathsfT → A)
    (t : mathsfT) (i : Fin N) (hcoll : ∀ j, j ≠ i → x j t ≠ x i t) :
    let EV' := transferDimEuclidean EV eL φ.linear; let ET' := transferDimEuclidean ET eT ψ.linear
    let hPℳ' := isOneDimPosRay_image_linearEquiv' eM hPℳ
    let Γ' := mechRayRatio EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ Γ •
      mechUnitMonomial EV'.posRay_𝒱 ET'.posRay_𝒱 hPℳ' (Set.mem_image_of_mem eL huℒ)
        (Set.mem_image_of_mem eT hu𝒯) (Set.mem_image_of_mem eM huℳ) gammaDim
    gravAcc EV' ET'.posRay_𝒱 hPℳ' mass' Γ' (fun j ↦ eP (P j))
        (fun j s ↦ φ (x j (ψ.symm s))) (ψ t) i =
      (TensorProduct.congr φ.linear
        (intPowNegTwoEquiv ET.posRay_𝒱.finrank_eq_one ET'.posRay_𝒱.finrank_eq_one eT))
        (gravAcc EV ET.posRay_𝒱 hPℳ mass Γ P x t i) := by
  classical
  intro EV' ET' hPℳ' Γ'
  have hcoll' : ∀ j, j ≠ i → φ (x j (ψ.symm (ψ t))) ≠ φ (x i (ψ.symm (ψ t))) := fun j hj ↦ by
    rw [ψ.symm_apply_apply]; exact φ.injective.ne (hcoll j hj)
  have hΓ_eq : Γ = mechRayRatio EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ Γ •
      mechUnitMonomial EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ gammaDim :=
    (rayRatio_smul_right (isOneDimPosRay_derivedPos
      (isOneDimPosRay_mechPos EV.posRay_𝒱 ET.posRay_𝒱 hPℳ) gammaDim)
      (mechUnitMonomial_mem EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ gammaDim) Γ).symm
  rw [gravAcc_eq_with_units EV' ET'.posRay_𝒱 hPℳ' mass' (Set.mem_image_of_mem eL huℒ)
    (Set.mem_image_of_mem eT hu𝒯) (Set.mem_image_of_mem eM huℳ) _ (fun j ↦ eP (P j))
    (fun j s ↦ φ (x j (ψ.symm s))) (ψ t) i hcoll']
  conv_rhs => rw [hΓ_eq, gravAcc_eq_with_units EV ET.posRay_𝒱 hPℳ mass huℒ hu𝒯 huℳ _ P x t i
    hcoll, TensorProduct.congr_tmul]
  congr 1
  · rw [map_smul, map_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ψ.symm_apply_apply, hmass (eP (P j)), eP.symm_apply_apply,
      rayRatio_map_linearEquiv hPℳ eM huℳ (mass (P j)).1, affineEquiv_vsub,
      dimNorm_transferDimEuclidean,
      rayRatio_map_linearEquiv EV.posRay_𝒱 eL huℒ (EV.dimNorm (x j t -ᵥ x i t)), map_smul]
  · exact (intPowNegTwoEquiv_zpowQuantity ET.posRay_𝒱.finrank_eq_one ET'.posRay_𝒱.finrank_eq_one
      eT (ET.posRay_𝒱.ne_zero_of_mem hu𝒯)).symm

include hmass in
private theorem satisfiesGravAxiom_map_general (exp : GravitationalExperiment Particles mathsfT A) :
    let EV' := transferDimEuclidean EV eL φ.linear; let ET' := transferDimEuclidean ET eT ψ.linear
    let hPℳ' := isOneDimPosRay_image_linearEquiv' eM hPℳ
    let Γ' := mechRayRatio EV.posRay_𝒱 ET.posRay_𝒱 hPℳ huℒ hu𝒯 huℳ Γ •
      mechUnitMonomial EV'.posRay_𝒱 ET'.posRay_𝒱 hPℳ' (Set.mem_image_of_mem eL huℒ)
        (Set.mem_image_of_mem eT hu𝒯) (Set.mem_image_of_mem eM huℳ) gammaDim
    SatisfiesGravAxiom EV' ET' hPℳ' mass' Γ' (transportGravExp eP ψ.toEquiv φ.toEquiv exp) ↔
      SatisfiesGravAxiom EV ET hPℳ mass Γ exp := by
  intro EV' ET' hPℳ' Γ'; rcases exp with ⟨N, P, I, x⟩
  rw [satisfiesGravAxiom_def, satisfiesGravAxiom_def, transportGravExp_def]
  simp only [AffineEquiv.coe_toEquiv, AffineEquiv.coe_symm_toEquiv]
  have hop := isOpenTimeInterval_map_affineEquiv ψ I
  have hreg : (∀ i, IsContDiffTrajectoryOn T' V' (2 : WithTop ℕ∞) (ψ '' I)
        (fun s ↦ φ (x i (ψ.symm s)))) ↔
      (∀ i, IsContDiffTrajectoryOn T V (2 : WithTop ℕ∞) I (x i)) :=
    forall_congr' fun i ↦ isContDiffTrajectoryOn_map_affineEquivs EV ET EV' ET' φ ψ 2 I (x i)
  have hcoll : (∀ s ∈ ψ '' I, ∀ i j, i ≠ j → φ (x i (ψ.symm s)) ≠ φ (x j (ψ.symm s))) ↔
      (∀ t ∈ I, ∀ i j, i ≠ j → x i t ≠ x j t) := by
    simp only [Set.forall_mem_image, ψ.symm_apply_apply, φ.injective.ne_iff]
  refine and_congr_right fun _ ↦ and_congr hop (and_congr hreg ?_); constructor
  · rintro ⟨hc', heom', hm'⟩; have hc := hcoll.mp hc'
    refine ⟨hc, fun t ht i ↦ ?_, (isMaximalCollisionFree_map_affineEquivs φ ψ I x).mp hm'⟩
    have he := heom' (ψ t) ⟨t, ht, rfl⟩ i
    rw [accelerationOf_map_general ET eT φ ψ (x i) t, gravAcc_map_general EV ET hPℳ eL eT eM φ ψ
      eP mass mass' hmass huℒ hu𝒯 huℳ Γ P x t i (fun j hj ↦ hc t ht j i hj)] at he
    exact (TensorProduct.congr φ.linear (intPowNegTwoEquiv ET.posRay_𝒱.finrank_eq_one
      ET'.posRay_𝒱.finrank_eq_one eT)).injective he
  · rintro ⟨hc, heom, hm⟩
    refine ⟨hcoll.mpr hc, fun s hs i ↦ ?_,
      (isMaximalCollisionFree_map_affineEquivs φ ψ I x).mpr hm⟩
    obtain ⟨t, ht, rfl⟩ := hs
    rw [accelerationOf_map_general ET eT φ ψ (x i) t, gravAcc_map_general EV ET hPℳ eL eT eM φ ψ
      eP mass mass' hmass huℒ hu𝒯 huℳ Γ P x t i (fun j hj ↦ hc t ht j i hj), heom t ht i]
end GravModelMap

private noncomputable def transportNewtonianGravityModelRaw {ℒ 𝒯 ℳ V A T mathsfT Particles : Type v}
    {ℒ' 𝒯' ℳ' V' A' T' mathsfT' Particles' : Type w} [AddCommGroup ℒ] [Module ℝ ℒ]
    [AddCommGroup 𝒯] [Module ℝ 𝒯] [AddCommGroup ℳ] [Module ℝ ℳ] [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT] [AddCommGroup ℒ']
    [Module ℝ ℒ'] [AddCommGroup 𝒯'] [Module ℝ 𝒯'] [AddCommGroup ℳ'] [Module ℝ ℳ']
    [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' A'] [AddCommGroup T'] [Module ℝ T']
    [AddTorsor T' mathsfT'] {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
    (eL : ℒ ≃ₗ[ℝ] ℒ') (eT : 𝒯 ≃ₗ[ℝ] 𝒯') (eM : ℳ ≃ₗ[ℝ] ℳ') (φ : A ≃ᵃ[ℝ] A')
    (ψ : mathsfT ≃ᵃ[ℝ] mathsfT') (eP : Particles ≃ Particles')
    (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) :
    NewtonianGravityModel (eL '' Pℒ) (eT '' P𝒯) (eM '' Pℳ) V' A' T' mathsfT' Particles' where
  posRay_ℳ := isOneDimPosRay_image_linearEquiv' eM M.posRay_ℳ
  spaceMetric := transferDimEuclidean M.spaceMetric eL φ.linear
  timeMetric := transferDimEuclidean M.timeMetric eT ψ.linear
  mass p' := ⟨eM (M.mass (eP.symm p')).1, ⟨_, (M.mass (eP.symm p')).2, rfl⟩⟩
  mass_bijective := ⟨fun _ _ h ↦ eP.symm.injective (M.mass_bijective.1 (Subtype.ext
    (eM.injective (congrArg Subtype.val h)))), fun ⟨_, m, hm, rfl⟩ ↦
    let ⟨p, hp⟩ := M.mass_bijective.2 ⟨m, hm⟩; ⟨eP p, Subtype.ext (by simp [hp])⟩⟩
  experiments := transportGravExp eP ψ.toEquiv φ.toEquiv '' M.experiments
  axTN := by
    obtain ⟨Γ, hΓ, hax⟩ := M.axTN; have huℒ := M.spaceMetric.posRay_𝒱.nonempty.some_mem
    have hu𝒯 := M.timeMetric.posRay_𝒱.nonempty.some_mem; have huℳ := M.posRay_ℳ.nonempty.some_mem
    let EV' := transferDimEuclidean M.spaceMetric eL φ.linear
    let ET' := transferDimEuclidean M.timeMetric eT ψ.linear
    let hPℳ' := isOneDimPosRay_image_linearEquiv' eM M.posRay_ℳ
    let γ := mechRayRatio M.spaceMetric.posRay_𝒱 M.timeMetric.posRay_𝒱 M.posRay_ℳ huℒ hu𝒯 huℳ Γ
    have hγ : 0 < γ := rayRatio_pos (isOneDimPosRay_derivedPos
      (isOneDimPosRay_mechPos M.spaceMetric.posRay_𝒱 M.timeMetric.posRay_𝒱 M.posRay_ℳ)
      gammaDim) hΓ _
    refine ⟨γ • mechUnitMonomial EV'.posRay_𝒱 ET'.posRay_𝒱 hPℳ' ⟨_, huℒ, rfl⟩ ⟨_, hu𝒯, rfl⟩
      ⟨_, huℳ, rfl⟩ gammaDim, (isOneDimPosRay_derivedPos (isOneDimPosRay_mechPos EV'.posRay_𝒱
      ET'.posRay_𝒱 hPℳ') gammaDim).smul_mem hγ (mechUnitMonomial_mem _ _ _ _ _ _ _),
      fun exp' ↦ ?_⟩
    have hexp' : transportGravExp eP ψ.toEquiv φ.toEquiv
        (transportGravExp eP.symm ψ.symm.toEquiv φ.symm.toEquiv exp') = exp' := by
      rcases exp' with ⟨N', P', I', x'⟩
      rw [transportGravExp_def, transportGravExp_def]; simp only [AffineEquiv.coe_toEquiv,
        Equiv.apply_symm_apply]; congr 1
      · change ψ '' (ψ.symm '' I') = I'; ext t
        exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ by simpa [← h] using hu,
          fun ht ↦ ⟨ψ.symm t, ⟨t, ht, rfl⟩, ψ.apply_symm_apply t⟩⟩
      · change (fun i t' ↦ φ (φ.symm (x' i (ψ (ψ.symm t'))))) = x'; ext i t'; simp
    have hiff := satisfiesGravAxiom_map_general M.spaceMetric M.timeMetric M.posRay_ℳ
      eL eT eM φ ψ eP M.mass (fun p' ↦ ⟨eM (M.mass (eP.symm p')).1,
        ⟨_, (M.mass (eP.symm p')).2, rfl⟩⟩) (fun _ ↦ rfl) huℒ hu𝒯 huℳ Γ
    exact ⟨fun ⟨exp, hexp, h⟩ ↦ h ▸ (hiff exp).mpr ((hax exp).mp hexp),
      fun hsat' ↦ ⟨_, (hax _).mpr ((hiff _).mp (hexp'.symm ▸ hsat')), hexp'⟩⟩
end TransportModel

private theorem isGravityStructure_transport_fwd {B B' : Fin 8 → Type v} (f : ∀ j, B j ≃ B' j)
    {σ : gravityScheme.eval ohmAux B} (h : IsGravityStructure B σ) :
    IsGravityStructure B' (gravityScheme.map f σ) := by
  rw [isGravityStructure_def] at h ⊢
  simp only [matchesGravVecPos_def, matchesGravVecOps_def, matchesGravInner_def] at h ⊢
  rcases h with ⟨hReal, hAL, hML, hAT, hMT, hAM, hMM, hAV, hMV, hAA, hATv, hMTv, hATs,
    hL, hT, hM, hV, hTv, hATor, hTTor, M, hVIn, hTIn, hMass, hExp⟩
  let _ := hAL; let _ := hML; let _ := hAT; let _ := hMT; let _ := hAM; let _ := hMM
  let _ := hAV; let _ := hMV; let _ := hAA; let _ := hATv; let _ := hMTv; let _ := hATs
  let iAL' := transferAddCommGroup (f 0); let iML' := transferModule (f 0)
  let eL := transferLinearEquiv (f 0); let iAT' := transferAddCommGroup (f 1)
  let iMT' := transferModule (f 1); let eT := transferLinearEquiv (f 1)
  let iAM' := transferAddCommGroup (f 2); let iMM' := transferModule (f 2)
  let eM := transferLinearEquiv (f 2); let iAV' := transferAddCommGroup (f 5)
  let iMV' := transferModule (f 5); let iAA' := transferAddTorsor (f 5) (f 4)
  let φ := transferAffineEquiv (f 5) (f 4); let iATv' := transferAddCommGroup (f 7)
  let iMTv' := transferModule (f 7); let iATs' := transferAddTorsor (f 7) (f 6)
  let ψ := transferAffineEquiv (f 7) (f 6)
  let _ := iAL'; let _ := iML'; let _ := iAT'; let _ := iMT'; let _ := iAM'; let _ := iMM'
  let _ := iAV'; let _ := iMV'; let _ := iAA'; let _ := iATv'; let _ := iMTv'; let _ := iATs'
  refine ⟨by change gravRealRelScheme.map f (gravRealPart σ) = _; rw [hReal, gravRealScheme_map],
    iAL', iML', iAT', iMT', iAM', iMM', iAV', iMV', iAA', iATv', iMTv', iATs',
    gravVecPos_ops_map f 0 eL (fun _ ↦ rfl) hL.1 hL.2.1 hL.2.2,
    gravVecPos_ops_map f 1 eT (fun _ ↦ rfl) hT.1 hT.2.1 hT.2.2,
    gravVecPos_ops_map f 2 eM (fun _ ↦ rfl) hM.1 hM.2.1 hM.2.2,
    gravVecOps_map f 5 φ.linear (fun _ ↦ rfl) hV.1 hV.2,
    gravVecOps_map f 7 ψ.linear (fun _ ↦ rfl) hTv.1 hTv.2,
    gravTorsorSet_map f 5 4 hATor, gravTorsorSet_map f 7 6 hTTor, ?_⟩
  rw [show gravVecPosSet (gravLPart (gravityScheme.map f σ)) = f 0 '' gravVecPosSet (gravLPart σ)
      from gravVecPosSet_map f 0 (gravLPart σ),
    show gravVecPosSet (gravTPart (gravityScheme.map f σ)) = f 1 '' gravVecPosSet (gravTPart σ)
      from gravVecPosSet_map f 1 (gravTPart σ),
    show gravVecPosSet (gravMPart (gravityScheme.map f σ)) = f 2 '' gravVecPosSet (gravMPart σ)
      from gravVecPosSet_map f 2 (gravMPart σ)]
  refine ⟨transportNewtonianGravityModelRaw eL eT eM φ ψ (f 3) M, ?_, ?_, ?_, ?_⟩
  · refine Set.ext fun ⟨⟨v₁', v₂'⟩, ⟨s₁', s₂'⟩⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_
    change (((f 5).symm v₁', (f 5).symm v₂'), ((f 0).symm s₁', (f 0).symm s₂')) ∈
      gravInnerSet (gravVInnerPart σ) ↔ _
    rw [hVIn]; exact (transport_inner_eval M.spaceMetric eL φ.linear v₁' v₂' s₁' s₂').symm
  · refine Set.ext fun ⟨⟨t₁', t₂'⟩, ⟨s₁', s₂'⟩⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_
    change (((f 7).symm t₁', (f 7).symm t₂'), ((f 1).symm s₁', (f 1).symm s₂')) ∈
      gravInnerSet (gravTInnerPart σ) ↔ _
    rw [hTIn]; exact (transport_inner_eval M.timeMetric eT ψ.linear t₁' t₂' s₁' s₂').symm
  · refine Set.ext fun ⟨p', m'⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_
    change ((f 3).symm p', (f 2).symm m') ∈ gravMassSet (gravMassPart σ) ↔ _; rw [hMass]
    change (M.mass ((f 3).symm p')).1 = (f 2).symm m' ↔ f 2 (M.mass ((f 3).symm p')).1 = m'
    exact (f 2).eq_symm_apply
  · change gravExpItemScheme.map f '' toSet (gravExpPart σ) =
      encodeGravExp '' (transportGravExp (f 3) ψ.toEquiv φ.toEquiv '' M.experiments)
    rw [hExp, ← Set.image_comp, ← Set.image_comp]
    exact congrArg (· '' M.experiments) (funext (encodeGravExp_map f))

/-- Transportability of `IsGravityStructure` under arbitrary 8-tuples of equivalences. -/
theorem isGravityStructure_transportable {B B' : Fin 8 → Type v} (f : ∀ j, B j ≃ B' j)
    (σ : gravityScheme.eval ohmAux B) :
    IsGravityStructure B σ ↔ IsGravityStructure B' (gravityScheme.map f σ) :=
  transport_iff_of_fwd gravityScheme IsGravityStructure isGravityStructure_transport_fwd f σ

/-- Bourbaki species of structure `ΣN = ⟨ℝ, ⟨ℒ, 𝒯, ℳ, 𝖯, 𝖠, V, 𝖳, T⟩, τ_N, σ, α_N⟩`
for Newtonian gravitation (`SSPDRevision.tex`, Sections 5.1–5.3). -/
@[expose, reducible] def gravitySpecies : SpeciesOfStructure.{0, v} 1 8 where
  A := ohmAux; scheme := gravityScheme
  axiomSet := fun B ↦ {σ | IsGravityStructure B σ}; transportable :=
    isGravityStructure_transportable

/-! ### Canonical structural encoding `gravStructure` and principal-base equivalences -/

/-- Principal-base bijection tuple induced by a spatial affine equivalence `φ : A ≃ᵃ[ℝ] A`. -/
@[expose] def spaceIsometryEquiv (ℒ 𝒯 ℳ Particles : Type v) {V A : Type v} (mathsfT T : Type v)
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A] (φ : A ≃ᵃ[ℝ] A) :
    ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j
  | 0 => Equiv.refl ℒ | 1 => Equiv.refl 𝒯 | 2 => Equiv.refl ℳ | 3 => Equiv.refl Particles
  | 4 => φ.toEquiv | 5 => φ.linear.toEquiv | 6 => Equiv.refl mathsfT | 7 => Equiv.refl T

/-- Definitional unfolding of `spaceIsometryEquiv`. -/
theorem spaceIsometryEquiv_def (ℒ 𝒯 ℳ Particles : Type v) {V A : Type v} (mathsfT T : Type v)
    [AddCommGroup V] [Module ℝ V] [AddTorsor V A] (φ : A ≃ᵃ[ℝ] A) :
    spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ = fun
      | 0 => Equiv.refl ℒ | 1 => Equiv.refl 𝒯 | 2 => Equiv.refl ℳ | 3 => Equiv.refl Particles
      | 4 => φ.toEquiv | 5 => φ.linear.toEquiv | 6 => Equiv.refl mathsfT | 7 => Equiv.refl T := rfl

section SpaceIsometryEquivSimp
variable {ℒ 𝒯 ℳ Particles V A mathsfT T : Type v} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  (φ : A ≃ᵃ[ℝ] A)
@[simp] theorem spaceIsometryEquiv_apply_zero :
    spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ 0 = Equiv.refl ℒ := rfl
@[simp] theorem spaceIsometryEquiv_apply_one :
    spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ 1 = Equiv.refl 𝒯 := rfl
@[simp] theorem spaceIsometryEquiv_apply_two :
    spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ 2 = Equiv.refl ℳ := rfl
@[simp] theorem spaceIsometryEquiv_apply_three :
    spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ 3 = Equiv.refl Particles := rfl
@[simp] theorem spaceIsometryEquiv_apply_four :
    spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ 4 = φ.toEquiv := rfl
@[simp] theorem spaceIsometryEquiv_apply_five :
    spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ 5 = φ.linear.toEquiv := rfl
@[simp] theorem spaceIsometryEquiv_apply_six :
    spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ 6 = Equiv.refl mathsfT := rfl
@[simp] theorem spaceIsometryEquiv_apply_seven :
    spaceIsometryEquiv ℒ 𝒯 ℳ Particles mathsfT T φ 7 = Equiv.refl T := rfl
end SpaceIsometryEquivSimp

/-- Principal-base bijection tuple induced by a temporal affine equivalence
`ψ : mathsfT ≃ᵃ[ℝ] mathsfT`. -/
@[expose] def timeIsometryEquiv (ℒ 𝒯 ℳ Particles A V : Type v) {T mathsfT : Type v}
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT] (ψ : mathsfT ≃ᵃ[ℝ] mathsfT) :
    ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j
  | 0 => Equiv.refl ℒ | 1 => Equiv.refl 𝒯 | 2 => Equiv.refl ℳ | 3 => Equiv.refl Particles
  | 4 => Equiv.refl A | 5 => Equiv.refl V | 6 => ψ.toEquiv | 7 => ψ.linear.toEquiv

/-- Definitional unfolding of `timeIsometryEquiv`. -/
theorem timeIsometryEquiv_def (ℒ 𝒯 ℳ Particles A V : Type v) {T mathsfT : Type v}
    [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT] (ψ : mathsfT ≃ᵃ[ℝ] mathsfT) :
    timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ = fun
      | 0 => Equiv.refl ℒ | 1 => Equiv.refl 𝒯 | 2 => Equiv.refl ℳ | 3 => Equiv.refl Particles
      | 4 => Equiv.refl A | 5 => Equiv.refl V | 6 => ψ.toEquiv | 7 => ψ.linear.toEquiv := rfl

section TimeIsometryEquivSimp
variable {ℒ 𝒯 ℳ Particles A V T mathsfT : Type v} [AddCommGroup T] [Module ℝ T]
  [AddTorsor T mathsfT] (ψ : mathsfT ≃ᵃ[ℝ] mathsfT)
@[simp] theorem timeIsometryEquiv_apply_zero :
    timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ 0 = Equiv.refl ℒ := rfl
@[simp] theorem timeIsometryEquiv_apply_one :
    timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ 1 = Equiv.refl 𝒯 := rfl
@[simp] theorem timeIsometryEquiv_apply_two :
    timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ 2 = Equiv.refl ℳ := rfl
@[simp] theorem timeIsometryEquiv_apply_three :
    timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ 3 = Equiv.refl Particles := rfl
@[simp] theorem timeIsometryEquiv_apply_four :
    timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ 4 = Equiv.refl A := rfl
@[simp] theorem timeIsometryEquiv_apply_five :
    timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ 5 = Equiv.refl V := rfl
@[simp] theorem timeIsometryEquiv_apply_six :
    timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ 6 = ψ.toEquiv := rfl
@[simp] theorem timeIsometryEquiv_apply_seven :
    timeIsometryEquiv ℒ 𝒯 ℳ Particles A V ψ 7 = ψ.linear.toEquiv := rfl
end TimeIsometryEquivSimp

section GravityModelSpecies
variable {ℒ 𝒯 ℳ : Type v} [AddCommGroup ℒ] [Module ℝ ℒ] [AddCommGroup 𝒯] [Module ℝ 𝒯]
  [AddCommGroup ℳ] [Module ℝ ℳ] {Pℒ : Set ℒ} {P𝒯 : Set 𝒯} {Pℳ : Set ℳ}
  {V A T mathsfT Particles : Type v} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  [AddCommGroup T] [Module ℝ T] [AddTorsor T mathsfT]

/-- Encode a vector space with positive ray `(W_{>0}, +, ·)` into `gravVecPosScheme j`. -/
@[expose] def mkGravVecPos {B : Fin 8 → Type v} (j : Fin 8) [AddCommGroup (B j)]
    [Module ℝ (B j)] (P : Set (B j)) : (gravVecPosScheme j).eval ohmAux B :=
  ofProd (ofSet {w | w.down ∈ P}, ofProd (ofSet {p | p.2.2.down = p.1.down + p.2.1.down},
    ofSet {p | p.2.2.down = p.1.down • p.2.1.down}))
/-- Definitional unfolding of `mkGravVecPos`. -/
theorem mkGravVecPos_def {B : Fin 8 → Type v} (j : Fin 8) [AddCommGroup (B j)]
    [Module ℝ (B j)] (P : Set (B j)) : mkGravVecPos j P = (ofProd (ofSet {w | w.down ∈ P},
      ofProd (ofSet {p | p.2.2.down = p.1.down + p.2.1.down},
        ofSet {p | p.2.2.down = p.1.down • p.2.1.down})) : (gravVecPosScheme j).eval ohmAux B) :=
  rfl
/-- Encode vector space operations `(+, ·)` into `gravVecOpsScheme j`. -/
@[expose] def mkGravVecOps {B : Fin 8 → Type v} (j : Fin 8) [AddCommGroup (B j)]
    [Module ℝ (B j)] : (gravVecOpsScheme j).eval ohmAux B :=
  ofProd (ofSet {p | p.2.2.down = p.1.down + p.2.1.down},
    ofSet {p | p.2.2.down = p.1.down • p.2.1.down})
/-- Definitional unfolding of `mkGravVecOps`. -/
theorem mkGravVecOps_def {B : Fin 8 → Type v} (j : Fin 8) [AddCommGroup (B j)] [Module ℝ (B j)] :
    mkGravVecOps j = (ofProd (ofSet {p | p.2.2.down = p.1.down + p.2.1.down},
      ofSet {p | p.2.2.down = p.1.down • p.2.1.down}) : (gravVecOpsScheme j).eval ohmAux B) := rfl
/-- Encode an affine torsor operation `+ᵥ` into `gravTorsorScheme jV jA`. -/
@[expose] def mkGravTorsor {B : Fin 8 → Type v} (jV jA : Fin 8) [AddCommGroup (B jV)]
    [AddTorsor (B jV) (B jA)] : (gravTorsorScheme jV jA).eval ohmAux B :=
  ofSet {p | p.1.down +ᵥ p.2.1.down = p.2.2.down}
/-- Definitional unfolding of `mkGravTorsor`. -/
theorem mkGravTorsor_def {B : Fin 8 → Type v} (jV jA : Fin 8) [AddCommGroup (B jV)]
    [AddTorsor (B jV) (B jA)] : mkGravTorsor (B := B) jV jA =
      (ofSet {p | p.1.down +ᵥ p.2.1.down = p.2.2.down} : (gravTorsorScheme jV jA).eval ohmAux B) :=
  rfl
/-- Encode a `DimEuclideanSpace` inner product into `gravInnerScheme jV jS`. -/
@[expose] def mkGravInner {d : ℕ} {B : Fin 8 → Type v} (jV jS : Fin 8) [AddCommGroup (B jS)]
    [Module ℝ (B jS)] [AddCommGroup (B jV)] [Module ℝ (B jV)] {P𝒱 : Set (B jS)}
    (E : DimEuclideanSpace d P𝒱 (B jV)) : (gravInnerScheme jV jS).eval ohmAux B :=
  ofSet {p | E.inner p.1.1.down p.1.2.down = p.2.1.down ⊗ₜ[ℝ] p.2.2.down}
/-- Definitional unfolding of `mkGravInner`. -/
theorem mkGravInner_def {d : ℕ} {B : Fin 8 → Type v} (jV jS : Fin 8) [AddCommGroup (B jS)]
    [Module ℝ (B jS)] [AddCommGroup (B jV)] [Module ℝ (B jV)] {P𝒱 : Set (B jS)}
    (E : DimEuclideanSpace d P𝒱 (B jV)) : mkGravInner (B := B) jV jS E =
      (ofSet {p | E.inner p.1.1.down p.1.2.down = p.2.1.down ⊗ₜ[ℝ] p.2.2.down} :
        (gravInnerScheme jV jS).eval ohmAux B) := rfl
/-- Canonical structural element `σ_N ∈ τ_N(ℝ, B)` induced by a `NewtonianGravityModel`. -/
@[expose] def gravStructure (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) :
    gravityScheme.eval ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T) :=
  ofProd (gravCanonReal, ofProd (mkGravVecPos 0 Pℒ, ofProd (mkGravVecPos 1 P𝒯,
    ofProd (mkGravVecPos 2 Pℳ, ofProd (mkGravVecOps 5, ofProd (mkGravTorsor 5 4,
      ofProd (mkGravInner 5 0 M.spaceMetric, ofProd (mkGravVecOps 7,
        ofProd (mkGravTorsor 7 6, ofProd (mkGravInner 7 1 M.timeMetric,
          ofProd (ofSet {p | (M.mass p.1.down).1 = p.2.down},
            ofSet (encodeGravExp '' M.experiments))))))))))))
/-- Definitional unfolding of `gravStructure`. -/
theorem gravStructure_def (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) :
    gravStructure M = (ofProd (gravCanonReal, ofProd (mkGravVecPos 0 Pℒ, ofProd (mkGravVecPos 1 P𝒯,
      ofProd (mkGravVecPos 2 Pℳ, ofProd (mkGravVecOps 5, ofProd (mkGravTorsor 5 4,
        ofProd (mkGravInner 5 0 M.spaceMetric, ofProd (mkGravVecOps 7,
          ofProd (mkGravTorsor 7 6, ofProd (mkGravInner 7 1 M.timeMetric,
            ofProd (ofSet {p | (M.mass p.1.down).1 = p.2.down},
              ofSet (encodeGravExp '' M.experiments)))))))))))) :
      gravityScheme.eval ohmAux (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)) := rfl

/-- Every `NewtonianGravityModel` induces a structure satisfying `gravitySpecies.axiomPred`. -/
theorem gravStructure_mem_axiomPred (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles) :
    gravitySpecies.axiomPred (gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T)
      (gravStructure M) := by
  rw [SpeciesOfStructure.axiomPred_def]; change IsGravityStructure _ _
  rw [isGravityStructure_def]
  simp only [matchesGravVecPos_def, matchesGravVecOps_def, matchesGravInner_def]
  exact ⟨rfl, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨rfl, rfl, M.spaceMetric.posRay_𝒱⟩, ⟨rfl, rfl, M.timeMetric.posRay_𝒱⟩,
    ⟨rfl, rfl, M.posRay_ℳ⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, M, rfl, rfl, rfl, rfl⟩

/-- Scaling a `gravVecPosScheme j` coordinate by `c : PosReal` preserves `mkGravVecPos j P`. -/
theorem mkGravVecPos_map_smul {B : Fin 8 → Type v} (f : ∀ j, B j ≃ B j) (j : Fin 8)
    [AddCommGroup (B j)] [Module ℝ (B j)] {P : Set (B j)} (hP : IsOneDimPosRay P)
    (c : PosReal) (hf : ∀ x, f j x = c.1 • x) :
    (gravVecPosScheme j).map f (mkGravVecPos j P) = mkGravVecPos j P := by
  have h := gravVecPos_ops_map f j (smulLinearEquiv c.2.ne') (fun x ↦ (hf x).symm)
    (σj := mkGravVecPos j P) rfl rfl hP
  refine Prod.ext (Set.ext fun ⟨w⟩ ↦ ?_)
    (Prod.ext (Set.ext fun ⟨⟨x⟩, ⟨y⟩, ⟨z⟩⟩ ↦ (congrArg ((x, y, z) ∈ ·) h.1).to_iff)
      (Set.ext fun ⟨⟨a⟩, ⟨x⟩, ⟨z⟩⟩ ↦ (congrArg ((a, x, z) ∈ ·) h.2.1).to_iff))
  have hp := Set.ext_iff.mp (gravVecPosSet_map f j (mkGravVecPos j P)) w
  change w ∈ gravVecPosSet ((gravVecPosScheme j).map f (mkGravVecPos j P)) ↔ w ∈ P
  rw [hp]; simp only [hf]; exact ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ hP.smul_mem c.2 hx,
    fun hw ↦ ⟨c.1⁻¹ • w, hP.smul_mem (inv_pos.mpr c.2) hw, smul_inv_smul₀ c.2.ne' w⟩⟩

/-- Linear maps on `B j` preserve `mkGravVecOps j`. -/
theorem mkGravVecOps_map_linear {B : Fin 8 → Type v} (f : ∀ j, B j ≃ B j) (j : Fin 8)
    [AddCommGroup (B j)] [Module ℝ (B j)] (e : B j ≃ₗ[ℝ] B j) (hf : ∀ x, f j x = e x) :
    (gravVecOpsScheme j).map f (mkGravVecOps j) = mkGravVecOps j :=
  have h := gravVecOps_map f j e (fun x ↦ (hf x).symm) (σj := mkGravVecOps j) rfl rfl
  Prod.ext (Set.ext fun ⟨⟨x⟩, ⟨y⟩, ⟨z⟩⟩ ↦ (congrArg ((x, y, z) ∈ ·) h.1).to_iff)
    (Set.ext fun ⟨⟨a⟩, ⟨x⟩, ⟨z⟩⟩ ↦ (congrArg ((a, x, z) ∈ ·) h.2).to_iff)

/-- Affine equivalences preserve `mkGravTorsor jV jA`. -/
theorem mkGravTorsor_map_affine {B : Fin 8 → Type v} (f : ∀ j, B j ≃ B j) (jV jA : Fin 8)
    [AddCommGroup (B jV)] [Module ℝ (B jV)] [AddTorsor (B jV) (B jA)]
    (Φ : B jA ≃ᵃ[ℝ] B jA) (hfA : ∀ x, f jA x = Φ x) (hfV : ∀ v, f jV v = Φ.linear v) :
    (gravTorsorScheme jV jA).map f (mkGravTorsor jV jA) = mkGravTorsor jV jA := by
  refine Set.ext fun ⟨⟨v⟩, ⟨a⟩, ⟨b⟩⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_
  change (f jV).symm v +ᵥ (f jA).symm a = (f jA).symm b ↔ v +ᵥ a = b
  rw [show (f jV).symm v = Φ.linear.symm v from (f jV).injective (by rw [(f jV).apply_symm_apply,
      hfV, Φ.linear.apply_symm_apply]), show (f jA).symm a = Φ.symm a from (f jA).injective
      (by rw [(f jA).apply_symm_apply, hfA, Φ.apply_symm_apply]), show (f jA).symm b = Φ.symm b from
      (f jA).injective (by rw [(f jA).apply_symm_apply, hfA, Φ.apply_symm_apply])]
  exact ⟨fun h ↦ by simpa [AffineEquiv.map_vadd] using congrArg Φ h,
    fun h ↦ by subst h; simp [AffineEquiv.map_vadd]⟩

/-- Conformal rescaling of vectors and scalars by `c ≠ 0` preserves `mkGravInner jV jS E`. -/
theorem mkGravInner_map_scale {d : ℕ} {B : Fin 8 → Type v} (f : ∀ j, B j ≃ B j)
    (jV jS : Fin 8) [AddCommGroup (B jS)] [Module ℝ (B jS)] [AddCommGroup (B jV)] [Module ℝ (B jV)]
    {P𝒱 : Set (B jS)} (E : DimEuclideanSpace d P𝒱 (B jV)) (c : ℝ) (hc : c ≠ 0)
    (eV : B jV ≃ₗ[ℝ] B jV) (hfV : ∀ v, f jV v = eV v) (hfS : ∀ s, f jS s = c • s)
    (hinner : ∀ v₁ v₂, E.inner (eV v₁) (eV v₂) = (c * c) • E.inner v₁ v₂) :
    (gravInnerScheme jV jS).map f (mkGravInner jV jS E) = mkGravInner jV jS E := by
  refine Set.ext fun ⟨⟨⟨v₁⟩, ⟨v₂⟩⟩, ⟨⟨s₁⟩, ⟨s₂⟩⟩⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_
  change E.inner ((f jV).symm v₁) ((f jV).symm v₂) = (f jS).symm s₁ ⊗ₜ[ℝ] (f jS).symm s₂ ↔
    E.inner v₁ v₂ = s₁ ⊗ₜ[ℝ] s₂
  rw [show (f jV).symm v₁ = eV.symm v₁ from (f jV).injective (by rw [(f jV).apply_symm_apply, hfV,
      eV.apply_symm_apply]), show (f jV).symm v₂ = eV.symm v₂ from (f jV).injective
      (by rw [(f jV).apply_symm_apply, hfV, eV.apply_symm_apply]),
    show (f jS).symm s₁ = c⁻¹ • s₁ from (f jS).injective (by rw [(f jS).apply_symm_apply, hfS,
      smul_smul, mul_inv_cancel₀ hc, one_smul]), show (f jS).symm s₂ = c⁻¹ • s₂ from
      (f jS).injective (by rw [(f jS).apply_symm_apply, hfS, smul_smul, mul_inv_cancel₀ hc,
        one_smul]), smul_tmul_smul]
  have h1 : E.inner v₁ v₂ = (c * c) • E.inner (eV.symm v₁) (eV.symm v₂) := by
    simpa using hinner (eV.symm v₁) (eV.symm v₂)
  rw [h1, ← (smul_right_injective (B jS ⊗[ℝ] B jS) (mul_ne_zero hc hc)).eq_iff,
    smul_smul, show (c * c) * (c⁻¹ * c⁻¹) = 1 by field_simp [hc], one_smul]

/-- Equivalence on `GravitationalExperiment` induced by particle, time, and space bijections. -/
@[expose] def transportGravExpEquiv {P T A : Type*} (eP : P ≃ P) (eT : T ≃ T) (eA : A ≃ A) :
    GravitationalExperiment P T A ≃ GravitationalExperiment P T A where
  toFun := transportGravExp eP eT eA
  invFun := transportGravExp eP.symm eT.symm eA.symm
  left_inv := fun ⟨_, _, _, _⟩ ↦ by rw [transportGravExp_def, transportGravExp_def]; simp
  right_inv := fun ⟨_, _, _, _⟩ ↦ by rw [transportGravExp_def, transportGravExp_def]; simp

/-- Invariance of an encoded experiment set under `gravExpSetScheme.map f`. -/
theorem gravExpSet_map_eq {B : Fin 8 → Type v} (f : ∀ j, B j ≃ B j)
    (S : Set (GravitationalExperiment (B 3) (B 6) (B 4)))
    (hS : ∀ exp, transportGravExp (f 3) (f 6) (f 4) exp ∈ S ↔ exp ∈ S) :
    gravExpSetScheme.map f (ofSet (encodeGravExp '' S)) = ofSet (encodeGravExp '' S) := by
  let T := transportGravExpEquiv (f 3) (f 6) (f 4)
  have hTS : T '' S = S := Set.ext fun exp ↦ ⟨fun ⟨e, he, heq⟩ ↦ heq ▸ (hS e).mpr he,
    fun he ↦ ⟨T.symm exp, (hS (T.symm exp)).mp (by
      have heq : transportGravExp (f 3) (f 6) (f 4) (T.symm exp) = exp := T.apply_symm_apply exp
      rwa [heq]), T.apply_symm_apply exp⟩⟩
  rw [EchelonScheme.map_ofSet, ← Set.image_comp,
    show gravExpItemScheme.map f ∘ encodeGravExp = encodeGravExp ∘ T from
      funext (encodeGravExp_map f), Set.image_comp, hTS]

/-- Injectivity of `encodeGravExp` when the target experiment has full time domain `Set.univ`. -/
theorem encodeGravExp_eq_of_timeDomain_univ {B : Fin 8 → Type v}
    {exp₁ exp₂ : GravitationalExperiment (B 3) (B 6) (B 4)}
    (huniv : exp₂.timeDomain = Set.univ) (h : encodeGravExp exp₁ = encodeGravExp exp₂) :
    exp₁ = exp₂ := by
  rcases exp₁ with ⟨N₁, P₁, I₁, x₁⟩; rcases exp₂ with ⟨N₂, P₂, I₂, x₂⟩
  dsimp only at huniv; subst huniv; rw [encodeGravExp_def, encodeGravExp_def] at h
  have h1 := Prod.mk.inj (congrArg toProd h); have h2 := Prod.mk.inj (congrArg toProd h1.2)
  have h3 := Prod.mk.inj (congrArg toProd h2.2)
  have hP_eq := congrArg toSet h2.1; have hI_eq := congrArg toSet h3.1
  have hx_eq := congrArg toSet h3.2
  simp only [EchelonScheme.toSet_ofSet] at hP_eq hI_eq hx_eq
  obtain rfl : N₁ = N₂ := Nat.cast_injective (congrArg ULift.down h1.1)
  obtain rfl : I₁ = Set.univ :=
    Set.ext fun t ↦ iff_of_eq (congrArg (ofPrin (a := 1) (A := ohmAux) (B := B) t ∈ ·) hI_eq)
  have hP : P₁ = P₂ := funext fun i ↦ by
    have hi : ofProd (ofAux (i : ℝ), ofPrin (P₁ i)) ∈ ({p | ∃ j : Fin N₁,
        p.1.down = (j : ℝ) ∧ p.2.down = P₁ j} :
          Set ((EchelonScheme.prod (.aux 0) (.prin 3)).eval ohmAux B)) := ⟨i, rfl, rfl⟩
    rw [hP_eq] at hi; obtain ⟨j, hj, hpj⟩ := hi
    change (i : ℝ) = (j : ℝ) at hj; change P₁ i = P₂ j at hpj
    obtain rfl : i = j := Fin.ext (Nat.cast_injective hj); exact hpj
  have hx : x₁ = x₂ := funext fun i ↦ funext fun t ↦ by
    have hi : ofProd (ofAux (i : ℝ), ofProd (ofPrin t, ofPrin (x₁ i t))) ∈ ({q | ∃ j : Fin N₁,
        q.1.down = (j : ℝ) ∧ q.2.1.down ∈ (Set.univ : Set (B 6)) ∧
          q.2.2.down = x₁ j q.2.1.down} :
          Set ((EchelonScheme.prod (.aux 0) (.prod (.prin 6) (.prin 4))).eval ohmAux B)) :=
      ⟨i, rfl, Set.mem_univ t, rfl⟩
    rw [hx_eq] at hi; obtain ⟨j, hj, _, hxj⟩ := hi
    change (i : ℝ) = (j : ℝ) at hj; change x₁ i t = x₂ j t at hxj
    obtain rfl : i = j := Fin.ext (Nat.cast_injective hj); exact hxj
  subst hP; subst hx; rfl

/-- Componentwise criterion for `f` to preserve `gravStructure M`. -/
theorem gravStructure_map_eq (M : NewtonianGravityModel Pℒ P𝒯 Pℳ V A T mathsfT Particles)
    (f : ∀ j : Fin 8, gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j ≃
      gravityPrincipal ℒ 𝒯 ℳ Particles A V mathsfT T j)
    (h0 : (gravVecPosScheme 0).map f (mkGravVecPos 0 Pℒ) = mkGravVecPos 0 Pℒ)
    (h1 : (gravVecPosScheme 1).map f (mkGravVecPos 1 P𝒯) = mkGravVecPos 1 P𝒯)
    (h2 : (gravVecPosScheme 2).map f (mkGravVecPos 2 Pℳ) = mkGravVecPos 2 Pℳ)
    (h5 : (gravVecOpsScheme 5).map f (mkGravVecOps 5) = mkGravVecOps 5)
    (h54 : (gravTorsorScheme 5 4).map f (mkGravTorsor 5 4) = mkGravTorsor 5 4)
    (h50 : (gravInnerScheme 5 0).map f (mkGravInner 5 0 M.spaceMetric) =
      mkGravInner 5 0 M.spaceMetric)
    (h7 : (gravVecOpsScheme 7).map f (mkGravVecOps 7) = mkGravVecOps 7)
    (h76 : (gravTorsorScheme 7 6).map f (mkGravTorsor 7 6) = mkGravTorsor 7 6)
    (h71 : (gravInnerScheme 7 1).map f (mkGravInner 7 1 M.timeMetric) =
      mkGravInner 7 1 M.timeMetric)
    (hm : gravMassScheme.map f (ofSet {p : (EchelonScheme.prod (.prin 3) (.prin 2)).eval ohmAux _ |
        (M.mass p.1.down).1 = p.2.down} : gravMassScheme.eval ohmAux _) =
      (ofSet {p : (EchelonScheme.prod (.prin 3) (.prin 2)).eval ohmAux _ |
        (M.mass p.1.down).1 = p.2.down} : gravMassScheme.eval ohmAux _))
    (hexp : gravExpSetScheme.map f (ofSet (encodeGravExp '' M.experiments)) =
      ofSet (encodeGravExp '' M.experiments)) :
    gravityScheme.map f (gravStructure M) = gravStructure M := by
  simp only [gravStructure, EchelonScheme.map_ofProd, gravRealScheme_map, h0, h1, h2, h5, h54,
    h50, h7, h76, h71, hm, hexp]
end GravityModelSpecies
end Papers.arxiv_2404_19305
