module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16379.GreenLiftingAux

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.RepresentationTheory.AsModule

/-!
# Green's Lifting Theorem and Projective Lifting

Formalization of `Theorem \label{Green}` and `Corollary \label{Projective}` from Section 2 of
Parker--van Beek (`LiftingRepresentations.tex`, lines 261--272).

## Main declarations

- `Papers.arxiv_2411_16379.liftsToPadic_of_liftsToPadicInt`,
  `Papers.arxiv_2411_16379.liftsToPadicInt_implies_liftsModPow`: general lifting implications
  from $\mathbb{Z}_p$ to $\mathbb{Q}_p$ and $\mathbb{Z}/p^s\mathbb{Z}$.
- `Papers.arxiv_2411_16379.green_lifting_theorem_of_h2`,
  `Papers.arxiv_2411_16379.green_lifting_theorem`: Green's lifting theorem.
- `Papers.arxiv_2411_16379.liftsToPadicInt_of_projective`,
  `Papers.arxiv_2411_16379.liftsToPadic_of_projective`,
  `Papers.arxiv_2411_16379.liftsModPow_of_projective`: lifting of finitely generated projective
  $\mathbb{F}_p G$-modules.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 2, lines 261--272.
-/

public section

namespace Papers.arxiv_2411_16379

open scoped MonoidAlgebra

section GeneralLifting

private noncomputable def repOfGL (R : Type*) [CommRing R] {G : Type*} [Group G] {d : ℕ}
    (θ : G →* Matrix.GeneralLinearGroup (Fin d) R) :
    Representation R G (Fin d → R) where
  toFun g := Matrix.toLin' (θ g : Matrix (Fin d) (Fin d) R)
  map_one' := by simp [Matrix.toLin'_one]; rfl
  map_mul' g h := by simp [Matrix.toLin'_mul]; rfl

private noncomputable def glOfRep {R : Type*} [CommRing R] {G : Type*} [Group G] {d : ℕ}
    (ρ : Representation R G (Fin d → R)) :
    G →* Matrix.GeneralLinearGroup (Fin d) R where
  toFun g :=
    { val := LinearMap.toMatrix' (ρ g)
      inv := LinearMap.toMatrix' (ρ g⁻¹)
      val_inv := by
        rw [← LinearMap.toMatrix'_mul, ← map_mul, mul_inv_cancel, map_one,
          LinearMap.toMatrix'_one]
      inv_val := by
        rw [← LinearMap.toMatrix'_mul, ← map_mul, inv_mul_cancel, map_one,
          LinearMap.toMatrix'_one] }
  map_one' := Units.ext (by
    change LinearMap.toMatrix' (ρ 1) = 1
    rw [map_one, LinearMap.toMatrix'_one])
  map_mul' g h := Units.ext (by
    change LinearMap.toMatrix' (ρ (g * h)) =
      LinearMap.toMatrix' (ρ g) * LinearMap.toMatrix' (ρ h)
    rw [map_mul, LinearMap.toMatrix'_mul])

private lemma repOfGL_glOfRep {R : Type*} [CommRing R] {G : Type*} [Group G] {d : ℕ}
    (ρ : Representation R G (Fin d → R)) : repOfGL R (glOfRep ρ) = ρ := by
  apply MonoidHom.ext; intro g; apply LinearMap.ext; intro v
  change Matrix.toLin' (LinearMap.toMatrix' (ρ g)) v = ρ g v
  rw [Matrix.toLin'_toMatrix']

private noncomputable def quotientPrimeRepEquivOfEquiv {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {G : Type*} [Group G] {W₁ W₂ : Type*} [AddCommGroup W₁] [Module R W₁]
    [AddCommGroup W₂] [Module R W₂] {ρ₁ : Representation R G W₁} {ρ₂ : Representation R G W₂}
    (e : ρ₁.Equiv ρ₂) : (quotientPrimeRep p ρ₁).Equiv (quotientPrimeRep p ρ₂) := by
  let fwd : QuotientModP p R W₁ →ₗ[ZMod p] QuotientModP p R W₂ :=
    QuotientModP.liftAddHom p
      { toFun := fun w₁ ↦ QuotientModP.mk p (e w₁)
        map_zero' := by simp
        map_add' := fun x y ↦ by simp }
  let bwd : QuotientModP p R W₂ →ₗ[ZMod p] QuotientModP p R W₁ :=
    QuotientModP.liftAddHom p
      { toFun := fun w₂ ↦ QuotientModP.mk p (e.symm w₂)
        map_zero' := by simp
        map_add' := fun x y ↦ by simp }
  have hlinv : ∀ x, bwd (fwd x) = x := by
    intro x
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    simp [fwd, bwd]
  have hrinv : ∀ y, fwd (bwd y) = y := by
    intro y
    rcases QuotientModP.mk_surjective p y with ⟨w, rfl⟩
    simp [fwd, bwd]
  refine Representation.Equiv.mk (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hrinv)
    (LinearMap.ext hlinv)) fun g ↦ ?_
  apply LinearMap.ext
  intro x
  rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
  simp only [LinearMap.comp_apply]
  change fwd (quotientPrimeRep p ρ₁ g (QuotientModP.mk p w)) =
    quotientPrimeRep p ρ₂ g (fwd (QuotientModP.mk p w))
  simp only [fwd, QuotientModP.liftAddHom_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    quotientPrimeRep_apply_mk]
  exact congrArg (QuotientModP.mk p) (LinearMap.congr_fun (e.isIntertwining' g) w)

private noncomputable def quotientModPRingHomEquiv {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (π : R →+* ZMod p) (_hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ r : R, π r = 0 ↔ ∃ x : R, (p : R) * x = r) {G : Type*} [Group G] {d : ℕ}
    (θ : G →* Matrix.GeneralLinearGroup (Fin d) R) :
    (quotientPrimeRep p (repOfGL R θ)).Equiv
      (repOfGL (ZMod p) ((Matrix.GeneralLinearGroup.map π).comp θ)) := by
  let fwd : QuotientModP p R (Fin d → R) →ₗ[ZMod p] (Fin d → ZMod p) :=
    QuotientModP.liftAddHom p
      { toFun := fun v i ↦ π (v i)
        map_zero' := by ext i; simp
        map_add' := fun u v ↦ by ext i; simp }
  let bwd : (Fin d → ZMod p) →ₗ[ZMod p] QuotientModP p R (Fin d → R) :=
    { toFun := fun w ↦ QuotientModP.mk p (fun i ↦ (w i).val)
      map_add' := fun u v ↦ by
        rw [← QuotientModP.mk_add, QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
        have hex : ∀ i, ∃ q : R, (p : R) * q =
            ((u i + v i).val : R) - (((u i).val : R) + ((v i).val : R)) := by
          intro i
          apply (hπ_ker _).mp
          simp [map_sub, map_add]
        choose q hq using hex
        refine ⟨q, funext fun i ↦ ?_⟩
        simpa [Pi.smul_apply, smul_eq_mul] using hq i
      map_smul' := fun a w ↦ by
        simp only [RingHom.id_apply, QuotientModP.mk_smul]
        rw [QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
        have hex : ∀ i, ∃ q : R, (p : R) * q =
            (((a * w i).val : R) - (a.val : R) * ((w i).val : R)) := by
          intro i
          apply (hπ_ker _).mp
          simp [map_sub, map_mul]
        choose q hq using hex
        refine ⟨q, funext fun i ↦ ?_⟩
        simpa [Pi.smul_apply, smul_eq_mul] using hq i }
  have hlinv : ∀ x, bwd (fwd x) = x := by
    intro x
    rcases QuotientModP.mk_surjective p x with ⟨v, rfl⟩
    simp only [fwd, bwd, QuotientModP.liftAddHom_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff (R := R) (W := Fin d → R)]
    have hex : ∀ i, ∃ q : R, (p : R) * q = ((π (v i)).val : R) - v i := fun i ↦
      (hπ_ker _).mp (by simp [map_sub])
    choose q hq using hex
    refine ⟨q, funext fun i ↦ ?_⟩
    simpa [Pi.smul_apply, smul_eq_mul] using hq i
  have hrinv : ∀ y, fwd (bwd y) = y := by
    intro y
    ext i
    simp [fwd, bwd]
  refine Representation.Equiv.mk (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hrinv)
    (LinearMap.ext hlinv)) fun g ↦ ?_
  ext x i
  rcases QuotientModP.mk_surjective p x with ⟨v, rfl⟩
  simp [fwd, repOfGL, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private lemma toZMod_eq_zero_iff_exists_mul {p : ℕ} [Fact p.Prime] (r : ℤ_[p]) :
    PadicInt.toZMod r = 0 ↔ ∃ x : ℤ_[p], (p : ℤ_[p]) * x = r := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  simp [dvd_def, eq_comm]

private lemma castHom_zmodPow_eq_zero_iff_exists_mul {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (r : ZMod (p ^ s)) :
    ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hs)) (ZMod p) r = 0 ↔
      ∃ x : ZMod (p ^ s), (p : ZMod (p ^ s)) * x = r := by
  constructor
  · intro hr
    have hval : ((r.val : ℕ) : ZMod p) = 0 := by simpa [ZMod.castHom_apply] using hr
    have hdvd : p ∣ r.val := (ZMod.natCast_eq_zero_iff r.val p).mp hval
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : ZMod (p ^ s)), ?_⟩
    rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  · rintro ⟨x, rfl⟩
    simp [map_mul, map_natCast]

private lemma toZMod_comp_eq_cast_toZModPow {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (x : ℤ_[p]) :
    PadicInt.toZMod x =
      ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hs)) (ZMod p) (PadicInt.toZModPow s x) := by
  have hker : x - (x.appr s : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    have happr := PadicInt.appr_spec s x
    have hdvd : Ideal.span {(p : ℤ_[p]) ^ s} ≤ Ideal.span {(p : ℤ_[p])} :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_span_singleton.mpr (dvd_pow_self (p : ℤ_[p]) (Nat.ne_zero_of_lt hs))))
    exact hdvd happr
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hker
  rw [hker, map_natCast]
  have happr_pow : PadicInt.toZModPow s x = (x.appr s : ZMod (p ^ s)) := rfl
  rw [happr_pow, map_natCast]

private lemma liftsToPadicInt_of_gl {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {d : ℕ}
    {ρ₀ : Representation (ZMod p) G (Fin d → ZMod p)}
    (θZ : G →* Matrix.GeneralLinearGroup (Fin d) ℤ_[p])
    (hθ : (Matrix.GeneralLinearGroup.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).comp θZ =
      glOfRep ρ₀) :
    LiftsToPadicInt p ρ₀ := by
  rw [liftsToPadicInt_def]
  refine ⟨Fin d → ℤ_[p], inferInstance, inferInstance, inferInstance, inferInstance,
    repOfGL ℤ_[p] θZ, ?_⟩
  rw [isoRep_def]
  refine ⟨(quotientModPRingHomEquiv PadicInt.toZMod (ZMod.ringHom_surjective _)
    toZMod_eq_zero_iff_exists_mul θZ).trans ?_⟩
  rw [hθ, repOfGL_glOfRep]
  exact Representation.Equiv.refl ρ₀

/-- Any $\mathbb{Z}_p G$-lift of an $\mathbb{F}_p G$-module induces a $\mathbb{Q}_p G$-lift. -/
theorem liftsToPadic_of_liftsToPadicInt {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    (h : LiftsToPadicInt p ρ) : LiftsToPadic p ρ := by
  rw [liftsToPadicInt_def] at h
  obtain ⟨W, _, _, _, _, ρW, hIsoW⟩ := h
  rw [isoRep_def] at hIsoW
  obtain ⟨e⟩ := hIsoW
  let d := Module.finrank ℤ_[p] W
  let b := Module.finBasis ℤ_[p] W
  let eW : W ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) := b.equivFun
  let ρW₀ : Representation ℤ_[p] G (Fin d → ℤ_[p]) :=
    { toFun := fun g ↦ eW.toLinearMap ∘ₗ ρW g ∘ₗ eW.symm.toLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ ↦ by ext v i; simp [map_mul] }
  let eRep : ρW.Equiv ρW₀ :=
    Representation.Equiv.mk eW fun g ↦ by ext w; simp [ρW₀]
  let θZ := glOfRep ρW₀
  let ρU : Representation ℚ_[p] G (Fin d → ℚ_[p]) :=
    repOfGL ℚ_[p] ((Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p])).comp θZ)
  let ι : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℚ_[p]) :=
    { toFun := fun v i ↦ (v i : ℚ_[p])
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun r v ↦ by ext i; simp [Algebra.smul_def] }
  have hι_inj : Function.Injective ι := by
    intro u v huv
    ext i
    exact congrFun huv i
  let W_sub : Submodule ℤ_[p] (Fin d → ℚ_[p]) := LinearMap.range ι
  have hι_eq : ∀ g v, ρU g (ι v) = ι (ρW₀ g v) := by
    intro g v
    ext i
    have hmat : ρW₀ g = Matrix.toLin' (θZ g : Matrix (Fin d) (Fin d) ℤ_[p]) := by
      have := congrArg (fun r ↦ r g) (repOfGL_glOfRep ρW₀)
      simpa [repOfGL, θZ] using this.symm
    simp only [ρU, repOfGL, MonoidHom.coe_comp, Function.comp_apply, ι]
    rw [hmat]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have le_comap : ∀ g, W_sub ≤ W_sub.comap (ρU.restrictScalars ℤ_[p] g) := by
    rintro g _ ⟨v, rfl⟩
    rw [Submodule.mem_comap, Representation.restrictScalars_apply]
    exact ⟨ρW₀ g v, (hι_eq g v).symm⟩
  let eSub : (Fin d → ℤ_[p]) ≃ₗ[ℤ_[p]] W_sub := LinearEquiv.ofInjective ι hι_inj
  have : Module.Free ℤ_[p] W_sub := Module.Free.of_equiv eSub
  have : Module.Finite ℤ_[p] W_sub := Module.Finite.equiv eSub
  let eSubRep : ρW₀.Equiv ((ρU.restrictScalars ℤ_[p]).subrepresentation W_sub le_comap) :=
    Representation.Equiv.mk eSub fun g ↦ LinearMap.ext fun v ↦ by
      apply Subtype.ext
      change (eSub (ρW₀ g v)).1 = (ρU.restrictScalars ℤ_[p] g) (eSub v).1
      rw [Representation.restrictScalars_apply]
      change ι (ρW₀ g v) = ρU g (ι v)
      exact (hι_eq g v).symm
  rw [liftsToPadic_def]
  refine ⟨Fin d → ℚ_[p], inferInstance, inferInstance, inferInstance, ρU, inferInstance,
    inferInstance, W_sub, le_comap, inferInstance, inferInstance, ?_, ?_⟩
  · rw [← eSub.finrank_eq, Module.finrank_fin_fun (R := ℤ_[p]),
      Module.finrank_fin_fun (R := ℚ_[p])]
  · rw [isoRep_def, quotientPrimeRepOfSubmodule_def]
    exact ⟨((quotientPrimeRepEquivOfEquiv eSubRep).symm).trans
      ((quotientPrimeRepEquivOfEquiv eRep).symm.trans e)⟩

/-- Any $\mathbb{Z}_p G$-lift of an $\mathbb{F}_p G$-module reduces to a lift modulo $p^s$ for
all $s \ge 1$. -/
theorem liftsToPadicInt_implies_liftsModPow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ρ : Representation (ZMod p) G V}
    (h : LiftsToPadicInt p ρ) : ∀ s ≥ 1, LiftsModPow p s ρ := by
  rw [liftsToPadicInt_def] at h
  obtain ⟨W, _, _, _, _, ρW, hIsoW⟩ := h
  rw [isoRep_def] at hIsoW
  obtain ⟨e⟩ := hIsoW
  let d := Module.finrank ℤ_[p] W
  let b := Module.finBasis ℤ_[p] W
  let eW : W ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) := b.equivFun
  let ρW₀ : Representation ℤ_[p] G (Fin d → ℤ_[p]) :=
    { toFun := fun g ↦ eW.toLinearMap ∘ₗ ρW g ∘ₗ eW.symm.toLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ ↦ by ext v i; simp [map_mul] }
  let eRep : ρW.Equiv ρW₀ :=
    Representation.Equiv.mk eW fun g ↦ by ext w; simp [ρW₀]
  let θZ := glOfRep ρW₀
  intro s hs
  let θs := (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow s)).comp θZ
  let ρWs : Representation (ZMod (p ^ s)) G (Fin d → ZMod (p ^ s)) := repOfGL (ZMod (p ^ s)) θs
  have : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  rw [liftsModPow_def]
  refine ⟨Fin d → ZMod (p ^ s), inferInstance, inferInstance, inferInstance, inferInstance,
    ρWs, ?_⟩
  let πs := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hs)) (ZMod p)
  have h1 : (quotientPrimeRep p ρWs).Equiv
      (repOfGL (ZMod p) ((Matrix.GeneralLinearGroup.map πs).comp θs)) :=
    quotientModPRingHomEquiv πs (ZMod.ringHom_surjective _)
      (castHom_zmodPow_eq_zero_iff_exists_mul hs) θs
  have h2 : (quotientPrimeRep p ρW₀).Equiv
      (repOfGL (ZMod p) ((Matrix.GeneralLinearGroup.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).comp
        θZ)) := by
    have h2' := quotientModPRingHomEquiv PadicInt.toZMod (ZMod.ringHom_surjective _)
      toZMod_eq_zero_iff_exists_mul θZ
    rwa [repOfGL_glOfRep] at h2'
  have hθeq : (Matrix.GeneralLinearGroup.map πs).comp θs =
      (Matrix.GeneralLinearGroup.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).comp θZ := by
    ext g i j
    simp [θs, πs, Matrix.GeneralLinearGroup.map_apply, (toZMod_comp_eq_cast_toZModPow hs _).symm]
  rw [hθeq] at h1
  rw [isoRep_def]
  exact ⟨(h1.trans h2.symm).trans ((quotientPrimeRepEquivOfEquiv eRep).symm.trans e)⟩

private lemma liftsModPow_comp_mulEquiv_iff {p s : ℕ} [Fact p.Prime] {G G₀ : Type*}
    [Group G] [Group G₀] (eG : G ≃* G₀) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ρ₀ : Representation (ZMod p) G₀ V) :
    LiftsModPow p s (ρ₀.comp eG.toMonoidHom) ↔ LiftsModPow p s ρ₀ := by
  simp only [liftsModPow_def, isoRep_def]
  constructor
  · rintro ⟨W, h1, h2, h3, h4, ρW, ⟨e⟩⟩
    refine ⟨W, h1, h2, h3, h4, ρW.comp eG.symm.toMonoidHom,
      ⟨Representation.Equiv.mk e.toLinearEquiv fun g₀ ↦ ?_⟩⟩
    ext x
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    change e (quotientPrimeRep p (ρW.comp eG.symm.toMonoidHom) g₀ (QuotientModP.mk p w)) =
      ρ₀ g₀ (e (QuotientModP.mk p w))
    rw [quotientPrimeRep_apply_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have h1 := LinearMap.congr_fun (e.isIntertwining' (eG.symm g₀)) (QuotientModP.mk p w)
    change e (quotientPrimeRep p ρW (eG.symm g₀) (QuotientModP.mk p w)) =
      (ρ₀.comp eG.toMonoidHom) (eG.symm g₀) (e (QuotientModP.mk p w)) at h1
    rw [quotientPrimeRep_apply_mk] at h1
    simpa using h1
  · rintro ⟨W, h1, h2, h3, h4, ρW, ⟨e⟩⟩
    refine ⟨W, h1, h2, h3, h4, ρW.comp eG.toMonoidHom,
      ⟨Representation.Equiv.mk e.toLinearEquiv fun g ↦ ?_⟩⟩
    ext x
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    change e (quotientPrimeRep p (ρW.comp eG.toMonoidHom) g (QuotientModP.mk p w)) =
      (ρ₀.comp eG.toMonoidHom) g (e (QuotientModP.mk p w))
    rw [quotientPrimeRep_apply_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have h1 := LinearMap.congr_fun (e.isIntertwining' (eG g)) (QuotientModP.mk p w)
    change e (quotientPrimeRep p ρW (eG g) (QuotientModP.mk p w)) =
      ρ₀ (eG g) (e (QuotientModP.mk p w)) at h1
    rw [quotientPrimeRep_apply_mk] at h1
    simpa using h1

private lemma liftsToPadicInt_comp_mulEquiv_iff {p : ℕ} [Fact p.Prime] {G G₀ : Type*}
    [Group G] [Group G₀] (eG : G ≃* G₀) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ρ₀ : Representation (ZMod p) G₀ V) :
    LiftsToPadicInt p (ρ₀.comp eG.toMonoidHom) ↔ LiftsToPadicInt p ρ₀ := by
  simp only [liftsToPadicInt_def, isoRep_def]
  constructor
  · rintro ⟨W, h1, h2, h3, h4, ρW, ⟨e⟩⟩
    refine ⟨W, h1, h2, h3, h4, ρW.comp eG.symm.toMonoidHom,
      ⟨Representation.Equiv.mk e.toLinearEquiv fun g₀ ↦ ?_⟩⟩
    ext x
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    change e (quotientPrimeRep p (ρW.comp eG.symm.toMonoidHom) g₀ (QuotientModP.mk p w)) =
      ρ₀ g₀ (e (QuotientModP.mk p w))
    rw [quotientPrimeRep_apply_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have h1 := LinearMap.congr_fun (e.isIntertwining' (eG.symm g₀)) (QuotientModP.mk p w)
    change e (quotientPrimeRep p ρW (eG.symm g₀) (QuotientModP.mk p w)) =
      (ρ₀.comp eG.toMonoidHom) (eG.symm g₀) (e (QuotientModP.mk p w)) at h1
    rw [quotientPrimeRep_apply_mk] at h1
    simpa using h1
  · rintro ⟨W, h1, h2, h3, h4, ρW, ⟨e⟩⟩
    refine ⟨W, h1, h2, h3, h4, ρW.comp eG.toMonoidHom,
      ⟨Representation.Equiv.mk e.toLinearEquiv fun g ↦ ?_⟩⟩
    ext x
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    change e (quotientPrimeRep p (ρW.comp eG.toMonoidHom) g (QuotientModP.mk p w)) =
      (ρ₀.comp eG.toMonoidHom) g (e (QuotientModP.mk p w))
    rw [quotientPrimeRep_apply_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have h1 := LinearMap.congr_fun (e.isIntertwining' (eG g)) (QuotientModP.mk p w)
    change e (quotientPrimeRep p ρW (eG g) (QuotientModP.mk p w)) =
      ρ₀ (eG g) (e (QuotientModP.mk p w)) at h1
    rw [quotientPrimeRep_apply_mk] at h1
    simpa using h1

private lemma liftsToPadic_comp_mulEquiv_iff {p : ℕ} [Fact p.Prime] {G G₀ : Type*}
    [Group G] [Group G₀] (eG : G ≃* G₀) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ρ₀ : Representation (ZMod p) G₀ V) :
    LiftsToPadic p (ρ₀.comp eG.toMonoidHom) ↔ LiftsToPadic p ρ₀ := by
  simp only [liftsToPadic_def, isoRep_def]
  constructor
  · rintro ⟨U, h1, h2, h3, ρU, h4, h5, W, lc, h6, h7, hfr, ⟨e⟩⟩
    refine ⟨U, h1, h2, h3, ρU.comp eG.symm.toMonoidHom, h4, h5, W, fun g₀ w hw ↦ ?_, h6, h7, hfr,
      ⟨Representation.Equiv.mk e.toLinearEquiv fun g₀ ↦ ?_⟩⟩
    · rw [Submodule.mem_comap, Representation.restrictScalars_apply, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom]
      simpa [Submodule.mem_comap, Representation.restrictScalars_apply] using lc (eG.symm g₀) hw
    · apply LinearMap.ext; intro x
      rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
      let fE : QuotientModP p ℤ_[p] W →ₗ[ZMod p] V := e.toLinearEquiv.toLinearMap
      have hLHS : quotientPrimeRepOfSubmodule p
          (Representation.restrictScalars ℤ_[p] (ρU.comp eG.symm.toMonoidHom)) W
          (fun g₀ w hw ↦ by
            rw [Submodule.mem_comap, Representation.restrictScalars_apply, MonoidHom.comp_apply,
              MulEquiv.coe_toMonoidHom]
            simpa [Submodule.mem_comap, Representation.restrictScalars_apply]
              using lc (eG.symm g₀) hw)
          g₀ (QuotientModP.mk p w) =
          QuotientModP.mk p (⟨ρU (eG.symm g₀) w.1, by
            simpa [Submodule.mem_comap, Representation.restrictScalars_apply]
              using lc (eG.symm g₀) w.2⟩ : W) := by
        rw [quotientPrimeRepOfSubmodule_def, quotientPrimeRep_apply_mk]
        congr 1; apply Subtype.ext
        simp [Representation.subrepresentation_apply, Representation.restrictScalars_apply]
      have h1 := LinearMap.congr_fun (e.isIntertwining' (eG.symm g₀)) (QuotientModP.mk p w)
      have hRHS : quotientPrimeRepOfSubmodule p (ρU.restrictScalars ℤ_[p]) W lc
          (eG.symm g₀) (QuotientModP.mk p w) =
          QuotientModP.mk p (⟨ρU (eG.symm g₀) w.1, by
            simpa [Submodule.mem_comap, Representation.restrictScalars_apply]
              using lc (eG.symm g₀) w.2⟩ : W) := by
        rw [quotientPrimeRepOfSubmodule_def, quotientPrimeRep_apply_mk]
        congr 1; apply Subtype.ext
        simp [Representation.subrepresentation_apply, Representation.restrictScalars_apply]
      change fE (quotientPrimeRepOfSubmodule p _ W _ g₀ (QuotientModP.mk p w)) =
        ρ₀ g₀ (fE (QuotientModP.mk p w))
      rw [hLHS, ← hRHS]
      simpa [fE] using h1
  · rintro ⟨U, h1, h2, h3, ρU, h4, h5, W, lc, h6, h7, hfr, ⟨e⟩⟩
    refine ⟨U, h1, h2, h3, ρU.comp eG.toMonoidHom, h4, h5, W, fun g w hw ↦ ?_, h6, h7, hfr,
      ⟨Representation.Equiv.mk e.toLinearEquiv fun g ↦ ?_⟩⟩
    · rw [Submodule.mem_comap, Representation.restrictScalars_apply, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom]
      simpa [Submodule.mem_comap, Representation.restrictScalars_apply] using lc (eG g) hw
    · apply LinearMap.ext; intro x
      rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
      let fE : QuotientModP p ℤ_[p] W →ₗ[ZMod p] V := e.toLinearEquiv.toLinearMap
      have hLHS : quotientPrimeRepOfSubmodule p
          (Representation.restrictScalars ℤ_[p] (ρU.comp eG.toMonoidHom)) W
          (fun g w hw ↦ by
            rw [Submodule.mem_comap, Representation.restrictScalars_apply, MonoidHom.comp_apply,
              MulEquiv.coe_toMonoidHom]
            simpa [Submodule.mem_comap, Representation.restrictScalars_apply] using lc (eG g) hw)
          g (QuotientModP.mk p w) =
          QuotientModP.mk p (⟨ρU (eG g) w.1, by
            simpa [Submodule.mem_comap, Representation.restrictScalars_apply]
              using lc (eG g) w.2⟩ : W) := by
        rw [quotientPrimeRepOfSubmodule_def, quotientPrimeRep_apply_mk]
        congr 1; apply Subtype.ext
        simp [Representation.subrepresentation_apply, Representation.restrictScalars_apply]
      have h1 := LinearMap.congr_fun (e.isIntertwining' (eG g)) (QuotientModP.mk p w)
      have hRHS : quotientPrimeRepOfSubmodule p (ρU.restrictScalars ℤ_[p]) W lc
          (eG g) (QuotientModP.mk p w) =
          QuotientModP.mk p (⟨ρU (eG g) w.1, by
            simpa [Submodule.mem_comap, Representation.restrictScalars_apply]
              using lc (eG g) w.2⟩ : W) := by
        rw [quotientPrimeRepOfSubmodule_def, quotientPrimeRep_apply_mk]
        congr 1; apply Subtype.ext
        simp [Representation.subrepresentation_apply, Representation.restrictScalars_apply]
      change fE (quotientPrimeRepOfSubmodule p _ W _ g (QuotientModP.mk p w)) =
        (ρ₀.comp eG.toMonoidHom) g (fE (QuotientModP.mk p w))
      rw [hLHS, ← hRHS]
      simpa [fE] using h1

end GeneralLifting

section GreenLiftingTheorem

/-- **Green's lifting theorem** (`\label{Green}`, $H^2$ form): if
$H^2(G, \mathrm{End}_{\mathbb{F}_p}(V)) = 0$, then $V$ lifts to $\mathbb{Z}_p G$,
$\mathbb{Q}_p G$, and $(\mathbb{Z}/p^s\mathbb{Z})G$ for all $s \ge 1$. -/
theorem green_lifting_theorem_of_h2 {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V)
    (hH2 : Subsingleton (groupCohomology (Rep.of (Representation.linHom ρ ρ)) 2)) :
    LiftsToPadicInt p ρ ∧ LiftsToPadic p ρ ∧ ∀ s ≥ 1, LiftsModPow p s ρ := by
  let d := Module.finrank (ZMod p) V
  let b := Module.finBasis (ZMod p) V
  let eV : V ≃ₗ[ZMod p] (Fin d → ZMod p) := b.equivFun
  let ρ₀ : Representation (ZMod p) G (Fin d → ZMod p) :=
    { toFun := fun g ↦ eV.toLinearMap ∘ₗ ρ g ∘ₗ eV.symm.toLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ ↦ by ext v i; simp [map_mul] }
  let eRep : ρ.Equiv ρ₀ :=
    Representation.Equiv.mk eV fun g ↦ by ext v; simp [ρ₀]
  have hIso : IsoRep ρ ρ₀ := (isoRep_def _ _).mpr ⟨eRep⟩
  let _ : CategoryTheory.HasExt.{0} (Rep.{0} (ZMod p) G) :=
    CategoryTheory.hasExt_of_enoughProjectives.{0} (Rep.{0} (ZMod p) G)
  have hH2₀ : Subsingleton (groupCohomology (Rep.of (Representation.linHom ρ₀ ρ₀)) 2) := by
    have hExt : Subsingleton (CategoryTheory.Abelian.Ext.{0} (Rep.of ρ) (Rep.of ρ) 2) :=
      (subsingleton_ext2_iff_h2_linHom ρ).mpr hH2
    exact subsingleton_h2_linHom_of_ext2_mulEquiv (MulEquiv.refl G) ρ ρ₀ eRep hExt
  let θ₁ := glOfRep ρ₀
  have hρ₀ : ρ₀ = repOfGL (ZMod p) θ₁ := (repOfGL_glOfRep ρ₀).symm
  have hρ₀_mv : ∀ g v, ρ₀ g v = Matrix.mulVec (θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)) v :=
    fun g v ↦ by rw [hρ₀]; rfl
  let eq1 : ZMod (p ^ (0 + 1)) ≃+* ZMod p := ZMod.ringEquivCongr (by simp)
  let θ_base : G →* Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (0 + 1))) :=
    (Matrix.GeneralLinearGroup.map eq1.symm.toRingHom).comp θ₁
  have hθ_base : (glReduceModPow p (0 + 1) d (by omega)).comp θ_base = θ₁ := by
    ext g i j
    rw [MonoidHom.coe_comp, MonoidHom.coe_comp, Function.comp_apply, Function.comp_apply,
      glReduceModPow_apply_entry, Matrix.GeneralLinearGroup.map_apply]
    change ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
        (eq1.symm ((θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)) i j)) =
      (θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)) i j
    conv_lhs =>
      rw [← ZMod.natCast_zmod_val ((θ₁ g : Matrix (Fin d) (Fin d) (ZMod p)) i j)]
    rw [map_natCast, map_natCast, ZMod.natCast_zmod_val]
  let liftRec : ∀ s : ℕ,
      { θ_s : G →* Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (s + 1))) //
        (glReduceModPow p (s + 1) d (by omega)).comp θ_s = θ₁ } :=
    Nat.rec ⟨θ_base, hθ_base⟩ fun s prev ↦
      let hstep := exists_next_gl_lift_of_h2 hρ₀_mv hH2₀ (s := s + 1) (by omega) prev.1 prev.2
      let θ_next := Classical.choose hstep
      let hcompat := Classical.choose_spec hstep
      have hred : (glReduceModPow p (s + 2) d (by omega)).comp θ_next = θ₁ := by
        ext g i j
        have hc := congrArg (fun M : Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (s + 1))) ↦
          (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1)))) i j) (DFunLike.congr_fun hcompat g)
        have hp := congrArg (fun M : Matrix.GeneralLinearGroup (Fin d) (ZMod p) ↦
          (M : Matrix (Fin d) (Fin d) (ZMod p)) i j) (DFunLike.congr_fun prev.2 g)
        rw [MonoidHom.coe_comp, Function.comp_apply, Matrix.GeneralLinearGroup.map_apply] at hc
        rw [MonoidHom.coe_comp, Function.comp_apply, glReduceModPow_apply_entry] at hp
        rw [MonoidHom.coe_comp, Function.comp_apply, glReduceModPow_apply_entry, ← hp, ← hc]
        have hv :
            (((θ_next g : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 2)))) i j).val :
              ZMod (p ^ (s + 2))) =
              (θ_next g : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 2)))) i j :=
          ZMod.natCast_zmod_val _
        conv_lhs => rw [← hv]
        conv_rhs => rw [← hv]
        rw [map_natCast, map_natCast, map_natCast]
      ⟨θ_next, hred⟩
  have hcompat_all : ∀ s : ℕ,
      (Matrix.GeneralLinearGroup.map
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (s + 1))) (ZMod (p ^ (s + 1))))).comp
        (liftRec (s + 1)).1 = (liftRec s).1 := fun s ↦
    Classical.choose_spec (exists_next_gl_lift_of_h2 hρ₀_mv hH2₀ (s := s + 1) (by omega)
      (liftRec s).1 (liftRec s).2)
  let seq (g : G) (i j : Fin d) : ℕ → ℤ
    | 0 => 0
    | s + 1 => (((liftRec s).1 g : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1)))) i j).val
  have hseq_dvd (g : G) (i j : Fin d) (k : ℕ) :
      (p : ℤ) ^ k ∣ seq g i j (k + 1) - seq g i j k := by
    rcases k with _ | s
    · simp
    · have hc := congrArg (fun M : Matrix.GeneralLinearGroup (Fin d) (ZMod (p ^ (s + 1))) ↦
        (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1)))) i j)
        (DFunLike.congr_fun (hcompat_all s) g)
      rw [MonoidHom.coe_comp, Function.comp_apply, Matrix.GeneralLinearGroup.map_apply] at hc
      rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      simp only [seq, Int.cast_natCast]
      have hcast : (((((liftRec (s + 1)).1 g : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 2))))
          i j).val : ℕ) : ZMod (p ^ (s + 1))) =
          ZMod.castHom (pow_dvd_pow p (Nat.le_succ (s + 1))) (ZMod (p ^ (s + 1)))
            (((liftRec (s + 1)).1 g : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 2)))) i j) := by
        have hv := (ZMod.natCast_zmod_val
          (((liftRec (s + 1)).1 g : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 2)))) i j)).symm
        conv_rhs => rw [hv]
        rw [map_natCast]
      rw [hcast, hc, ZMod.natCast_zmod_val, sub_self]
  let liftEntry (g : G) (i j : Fin d) : ℤ_[p] :=
    PadicInt.ofIntSeq (fun k ↦ seq g i j k) (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p
      (hseq_dvd g i j))
  let θ_matZ (g : G) : Matrix (Fin d) (Fin d) ℤ_[p] := Matrix.of fun i j ↦ liftEntry g i j
  have hθ_toZModPow : ∀ g s i j,
      PadicInt.toZModPow (s + 1) (θ_matZ g i j) =
        ((liftRec s).1 g : Matrix (Fin d) (Fin d) (ZMod (p ^ (s + 1)))) i j := by
    intro g s i j
    simp only [θ_matZ, Matrix.of_apply, liftEntry]
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ (hseq_dvd g i j)]
    simp [seq]
  have hθZ_one : θ_matZ 1 = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rcases n with _ | s
    · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    · rw [hθ_toZModPow 1 s i j, (liftRec s).1.map_one, Units.val_one, Matrix.one_apply,
        Matrix.one_apply]
      split_ifs <;> simp
  have hθZ_mul : ∀ g h, θ_matZ (g * h) = θ_matZ g * θ_matZ h := by
    intro g h
    refine Matrix.ext fun i j ↦ ?_
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rcases n with _ | s
    · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    · rw [Matrix.mul_apply, map_sum, hθ_toZModPow (g * h) s i j, (liftRec s).1.map_mul,
        Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, hθ_toZModPow g s i k, hθ_toZModPow h s k j]
  let θZ : G →* Matrix.GeneralLinearGroup (Fin d) ℤ_[p] :=
    { toFun := fun g ↦
        { val := θ_matZ g
          inv := θ_matZ g⁻¹
          val_inv := by rw [← hθZ_mul, mul_inv_cancel, hθZ_one]
          inv_val := by rw [← hθZ_mul, inv_mul_cancel, hθZ_one] }
      map_one' := Units.ext hθZ_one
      map_mul' := fun g h ↦ Units.ext (hθZ_mul g h) }
  have hθZ_red : (Matrix.GeneralLinearGroup.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).comp θZ =
      θ₁ := by
    ext g i j
    rw [MonoidHom.coe_comp, Function.comp_apply, Matrix.GeneralLinearGroup.map_apply,
      toZMod_comp_eq_cast_toZModPow (s := 1) le_rfl]
    change ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
      (PadicInt.toZModPow 1 (θ_matZ g i j)) = _
    rw [hθ_toZModPow g 0 i j]
    have h0 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin d) (ZMod p) ↦
      (M : Matrix (Fin d) (Fin d) (ZMod p)) i j) (DFunLike.congr_fun (liftRec 0).2 g)
    simpa [glReduceModPow_apply_entry] using h0
  have hZ₀ : LiftsToPadicInt p ρ₀ := liftsToPadicInt_of_gl θZ hθZ_red
  have hZ : LiftsToPadicInt p ρ := (LiftsToPadicInt.congr hIso).mpr hZ₀
  exact ⟨hZ, liftsToPadic_of_liftsToPadicInt hZ, liftsToPadicInt_implies_liftsModPow hZ⟩

universe w w'

/-- **Green's lifting theorem**: if $\mathrm{Ext}^2_{\mathbb{F}_p G}(V, V) = 0$,
then $V$ lifts to $\mathbb{Z}_p G$, $\mathbb{Q}_p G$, and $(\mathbb{Z}/p^s\mathbb{Z})G$ for all
$s \ge 1$. -/
theorem green_lifting_theorem {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {V : Type w} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V) [CategoryTheory.HasExt.{w'} (Rep.{w} (ZMod p) G)]
    (hExt : Subsingleton (CategoryTheory.Abelian.Ext.{w'} (Rep.of ρ) (Rep.of ρ) 2)) :
    LiftsToPadicInt p ρ ∧ LiftsToPadic p ρ ∧ ∀ s ≥ 1, LiftsModPow p s ρ := by
  obtain ⟨G₀, hG₀, hFin₀, ⟨eG⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  let d := Module.finrank (ZMod p) V
  let b := Module.finBasis (ZMod p) V
  let eV : V ≃ₗ[ZMod p] (Fin d → ZMod p) := b.equivFun
  let ρ₀ : Representation (ZMod p) G₀ (Fin d → ZMod p) :=
    { toFun := fun g₀ ↦ eV.toLinearMap ∘ₗ ρ (eG.symm g₀) ∘ₗ eV.symm.toLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ ↦ by ext v i; simp [map_mul] }
  let eRep : ρ.Equiv (ρ₀.comp eG.toMonoidHom) :=
    Representation.Equiv.mk eV fun g ↦ by ext v; simp [ρ₀]
  have hIso : IsoRep ρ (ρ₀.comp eG.toMonoidHom) := (isoRep_def _ _).mpr ⟨eRep⟩
  have hH2₀ : Subsingleton (groupCohomology (Rep.of (Representation.linHom ρ₀ ρ₀)) 2) :=
    subsingleton_h2_linHom_of_ext2_mulEquiv eG ρ ρ₀ eRep hExt
  obtain ⟨hZ₀, hQ₀, hMod₀⟩ := green_lifting_theorem_of_h2 ρ₀ hH2₀
  exact ⟨(LiftsToPadicInt.congr hIso).mpr ((liftsToPadicInt_comp_mulEquiv_iff eG ρ₀).mpr hZ₀),
    (LiftsToPadic.congr hIso).mpr ((liftsToPadic_comp_mulEquiv_iff eG ρ₀).mpr hQ₀),
    fun s hs ↦ (LiftsModPow.congr hIso).mpr
      ((liftsModPow_comp_mulEquiv_iff eG ρ₀).mpr (hMod₀ s hs))⟩

end GreenLiftingTheorem

section ProjectiveCorollary

private lemma projective_asModule_comp_equiv {k G₀ V₀ : Type} [CommRing k] [Group G₀]
    {G : Type*} [Group G] (eG : G ≃* G₀) {V : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup V₀] [Module k V₀] {ρ : Representation k G V} {ρ₀ : Representation k G₀ V₀}
    (eV : ρ.Equiv (ρ₀.comp eG.toMonoidHom)) [Module.Projective k[G] ρ.asModule] :
    Module.Projective k[G₀] ρ₀.asModule := by
  refine Module.Projective.of_lifting_property ?_
  intro A B _ _ _ _ g f hsurj
  let πG : k[G] →+* k[G₀] := MonoidAlgebra.mapDomainRingHom k eG.toMonoidHom
  let πGinv : k[G₀] →+* k[G] := MonoidAlgebra.mapDomainRingHom k eG.symm.toMonoidHom
  let _ : Module k[G] A := Module.compHom A πG
  let _ : Module k[G] B := Module.compHom B πG
  have hπG_smul : ∀ (c : k) (a : k[G]), πG (c • a) = c • πG a := fun c a ↦ by
    rw [← smul_one_mul c a, ← smul_one_mul c (πG a), map_mul, MonoidAlgebra.one_def,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    dsimp only [πG]
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, map_one,
      MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hπGinv_smul : ∀ (c : k) (b : k[G₀]), πGinv (c • b) = c • πGinv b := fun c b ↦ by
    rw [← smul_one_mul c b, ← smul_one_mul c (πGinv b), map_mul, MonoidAlgebra.one_def,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    dsimp only [πGinv]
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, map_one,
      MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hπ_cancel : ∀ b : k[G₀], πG (πGinv b) = b := fun b ↦ by
    induction b using MonoidAlgebra.induction_on with
    | of g₀ =>
      simp [πG, πGinv, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single]
    | add b₁ b₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | smul c b h₁ => rw [hπGinv_smul, hπG_smul, h₁]
  have h_fwd : ∀ (a : k[G]) (x : ρ.asModule),
      ρ₀.asModuleEquiv.symm (eV (ρ.asModuleEquiv (a • x))) =
        πG a • ρ₀.asModuleEquiv.symm (eV (ρ.asModuleEquiv x)) := by
    intro a x
    induction a using MonoidAlgebra.induction_on with
    | of g' =>
      have h1 : eV (ρ g' (ρ.asModuleEquiv x)) = ρ₀ (eG g') (eV (ρ.asModuleEquiv x)) :=
        LinearMap.congr_fun (eV.isIntertwining' g') (ρ.asModuleEquiv x)
      have h2 := Representation.asModuleEquiv_symm_map_rho ρ g' (ρ.asModuleEquiv x)
      rw [ρ.asModuleEquiv.symm_apply_apply] at h2
      change ρ₀.asModuleEquiv.symm (eV (ρ.asModuleEquiv (MonoidAlgebra.of k G g' • x))) =
        πG (MonoidAlgebra.of k G g') • ρ₀.asModuleEquiv.symm (eV (ρ.asModuleEquiv x))
      rw [← h2, ρ.asModuleEquiv.apply_symm_apply, h1]
      have hπ : πG (MonoidAlgebra.of k G g') = MonoidAlgebra.of k G₀ (eG g') := by
        simp [πG, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
          MonoidAlgebra.mapDomain_single]
      rw [hπ, Representation.asModuleEquiv_symm_map_rho]
    | add a₁ a₂ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]
    | smul c a h₁ => rw [smul_assoc, map_smul, map_smul, map_smul, h₁, hπG_smul, smul_assoc]
  have h_bwd : ∀ (b : k[G₀]) (x : ρ₀.asModule),
      ρ.asModuleEquiv.symm (eV.symm (ρ₀.asModuleEquiv (b • x))) =
        πGinv b • ρ.asModuleEquiv.symm (eV.symm (ρ₀.asModuleEquiv x)) := by
    intro b x
    induction b using MonoidAlgebra.induction_on with
    | of g₀ =>
      have h1 : eV.symm (ρ₀ g₀ (ρ₀.asModuleEquiv x)) =
          ρ (eG.symm g₀) (eV.symm (ρ₀.asModuleEquiv x)) := by
        have h0 := LinearMap.congr_fun (eV.symm.isIntertwining' (eG.symm g₀))
          (ρ₀.asModuleEquiv x)
        change eV.symm (ρ₀ (eG (eG.symm g₀)) (ρ₀.asModuleEquiv x)) =
          ρ (eG.symm g₀) (eV.symm (ρ₀.asModuleEquiv x)) at h0
        rw [eG.apply_symm_apply] at h0
        exact h0
      have h2 := Representation.asModuleEquiv_symm_map_rho ρ₀ g₀ (ρ₀.asModuleEquiv x)
      rw [ρ₀.asModuleEquiv.symm_apply_apply] at h2
      change ρ.asModuleEquiv.symm (eV.symm (ρ₀.asModuleEquiv (MonoidAlgebra.of k G₀ g₀ • x))) =
        πGinv (MonoidAlgebra.of k G₀ g₀) • ρ.asModuleEquiv.symm (eV.symm (ρ₀.asModuleEquiv x))
      rw [← h2, ρ₀.asModuleEquiv.apply_symm_apply, h1]
      have hπ : πGinv (MonoidAlgebra.of k G₀ g₀) = MonoidAlgebra.of k G (eG.symm g₀) := by
        simp [πGinv, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
          MonoidAlgebra.mapDomain_single]
      rw [hπ, Representation.asModuleEquiv_symm_map_rho]
    | add b₁ b₂ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]
    | smul c b h₁ => rw [smul_assoc, map_smul, map_smul, map_smul, h₁, hπGinv_smul, smul_assoc]
  let fG : ρ.asModule →ₗ[k[G]] B :=
    { toFun := fun v ↦ f (ρ₀.asModuleEquiv.symm (eV (ρ.asModuleEquiv v)))
      map_add' := fun x y ↦ by rw [map_add, map_add, map_add, map_add]
      map_smul' := fun a x ↦ by
        rw [h_fwd, f.map_smul]
        rfl }
  let gG : A →ₗ[k[G]] B :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r x ↦ g.map_smul (πG r) x }
  obtain ⟨sG, hsG⟩ := Module.projective_lifting_property gG fG hsurj
  refine ⟨{
    toFun := fun v₀ ↦ sG (ρ.asModuleEquiv.symm (eV.symm (ρ₀.asModuleEquiv v₀)))
    map_add' := fun x y ↦ by rw [map_add, map_add, map_add, map_add]
    map_smul' := fun b x ↦ by
      rw [h_bwd, sG.map_smul]
      have hsm : ∀ (r : k[G]) (a : A), r • a = πG r • a := fun _ _ ↦ rfl
      rw [hsm, hπ_cancel]
      rfl }, ?_⟩
  ext v₀
  have hpt := LinearMap.congr_fun hsG (ρ.asModuleEquiv.symm (eV.symm (ρ₀.asModuleEquiv v₀)))
  dsimp only [LinearMap.comp_apply, gG, fG, LinearMap.coe_mk, AddHom.coe_mk] at hpt
  rw [ρ.asModuleEquiv.apply_symm_apply, eV.apply_symm_apply,
    ρ₀.asModuleEquiv.symm_apply_apply] at hpt
  exact hpt

/-- **Corollary:** Every finitely generated projective
$\mathbb{F}_p G$-module lifts to $\mathbb{Z}_p G$. -/
theorem liftsToPadicInt_of_projective {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V) [Module.Projective (ZMod p)[G] ρ.asModule] :
    LiftsToPadicInt p ρ := by
  obtain ⟨G₀, hG₀, hFin₀, ⟨eG⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  let d := Module.finrank (ZMod p) V
  let b := Module.finBasis (ZMod p) V
  let eV : V ≃ₗ[ZMod p] (Fin d → ZMod p) := b.equivFun
  let ρ₀ : Representation (ZMod p) G₀ (Fin d → ZMod p) :=
    { toFun := fun g₀ ↦ eV.toLinearMap ∘ₗ ρ (eG.symm g₀) ∘ₗ eV.symm.toLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ ↦ by ext v i; simp [map_mul] }
  let eRep : ρ.Equiv (ρ₀.comp eG.toMonoidHom) :=
    Representation.Equiv.mk eV fun g ↦ by ext v; simp [ρ₀]
  have : Module.Projective (ZMod p)[G₀] ρ₀.asModule :=
    projective_asModule_comp_equiv eG eRep
  have hH2₀ : Subsingleton (groupCohomology (Rep.of (Representation.linHom ρ₀ ρ₀)) 2) :=
    subsingleton_h2_linHom_of_projective ρ₀
  obtain ⟨hZ₀, -, -⟩ := green_lifting_theorem_of_h2 ρ₀ hH2₀
  exact (LiftsToPadicInt.congr ((isoRep_def _ _).mpr ⟨eRep⟩)).mpr
    ((liftsToPadicInt_comp_mulEquiv_iff eG ρ₀).mpr hZ₀)

/-- **Corollary:** Every finitely generated projective
$\mathbb{F}_p G$-module lifts to $\mathbb{Q}_p G$. -/
theorem liftsToPadic_of_projective {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V) [Module.Projective (ZMod p)[G] ρ.asModule] :
    LiftsToPadic p ρ :=
  liftsToPadic_of_liftsToPadicInt (liftsToPadicInt_of_projective ρ)

/-- **Corollary:** Every finitely generated projective
$\mathbb{F}_p G$-module lifts to $(\mathbb{Z}/p^s\mathbb{Z})G$ for every $s \ge 1$. -/
theorem liftsModPow_of_projective {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V) [Module.Projective (ZMod p)[G] ρ.asModule]
    (s : ℕ) (hs : 1 ≤ s) :
    LiftsModPow p s ρ :=
  liftsToPadicInt_implies_liftsModPow (liftsToPadicInt_of_projective ρ) s hs

end ProjectiveCorollary

end Papers.arxiv_2411_16379
