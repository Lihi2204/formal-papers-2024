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

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.RepresentationTheory.Rep.Res
public import Papers.arxiv_2411_16379.GreenLifting
public import TauCeti.RepresentationTheory.BaseChange

import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Induction.Basic
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.OfModule

/-!
# Auxiliary Infrastructure for the Green Correspondence Lifting Criterion

Provides mod-$p$ quotient equivalences, finite-biproduct lifting lemmas, relative projectivity
induction/restriction adjunction facts, self-duality of finite projective $R[G]$-modules via their
canonical group-algebra dual, and tensor-product base-change bridges for `GreenLiftingCor.lean`.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 2, lines 276--278.
-/

public section

namespace Papers.arxiv_2411_16379

open CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra Pointwise TensorProduct

lemma toZMod_val_sub_mem_pTimesSubmodule {p : ℕ} [Fact p.Prime] {X : Type*}
    [AddCommGroup X] [Module ℤ_[p] X] (r : ℤ_[p]) (x : X) :
    ((PadicInt.toZMod r).val : ℤ_[p]) • x - r • x ∈ pTimesSubmodule p (R := ℤ_[p]) (W := X) := by
  have hker : ((PadicInt.toZMod r).val : ℤ_[p]) - r ∈
      RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    dvd_def] at hker
  obtain ⟨q, hq⟩ := hker
  rw [mem_pTimesSubmodule_iff]
  exact ⟨q • x, by rw [smul_smul, ← hq, sub_smul, Nat.cast_smul_eq_nsmul]⟩

/-- Transport an equivalence of $R G$-representations to their mod-$p$ quotients $W / pW$. -/
noncomputable def quotientPrimeRepEquivOfEquiv' {p : ℕ} [Fact p.Prime] {R : Type*}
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
  have hlinv : ∀ x, bwd (fwd x) = x := fun x ↦ by
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    simp [fwd, bwd]
  have hrinv : ∀ y, fwd (bwd y) = y := fun y ↦ by
    rcases QuotientModP.mk_surjective p y with ⟨w, rfl⟩
    simp [fwd, bwd]
  refine Representation.Equiv.mk
    (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hrinv) (LinearMap.ext hlinv)) fun g ↦ ?_
  apply LinearMap.ext; intro x
  rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
  simp only [LinearMap.comp_apply]
  change fwd (quotientPrimeRep p ρ₁ g (QuotientModP.mk p w)) =
    quotientPrimeRep p ρ₂ g (fwd (QuotientModP.mk p w))
  simp only [fwd, QuotientModP.liftAddHom_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    quotientPrimeRep_apply_mk]
  exact congrArg (QuotientModP.mk p) (LinearMap.congr_fun (e.isIntertwining' g) w)

@[simp]
lemma quotientPrimeRepEquivOfEquiv'_mk {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {G : Type*} [Group G] {W₁ W₂ : Type*} [AddCommGroup W₁] [Module R W₁]
    [AddCommGroup W₂] [Module R W₂] {ρ₁ : Representation R G W₁} {ρ₂ : Representation R G W₂}
    (e : ρ₁.Equiv ρ₂) (w : W₁) :
    quotientPrimeRepEquivOfEquiv' (p := p) e (QuotientModP.mk p w) = QuotientModP.mk p (e w) := by
  dsimp [quotientPrimeRepEquivOfEquiv']
  rw [QuotientModP.liftAddHom_mk]
  rfl

private noncomputable def quotientModPPiFwd {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {ι : Type*} (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] :
    QuotientModP p R (∀ i, W i) →ₗ[ZMod p] (∀ i, QuotientModP p R (W i)) :=
  QuotientModP.liftAddHom p
    { toFun := fun f i ↦ QuotientModP.mk p (f i)
      map_zero' := by ext1 i; simp
      map_add' := fun x y ↦ by ext1 i; simp }

private lemma quotientModPPiFwd_mk {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {ι : Type*}
    (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] (f : ∀ i, W i) (i : ι) :
    quotientModPPiFwd (p := p) (R := R) W (QuotientModP.mk p f) i = QuotientModP.mk p (f i) :=
  congrFun (QuotientModP.liftAddHom_mk p _ f) i

/-- $\mathbb{F}_p$-linear equivalence $(\prod_i W_i) / p (\prod_i W_i) \simeq \prod_i (W_i / pW_i)$
for a family of $R$-modules. -/
noncomputable def quotientModPPiEquiv {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {ι : Type*} (W : ι → Type*) [∀ i, AddCommGroup (W i)]
    [∀ i, Module R (W i)] :
    QuotientModP p R (∀ i, W i) ≃ₗ[ZMod p] (∀ i, QuotientModP p R (W i)) := by
  classical
  let fwd := quotientModPPiFwd (p := p) (R := R) W
  let liftFn : (∀ i, QuotientModP p R (W i)) → (∀ i, W i) := fun f i ↦
    Classical.choose (QuotientModP.mk_surjective p (f i))
  have hliftFn : ∀ f i, QuotientModP.mk p (R := R) (liftFn f i) = f i := fun f i ↦
    Classical.choose_spec (QuotientModP.mk_surjective p (f i))
  let bwd : (∀ i, QuotientModP p R (W i)) →ₗ[ZMod p] QuotientModP p R (∀ i, W i) :=
    { toFun := fun f ↦ QuotientModP.mk p (liftFn f)
      map_add' := fun f g ↦ by
        rw [← QuotientModP.mk_add, QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
        have hex : ∀ i, ∃ x : W i, (p : R) • x =
            liftFn (f + g) i - (liftFn f i + liftFn g i) := fun i ↦ by
          rw [← mem_pTimesSubmodule_iff (p := p), ← QuotientModP.mk_eq_mk_iff,
            QuotientModP.mk_add, hliftFn, hliftFn, hliftFn, Pi.add_apply]
        choose x hx using hex
        exact ⟨x, funext fun i ↦ hx i⟩
      map_smul' := fun a f ↦ by
        rw [RingHom.id_apply, QuotientModP.mk_smul, QuotientModP.mk_eq_mk_iff,
          mem_pTimesSubmodule_iff]
        have hex : ∀ i, ∃ x : W i, (p : R) • x =
            liftFn (a • f) i - (a.val : R) • liftFn f i := fun i ↦ by
          rw [← mem_pTimesSubmodule_iff (p := p), ← QuotientModP.mk_eq_mk_iff,
            ← QuotientModP.mk_smul, hliftFn, hliftFn, Pi.smul_apply]
        choose x hx using hex
        exact ⟨x, funext fun i ↦ hx i⟩ }
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun f ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · ext1 i
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    change quotientModPPiFwd W (QuotientModP.mk p (liftFn f)) i = f i
    rw [quotientModPPiFwd_mk, hliftFn]
  · rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    have hfun : fwd (QuotientModP.mk p w) = fun i ↦ QuotientModP.mk p (w i) :=
      funext fun i ↦ quotientModPPiFwd_mk W w i
    change bwd (fwd (QuotientModP.mk p w)) = QuotientModP.mk p w
    rw [hfun]
    change QuotientModP.mk p (liftFn (fun i ↦ QuotientModP.mk p (w i))) = QuotientModP.mk p w
    rw [QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
    have hex : ∀ i, ∃ y : W i, (p : R) • y =
        liftFn (fun i ↦ QuotientModP.mk p (w i)) i - w i := fun i ↦ by
      rw [← mem_pTimesSubmodule_iff (p := p), ← QuotientModP.mk_eq_mk_iff]
      exact hliftFn (fun i ↦ QuotientModP.mk p (w i)) i
    choose y hy using hex
    exact ⟨y, funext fun i ↦ hy i⟩

lemma quotientModPPiEquiv_mk {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {ι : Type*}
    (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] (f : ∀ i, W i)
    (i : ι) :
    quotientModPPiEquiv (p := p) (R := R) W (QuotientModP.mk p f) i = QuotientModP.mk p (f i) :=
  quotientModPPiFwd_mk W f i

lemma moduleFinite_quotientModP_of_free {p : ℕ} [Fact p.Prime] (W : Type*)
    [AddCommGroup W] [Module ℤ_[p] W] [Module.Free ℤ_[p] W] [Module.Finite ℤ_[p] W] :
    Module.Finite (ZMod p) (QuotientModP p ℤ_[p] W) := by
  let d := Module.finrank ℤ_[p] W
  let eW : W ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) := (Module.finBasis ℤ_[p] W).equivFun
  let ρtriv : Representation ℤ_[p] Unit W := Representation.trivial ℤ_[p] Unit W
  let ρtriv' : Representation ℤ_[p] Unit (Fin d → ℤ_[p]) := Representation.trivial ℤ_[p] Unit _
  let eRep : ρtriv.Equiv ρtriv' := Representation.Equiv.mk eW fun _ ↦ rfl
  let eQ := (quotientPrimeRepEquivOfEquiv' (p := p) eRep).toLinearEquiv
  let ePi := quotientModPPiEquiv (p := p) (R := ℤ_[p]) (fun _ : Fin d ↦ ℤ_[p])
  have h1 : Module.Finite (ZMod p) (QuotientModP p ℤ_[p] ℤ_[p]) := by
    let fwd : QuotientModP p ℤ_[p] ℤ_[p] →ₗ[ZMod p] ZMod p :=
      QuotientModP.liftAddHom p (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toAddMonoidHom
    let bwd : ZMod p →ₗ[ZMod p] QuotientModP p ℤ_[p] ℤ_[p] :=
      { toFun := fun a ↦ QuotientModP.mk p (a.val : ℤ_[p])
        map_add' := fun a b ↦ by
          rw [← QuotientModP.mk_add, QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
          have hker : ((a + b).val : ℤ_[p]) - ((a.val : ℤ_[p]) + (b.val : ℤ_[p])) ∈
              RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
            rw [RingHom.mem_ker, map_sub, map_add, map_natCast, map_natCast, map_natCast,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
          rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
            dvd_def] at hker
          obtain ⟨q, hq⟩ := hker; exact ⟨q, by simpa [smul_eq_mul] using hq.symm⟩
        map_smul' := fun c a ↦ by
          rw [RingHom.id_apply, QuotientModP.mk_smul, QuotientModP.mk_eq_mk_iff,
            mem_pTimesSubmodule_iff]
          have hker : ((c * a).val : ℤ_[p]) - (c.val : ℤ_[p]) • (a.val : ℤ_[p]) ∈
              RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
            rw [RingHom.mem_ker, smul_eq_mul, map_sub, map_mul, map_natCast, map_natCast,
              map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
              ZMod.natCast_zmod_val, sub_self]
          rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
            dvd_def] at hker
          obtain ⟨q, hq⟩ := hker; exact ⟨q, by simpa [smul_eq_mul] using hq.symm⟩ }
    have hlinv : ∀ x, bwd (fwd x) = x := fun x ↦ by
      rcases QuotientModP.mk_surjective p x with ⟨r, rfl⟩
      rw [LinearMap.coe_mk]
      dsimp only [fwd]
      rw [QuotientModP.liftAddHom_mk]
      change QuotientModP.mk p ((PadicInt.toZMod r).val : ℤ_[p]) = QuotientModP.mk p r
      rw [QuotientModP.mk_eq_mk_iff]
      simpa using toZMod_val_sub_mem_pTimesSubmodule r (1 : ℤ_[p])
    have hrinv : ∀ y, fwd (bwd y) = y := fun y ↦ by
      dsimp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [QuotientModP.liftAddHom_mk]
      simp
    exact Module.Finite.equiv (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hrinv)
      (LinearMap.ext hlinv)).symm
  exact Module.Finite.equiv (eQ.trans ePi).symm

/-- Direct product $R G$-representation on the dependent function space $\prod_i W_i$. -/
noncomputable def repPi {R G : Type*} [CommRing R] [Monoid G] {ι : Type*}
    (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (ρ : ∀ i, Representation R G (W i)) :
    Representation R G (∀ i, W i) where
  toFun g :=
    { toFun := fun f i ↦ ρ i g (f i)
      map_add' := fun _ _ ↦ by ext1 i; exact map_add (ρ i g) _ _
      map_smul' := fun r _ ↦ by ext1 i; exact map_smul (ρ i g) r _ }
  map_one' := by ext f i; simp
  map_mul' g₁ g₂ := by ext f i; simp [map_mul]

section BiproductAndAdjunctionUniverses

universe u v w

/-- Categorical isomorphism between a finite biproduct $\bigoplus_{i < n} B_i$ in `Rep k G` and
the product representation `Rep.of (repPi ...)`. -/
noncomputable def biproductIsoPi {k : Type u} {G : Type v} [CommRing k] [Group G]
    (n : ℕ) (B : Fin n → Rep.{w} k G) [HasBiproduct B] :
    biproduct B ≅ Rep.of (repPi (fun i ↦ B i) (fun i ↦ (B i).ρ)) := by
  let Rpi := Rep.of (repPi (fun i ↦ B i) (fun i ↦ (B i).ρ))
  let ιMap (i : Fin n) : B i ⟶ Rpi :=
    Rep.ofHom
      { toFun := fun (v : B i) ↦ Pi.single i v
        map_add' := fun u v ↦ by
          ext j; by_cases hij : j = i
          · subst hij; simp
          · simp [Pi.single_eq_of_ne hij]
        map_smul' := fun r v ↦ by
          ext j; by_cases hij : j = i
          · subst hij; simp
          · simp [Pi.single_eq_of_ne hij]
        isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ by
          ext j; by_cases hij : j = i
          · subst hij; simp [repPi]
          · simp [repPi, Pi.single_eq_of_ne hij] }
  let πMap (i : Fin n) : Rpi ⟶ B i :=
    Rep.ofHom
      { toFun := fun f ↦ f i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  have hsame (i : Fin n) : ιMap i ≫ πMap i = 𝟙 (B i) := by
    ext v; simp [ιMap, πMap]
  have hne {i j : Fin n} (hij : i ≠ j) : ιMap i ≫ πMap j = 0 := by
    ext v; simp [ιMap, πMap, hij.symm]
  refine ⟨biproduct.desc ιMap, biproduct.lift πMap, ?_, ?_⟩
  · refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      biproduct.ι_π]
    split_ifs with h
    · subst h; exact hsame i
    · exact hne h
  · refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f ↦ ?_))
    ext j
    let gSum (s : Finset (Fin n)) : Rpi ⟶ Rpi := ∑ i ∈ s, (πMap i ≫ ιMap i : Rpi ⟶ Rpi)
    have heval : ∀ (s : Finset (Fin n)) (u : Rpi),
        ((gSum s).hom u) j = ∑ i ∈ s, (Rep.Hom.hom (πMap i ≫ ιMap i)) u j := by
      intro s u
      induction s using Finset.induction with
      | empty => simp [gSum]; rfl
      | @insert i s hi ih =>
        have hgs : gSum (insert i s) = (πMap i ≫ ιMap i) + gSum s :=
          Finset.sum_insert hi
        rw [hgs, Finset.sum_insert hi]
        change ((πMap i ≫ ιMap i).hom u + (gSum s).hom u) j = _
        rw [Pi.add_apply, ih]
    have hsum : biproduct.lift πMap ≫ biproduct.desc ιMap = gSum Finset.univ :=
      biproduct.lift_desc
    have h1 := congrArg (fun φ : Rpi ⟶ Rpi ↦ φ.hom f j) hsum
    change (Rep.Hom.hom (biproduct.lift πMap ≫ biproduct.desc ιMap)) f j = f j
    rw [h1, heval]
    change ∑ i : Fin n, (Pi.single i (f i) : ∀ a, B a) j = f j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

lemma liftsToPadicInt_of_forall_biproduct {p : ℕ} [Fact p.Prime] {G : Type v} [Group G]
    (n : ℕ) (B : Fin n → Rep.{w} (ZMod p) G) [HasBiproduct B]
    (M : Rep.{w} (ZMod p) G) (eM : M ≅ biproduct B)
    (hB : ∀ i, LiftsToPadicInt p (B i).ρ) : LiftsToPadicInt p M.ρ := by
  have hB' : ∀ i, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℤ_[p] W) (_ : Module.Free ℤ_[p] W)
      (_ : Module.Finite ℤ_[p] W) (ρW : Representation ℤ_[p] G W),
      IsoRep (quotientPrimeRep p ρW) (B i).ρ := fun i ↦ by
    have hi := hB i
    rw [liftsToPadicInt_def] at hi
    exact hi
  choose W _ _ _ _ ρW hW using hB'
  let WT : Fin n → Type := W
  have hρW_iso : ∀ i, ∃ _ : (quotientPrimeRep p (ρW i)).Equiv (B i).ρ, True := fun i ↦ by
    obtain ⟨e⟩ := (isoRep_def _ _).mp (hW i)
    exact ⟨e, trivial⟩
  choose eW _ using hρW_iso
  let Wprod := ∀ i : Fin n, WT i
  let ρProd : Representation ℤ_[p] G Wprod := repPi WT ρW
  have : Module.Free ℤ_[p] Wprod := Module.Free.pi ℤ_[p] WT
  have : Module.Finite ℤ_[p] Wprod := Module.Finite.pi
  let ePi := quotientModPPiEquiv (p := p) (R := ℤ_[p]) WT
  let eCoord : (∀ i : Fin n, QuotientModP p ℤ_[p] (WT i)) ≃ₗ[ZMod p] (∀ i : Fin n, B i) :=
    LinearEquiv.piCongrRight fun i ↦ (eW i).toLinearEquiv
  let eRep : (quotientPrimeRep p ρProd).Equiv (repPi (fun i ↦ B i) (fun i ↦ (B i).ρ)) :=
    Representation.Equiv.mk (ePi.trans eCoord) fun g ↦ LinearMap.ext fun x ↦ by
      rcases QuotientModP.mk_surjective p x with ⟨f, rfl⟩
      ext1 i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        quotientPrimeRep_apply_mk]
      change (eW i) (ePi (QuotientModP.mk p (ρProd g f)) i) =
        (B i).ρ g ((eW i) (ePi (QuotientModP.mk p f) i))
      rw [quotientModPPiEquiv_mk, quotientModPPiEquiv_mk]
      have hi := LinearMap.congr_fun ((eW i).isIntertwining' g) (QuotientModP.mk p (f i))
      simpa [quotientPrimeRep_apply_mk, ρProd, repPi] using hi
  let eIso := (biproductIsoPi n B).symm ≪≫ eM.symm
  let eIsoLin : (∀ i : Fin n, B i) ≃ₗ[ZMod p] M :=
    LinearEquiv.ofLinearMap eIso.hom.hom.toLinearMap eIso.inv.hom.toLinearMap
      (LinearMap.ext fun x ↦ LinearMap.congr_fun
        (congrArg (fun φ : M ⟶ M ↦ φ.hom.toLinearMap) eIso.inv_hom_id) x)
      (LinearMap.ext fun x ↦ LinearMap.congr_fun
        (congrArg (fun φ ↦ φ.hom.toLinearMap) eIso.hom_inv_id) x)
  let eIsoRep : (repPi (fun i ↦ B i) (fun i ↦ (B i).ρ)).Equiv M.ρ :=
    Representation.Equiv.mk eIsoLin fun g ↦ LinearMap.ext fun x ↦
      Rep.hom_comm_apply eIso.hom g x
  rw [liftsToPadicInt_def]
  exact ⟨Wprod, inferInstance, inferInstance, inferInstance, inferInstance, ρProd,
    (isoRep_def _ _).mpr ⟨eRep.trans eIsoRep⟩⟩

lemma liftsToPadicInt_prod {p : ℕ} [Fact p.Prime] {G : Type v} [Group G]
    (M₁ M₂ : Rep.{w} (ZMod p) G) (h₁ : LiftsToPadicInt p M₁.ρ) (h₂ : LiftsToPadicInt p M₂.ρ) :
    LiftsToPadicInt p (M₁ ⊞ M₂).ρ := by
  let _ := Abelian.hasFiniteBiproducts (C := Rep.{w} (ZMod p) G)
  let _ := hasBinaryBiproducts_of_finite_biproducts (C := Rep.{w} (ZMod p) G)
  let B : Fin 2 → Rep.{w} (ZMod p) G := fun i ↦ if i = 0 then M₁ else M₂
  have eB0 : B 0 ≅ M₁ := eqToIso (by simp [B])
  have eB1 : B 1 ≅ M₂ := eqToIso (by simp [B])
  have eB : M₁ ⊞ M₂ ≅ biproduct B := by
    let lft : M₁ ⊞ M₂ ⟶ biproduct B :=
      biproduct.lift fun i ↦ match i with
        | ⟨0, _⟩ => biprod.fst ≫ eB0.inv
        | ⟨1, _⟩ => biprod.snd ≫ eB1.inv
    let dsc : biproduct B ⟶ M₁ ⊞ M₂ :=
      biproduct.desc fun i ↦ match i with
        | ⟨0, _⟩ => eB0.hom ≫ biprod.inl
        | ⟨1, _⟩ => eB1.hom ≫ biprod.inr
    refine ⟨lft, dsc, ?_, ?_⟩
    · apply biprod.hom_ext'
      · simp [lft, dsc, biproduct.lift_desc, Fin.sum_univ_two]
      · simp [lft, dsc, biproduct.lift_desc, Fin.sum_univ_two]
    · refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [lft, dsc]
  exact liftsToPadicInt_of_forall_biproduct 2 B (M₁ ⊞ M₂) eB fun i ↦ by
    fin_cases i
    · simpa [B] using h₁
    · simpa [B] using h₂

lemma projective_ind {k : Type u} {G : Type v} [CommRing k] [Group G]
    (N : Subgroup G) (Y : Rep.{max w v u} k N) [Projective Y] :
    Projective (Rep.ind N.subtype Y) :=
  (Rep.indResAdjunction.{w, u, v, v} k N.subtype).map_projective Y inferInstance

end BiproductAndAdjunctionUniverses

private lemma monoidAlgebra_single_mul_coeff {R G : Type*} [CommRing R] [Group G] [Finite G]
    (k : G) (u : R[G]) (g : G) :
    (MonoidAlgebra.single k (1 : R) * u).coeff g = u.coeff (k⁻¹ * g) := by
  classical
  let _ := Fintype.ofFinite G
  have hu : u = ∑ x : G, MonoidAlgebra.single x (u.coeff x) := by
    ext y
    simp only [MonoidAlgebra.coeff_sum]
    change u.coeff y = (∑ x : G, Finsupp.single x (u.coeff x)) y
    rw [Finset.sum_apply' (s := Finset.univ)]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hu, Finset.mul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul]
  change (∑ x : G, MonoidAlgebra.single (k * x) (u.coeff x)).coeff g = _
  rw [MonoidAlgebra.coeff_sum]
  change (∑ x : G, (MonoidAlgebra.single (k * x) (u.coeff x)).coeff) g = _
  rw [Finset.sum_apply' (s := Finset.univ)]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single (k⁻¹ * g)]
  · simp
  · intro x _ hx
    rw [ite_eq_right_iff]; intro hk; exact absurd (by rw [← hk, inv_mul_cancel_left]) hx
  · intro hk; exact absurd (Finset.mem_univ _) hk

private noncomputable def monoidAlgebraDualEquiv (R G : Type*) [CommRing R] [Group G] [Finite G] :
    (Representation.ofModule' (k := R) (G := G) R[G]).dual.asModule ≃ₗ[R[G]]
      (Representation.ofModule' (k := R) (G := G) R[G]).asModule := by
  classical
  let _ := Fintype.ofFinite G
  let ρ := Representation.ofModule' (k := R) (G := G) R[G]
  have hρ_apply : ∀ (g : G) (b : R[G]), ρ g b = MonoidAlgebra.single g 1 * b := fun _ _ ↦ rfl
  let fwdLin : Module.Dual R R[G] →ₗ[R] R[G] :=
    { toFun := fun φ ↦ ∑ g : G, φ (MonoidAlgebra.single g 1) • MonoidAlgebra.single g 1
      map_add' := fun _ _ ↦ by
        simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r φ ↦ by
        simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  let fwdInt : ρ.dual.IntertwiningMap ρ :=
    { toLinearMap := fwdLin
      isIntertwining' := fun h ↦ LinearMap.ext fun φ ↦ by
        have h1 : ∀ x : G, ρ.dual h φ (MonoidAlgebra.single x 1) =
            φ (MonoidAlgebra.single (h⁻¹ * x) 1) := fun x ↦ by
          simp only [Representation.dual_apply, Module.Dual.transpose_apply,
            LinearMap.comp_apply, hρ_apply, MonoidAlgebra.single_mul_single, mul_one]
        change (∑ x : G, ρ.dual h φ (MonoidAlgebra.single x 1) • MonoidAlgebra.single x 1) =
          MonoidAlgebra.single h (1 : R) *
            ∑ u : G, φ (MonoidAlgebra.single u 1) • MonoidAlgebra.single u 1
        rw [Finset.mul_sum]
        simp_rw [h1, mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]
        exact (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun u ↦ by simp).symm }
  let bwdLin : R[G] →ₗ[R] Module.Dual R R[G] :=
    { toFun := fun a ↦
        { toFun := fun b ↦ ∑ g : G, a.coeff g * b.coeff g
          map_add' := fun _ _ ↦ by
            simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r b ↦ by
            dsimp only [RingHom.id_apply]
            simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_left_comm,
              Finset.mul_sum] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
        dsimp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          smul_eq_mul]
        simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc,
          Finset.mul_sum] }
  let bwdInt : ρ.IntertwiningMap ρ.dual :=
    { toLinearMap := bwdLin
      isIntertwining' := fun h ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
        change (∑ g : G, (MonoidAlgebra.single h (1 : R) * a).coeff g * b.coeff g) =
          (∑ g : G, a.coeff g * (MonoidAlgebra.single h⁻¹ (1 : R) * b).coeff g)
        simp_rw [monoidAlgebra_single_mul_coeff]
        exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ by simp }
  let fwd := Representation.IntertwiningMap.equivLinearMapAsModule ρ.dual ρ fwdInt
  let bwd := Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ.dual bwdInt
  have hfwd_coeff : ∀ (ψ : Module.Dual R R[G]) (g : G),
      (fwdLin ψ).coeff g = ψ (MonoidAlgebra.single g (1 : R)) := fun ψ g ↦ by
    dsimp only [fwdLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [MonoidAlgebra.coeff_sum]
    change (∑ x : G, (ψ (MonoidAlgebra.single x (1 : R)) • MonoidAlgebra.single x (1 : R)).coeff)
      g = _
    rw [Finset.sum_apply' (s := Finset.univ)]
    simp only [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun a ↦ by
      apply ρ.asModuleEquiv.injective
      change fwdLin (bwdLin (ρ.asModuleEquiv a)) = ρ.asModuleEquiv a
      ext g
      rw [hfwd_coeff]
      change ∑ u : G, (ρ.asModuleEquiv a).coeff u *
          (MonoidAlgebra.single g (1 : R)).coeff u = (ρ.asModuleEquiv a).coeff g
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single g]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hg; exact absurd (Finset.mem_univ g) hg)
    (LinearMap.ext fun φ ↦ by
      apply ρ.dual.asModuleEquiv.injective
      change bwdLin (fwdLin (ρ.dual.asModuleEquiv φ)) = ρ.dual.asModuleEquiv φ
      apply LinearMap.ext; intro b
      change ∑ g : G, (fwdLin (ρ.dual.asModuleEquiv φ)).coeff g * b.coeff g =
        (ρ.dual.asModuleEquiv φ) b
      simp_rw [hfwd_coeff]
      have hb : b = ∑ x : G, b.coeff x • MonoidAlgebra.single x (1 : R) := by
        ext g
        rw [MonoidAlgebra.coeff_sum]
        change b.coeff g = (∑ x : G, (b.coeff x • MonoidAlgebra.single x (1 : R)).coeff) g
        rw [Finset.sum_apply' (s := Finset.univ)]
        simp only [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single,
          Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      conv_rhs => rw [hb, map_sum]; simp only [map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun g _ ↦ mul_comm _ _)

lemma projective_dual_of_projective_of_finite {R G : Type*} [CommRing R] [Group G]
    [Finite G] (P' : Type*) [AddCommGroup P'] [Module R P'] [Module R[G] P']
    [IsScalarTower R R[G] P'] [Module.Finite R[G] P'] [Module.Projective R[G] P'] :
    Module.Projective R[G] (Representation.ofModule' (k := R) (G := G) P').dual.asModule := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' R[G] P'
  obtain ⟨i, hsi⟩ := Module.projective_lifting_property s LinearMap.id hs
  let ρP := Representation.ofModule' (k := R) (G := G) P'
  let ρF := Representation.ofModule' (k := R) (G := G) (Fin n → R[G])
  let _ : IsScalarTower R R[G] (Fin n → R[G]) := inferInstance
  let sInt : ρP.dual.IntertwiningMap ρF.dual :=
    { toFun := fun φ ↦ φ.comp (s.restrictScalars R)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      isIntertwining' := fun g ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun f ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.restrictScalars_apply]
        congr 1
        change MonoidAlgebra.single g⁻¹ (1 : R) • s f = s (MonoidAlgebra.single g⁻¹ (1 : R) • f)
        rw [← s.map_smul] }
  let iInt : ρF.dual.IntertwiningMap ρP.dual :=
    { toFun := fun ψ ↦ ψ.comp (i.restrictScalars R)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      isIntertwining' := fun g ↦ LinearMap.ext fun ψ ↦ LinearMap.ext fun p ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.restrictScalars_apply]
        congr 1
        change MonoidAlgebra.single g⁻¹ (1 : R) • i p = i (MonoidAlgebra.single g⁻¹ (1 : R) • p)
        rw [← i.map_smul] }
  let hsRep_dual := Representation.IntertwiningMap.equivLinearMapAsModule ρP.dual ρF.dual sInt
  let hiRep_dual := Representation.IntertwiningMap.equivLinearMapAsModule ρF.dual ρP.dual iInt
  have hsplit_dual : hiRep_dual.comp hsRep_dual = LinearMap.id := LinearMap.ext fun φ ↦ by
    apply ρP.dual.asModuleEquiv.injective; apply LinearMap.ext; intro p
    change (ρP.dual.asModuleEquiv φ) (s (i p)) = (ρP.dual.asModuleEquiv φ) p
    have h1 := LinearMap.congr_fun hsi p
    simpa using congrArg (ρP.dual.asModuleEquiv φ) h1
  let ρ0 := Representation.ofModule' (k := R) (G := G) R[G]
  let eDual := TauCeti.Representation.equivOfAsModuleLinearEquiv (monoidAlgebraDualEquiv R G)
  let eF_to_pi_int : ρF.dual.IntertwiningMap ρF :=
    { toFun := fun ψ j ↦ eDual (ψ.comp (LinearMap.single R (fun _ : Fin n ↦ R[G]) j))
      map_add' := fun _ _ ↦ funext fun j ↦ by rw [LinearMap.add_comp, map_add]; rfl
      map_smul' := fun _ _ ↦ funext fun j ↦ by rw [LinearMap.smul_comp, map_smul]; rfl
      isIntertwining' := fun g ↦ LinearMap.ext fun ψ ↦ funext fun j ↦ by
        have hcomp : (ρF.dual g ψ).comp (LinearMap.single R (fun _ : Fin n ↦ R[G]) j) =
            ρ0.dual g (ψ.comp (LinearMap.single R (fun _ : Fin n ↦ R[G]) j)) := by
          ext x
          simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
          congr 1; ext k; by_cases hjk : k = j
          · subst hjk; simp [ρF, ρ0, LinearMap.single_apply]
          · simp [ρF, LinearMap.single_apply, hjk]
        change eDual ((ρF.dual g ψ).comp (LinearMap.single R (fun _ : Fin n ↦ R[G]) j)) =
          ρF g (fun k ↦ eDual (ψ.comp (LinearMap.single R (fun _ : Fin n ↦ R[G]) k))) j
        rw [hcomp]
        exact LinearMap.congr_fun (eDual.isIntertwining' g) _ }
  let ePi_to_F_int : ρF.IntertwiningMap ρF.dual :=
    { toFun := fun f ↦ ∑ j : Fin n, (eDual.symm (f j)).comp (LinearMap.proj j)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [Pi.add_apply, map_add, LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.add_apply, LinearMap.proj_apply, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ LinearMap.ext fun v ↦ by
        dsimp only [RingHom.id_apply]
        simp only [Pi.smul_apply, map_smul, LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply, Finset.mul_sum]
      isIntertwining' := fun g ↦ LinearMap.ext fun f ↦ LinearMap.ext fun v ↦ by
        simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hg : eDual.symm (ρF g f j) = ρ0.dual g (eDual.symm (f j)) := by
          apply eDual.toLinearEquiv.injective
          change eDual (eDual.symm (ρF g f j)) = eDual (ρ0.dual g (eDual.symm (f j)))
          rw [eDual.apply_symm_apply]
          have h1 := LinearMap.congr_fun (eDual.isIntertwining' g) (eDual.symm (f j))
          change eDual (ρ0.dual g (eDual.symm (f j))) = ρ0 g (eDual (eDual.symm (f j))) at h1
          rw [eDual.apply_symm_apply] at h1; exact h1.symm
        rw [hg]; rfl }
  let eF_to_pi_rep := Representation.IntertwiningMap.equivLinearMapAsModule ρF.dual ρF eF_to_pi_int
  let ePi_to_F_rep := Representation.IntertwiningMap.equivLinearMapAsModule ρF ρF.dual ePi_to_F_int
  have hpi_cancel : ePi_to_F_rep.comp eF_to_pi_rep = LinearMap.id := LinearMap.ext fun ψ ↦ by
    apply ρF.dual.asModuleEquiv.injective; apply LinearMap.ext; intro v
    change (∑ j : Fin n, (eDual.symm (eDual ((ρF.dual.asModuleEquiv ψ).comp
        (LinearMap.single R (fun _ : Fin n ↦ R[G]) j)))).comp (LinearMap.proj j)) v =
      (ρF.dual.asModuleEquiv ψ) v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      eDual.symm_apply_apply]
    have hv : v = ∑ j : Fin n, LinearMap.single R (fun _ : Fin n ↦ R[G]) j (v j) := by
      ext k; simp only [Finset.sum_apply, LinearMap.single_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_rhs => rw [hv, map_sum]
  let eFMod := TauCeti.Representation.ofModule'AsModuleEquiv (k := R) (G := G) (Fin n → R[G])
  exact Module.Projective.of_split (eFMod.toLinearMap.comp (eF_to_pi_rep.comp hsRep_dual))
    (hiRep_dual.comp (ePi_to_F_rep.comp eFMod.symm.toLinearMap)) <| LinearMap.ext fun φ ↦ by
    change hiRep_dual (ePi_to_F_rep (eFMod.symm (eFMod (eF_to_pi_rep (hsRep_dual φ))))) = φ
    rw [eFMod.symm_apply_apply]
    have h1 := LinearMap.congr_fun hpi_cancel (hsRep_dual φ)
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1]
    exact LinearMap.congr_fun hsplit_dual φ

/-- Linear equivalence over $\mathbb{F}_p[G]$ between $(X / pX)$ and the base change
$\mathbb{F}_p \otimes_{\mathbb{Z}_p} X$ as modules over $\mathbb{F}_p[G]$. -/
noncomputable def quotientModPEquivBaseChangeAsModule {p : ℕ} [Fact p.Prime] {G X : Type*}
    [Group G] [AddCommGroup X] [Module ℤ_[p] X] (ρX : Representation ℤ_[p] G X) :
    let _ : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
    (quotientPrimeRep p ρX).asModule ≃ₗ[(ZMod p)[G]]
      (Representation.baseChange (ZMod p) ρX).asModule := by
  let _ : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
  have halg : ∀ r : ℤ_[p], algebraMap ℤ_[p] (ZMod p) r = PadicInt.toZMod r := fun _ ↦ rfl
  let fwd : QuotientModP p ℤ_[p] X →ₗ[ZMod p] (ZMod p) ⊗[ℤ_[p]] X :=
    QuotientModP.liftAddHom p
      { toFun := fun x ↦ (1 : ZMod p) ⊗ₜ[ℤ_[p]] x
        map_zero' := TensorProduct.tmul_zero _ _
        map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _ }
  let _ : Module ℤ_[p] (QuotientModP p ℤ_[p] X) := Module.compHom _ PadicInt.toZMod
  have hsmul_r : ∀ (r : ℤ_[p]) (x : X),
      (PadicInt.toZMod r) • QuotientModP.mk p x = QuotientModP.mk p (r • x) := fun r x ↦ by
    rw [QuotientModP.mk_smul, QuotientModP.mk_eq_mk_iff]
    exact toZMod_val_sub_mem_pTimesSubmodule r x
  let bwdZ : (ZMod p) ⊗[ℤ_[p]] X →ₗ[ℤ_[p]] QuotientModP p ℤ_[p] X :=
    TensorProduct.lift
      { toFun := fun c ↦
          { toFun := fun x ↦ c • QuotientModP.mk p x
            map_add' := fun x y ↦ by rw [QuotientModP.mk_add, smul_add]
            map_smul' := fun r x ↦ by
              change c • QuotientModP.mk p (r • x) =
                (PadicInt.toZMod r) • (c • QuotientModP.mk p x)
              rw [← hsmul_r, smul_comm c (PadicInt.toZMod r)] }
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ add_smul c₁ c₂ (QuotientModP.mk p x)
        map_smul' := fun r c ↦ LinearMap.ext fun x ↦ by
          change (algebraMap ℤ_[p] (ZMod p) r * c) • QuotientModP.mk p x =
            (PadicInt.toZMod r) • (c • QuotientModP.mk p x)
          rw [halg, mul_smul] }
  let bwd : (ZMod p) ⊗[ℤ_[p]] X →ₗ[ZMod p] QuotientModP p ℤ_[p] X :=
    { toFun := bwdZ
      map_add' := bwdZ.map_add
      map_smul' := fun a z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c x =>
          rw [RingHom.id_apply, TensorProduct.smul_tmul', smul_eq_mul]
          change (a * c) • QuotientModP.mk p x = a • (c • QuotientModP.mk p x)
          rw [mul_smul]
        | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }
  have hlinv : bwd.comp fwd = LinearMap.id := LinearMap.ext fun q ↦ by
    rcases QuotientModP.mk_surjective p q with ⟨x, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    change bwdZ (fwd (QuotientModP.mk p x)) = QuotientModP.mk p x
    dsimp only [fwd]; rw [QuotientModP.liftAddHom_mk]
    change (1 : ZMod p) • QuotientModP.mk p x = QuotientModP.mk p x
    rw [one_smul]
  have hrinv : fwd.comp bwd = LinearMap.id := LinearMap.ext fun z ↦ by
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      change fwd (c • QuotientModP.mk p x) = c ⊗ₜ[ℤ_[p]] x
      rw [fwd.map_smul]
      dsimp only [fwd]; rw [QuotientModP.liftAddHom_mk]
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  let fwdInt : (quotientPrimeRep p ρX).IntertwiningMap (Representation.baseChange (ZMod p) ρX) :=
    { toLinearMap := fwd
      isIntertwining' := fun g ↦ LinearMap.ext fun q ↦ by
        rcases QuotientModP.mk_surjective p q with ⟨x, rfl⟩
        change fwd (quotientPrimeRep p ρX g (QuotientModP.mk p x)) =
          Representation.baseChange (ZMod p) ρX g (fwd (QuotientModP.mk p x))
        rw [quotientPrimeRep_apply_mk]
        dsimp only [fwd]; rw [QuotientModP.liftAddHom_mk, QuotientModP.liftAddHom_mk]
        simp }
  let bwdInt : (Representation.baseChange (ZMod p) ρX).IntertwiningMap (quotientPrimeRep p ρX) :=
    { toLinearMap := bwd
      isIntertwining' := fun g ↦ LinearMap.ext fun z ↦ by
        dsimp only [LinearMap.comp_apply]
        induction z using TensorProduct.inductionOn with
        | tmul c x =>
          rw [Representation.baseChange_apply, LinearMap.baseChange_tmul]
          change c • QuotientModP.mk p (ρX g x) = quotientPrimeRep p ρX g (c • QuotientModP.mk p x)
          rw [map_smul, quotientPrimeRep_apply_mk]
        | add x₁ x₂ hx hy =>
          rw [map_add, map_add, hx, hy, ← map_add ((quotientPrimeRep p ρX) g), ← map_add bwd] }
  exact LinearEquiv.ofLinearMap
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ fwdInt)
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ bwdInt)
    (LinearMap.ext fun z ↦ by
      apply (Representation.baseChange (ZMod p) ρX).asModuleEquiv.injective
      change (fwd.comp bwd) ((Representation.baseChange (ZMod p) ρX).asModuleEquiv z) = _
      rw [hrinv]; rfl)
    (LinearMap.ext fun q ↦ by
      apply (quotientPrimeRep p ρX).asModuleEquiv.injective
      change (bwd.comp fwd) ((quotientPrimeRep p ρX).asModuleEquiv q) = _
      rw [hlinv]; rfl)

/-- $\mathbb{Z}_p[G]$-linear map from `ρX.asModule` to `σY.asModule` (viewed over
$\mathbb{Z}_p[G]$ via reduction mod $p$) induced by an equivariant mod-$p$-semilinear additive map
`f : X →+ Y`. -/
noncomputable def asModuleCompHomLinearMap {p : ℕ} [Fact p.Prime] {G X Y : Type*}
    [Group G] [AddCommGroup X] [Module ℤ_[p] X] [AddCommGroup Y] [Module (ZMod p) Y]
    (ρX : Representation ℤ_[p] G X) (σY : Representation (ZMod p) G Y)
    (f : X →+ Y) (hf_smul : ∀ (r : ℤ_[p]) (x : X), f (r • x) = (PadicInt.toZMod r) • f x)
    (hf_group : ∀ (g : G) (x : X), f (ρX g x) = σY g (f x)) :
    let _ : Module ℤ_[p][G] σY.asModule :=
      Module.compHom σY.asModule (MonoidAlgebra.mapRingHom G PadicInt.toZMod)
    ρX.asModule →ₗ[ℤ_[p][G]] σY.asModule :=
  let πG := MonoidAlgebra.mapRingHom G (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  let _ : Module ℤ_[p][G] σY.asModule := Module.compHom σY.asModule πG
  { toFun := fun x ↦ σY.asModuleEquiv.symm (f (ρX.asModuleEquiv x))
    map_add' := fun x y ↦ by rw [map_add, f.map_add, map_add]
    map_smul' := fun a x ↦ by
      dsimp only [RingHom.id_apply]
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of, hf_group]
        have hπ : πG (MonoidAlgebra.of ℤ_[p] G g) = MonoidAlgebra.of (ZMod p) G g := by
          simp [πG, MonoidAlgebra.of_apply]
        change σY.asModuleEquiv.symm (σY g (f (ρX.asModuleEquiv x))) =
          πG (MonoidAlgebra.of ℤ_[p] G g) • σY.asModuleEquiv.symm (f (ρX.asModuleEquiv x))
        rw [hπ, ← Representation.asModuleEquiv_symm_map_rho σY g (f (ρX.asModuleEquiv x))]
      | add a₁ a₂ ha₁ ha₂ =>
        rw [add_smul, map_add, f.map_add, map_add, ha₁, ha₂]
        change (πG a₁) • σY.asModuleEquiv.symm (f (ρX.asModuleEquiv x)) +
            (πG a₂) • σY.asModuleEquiv.symm (f (ρX.asModuleEquiv x)) =
          (πG (a₁ + a₂)) • σY.asModuleEquiv.symm (f (ρX.asModuleEquiv x))
        rw [map_add, add_smul]
      | smul r a ha =>
        apply σY.asModuleEquiv.injective
        rw [σY.asModuleEquiv.apply_symm_apply]
        change f (ρX.asModuleEquiv ((r • a) • x)) =
          σY.asModuleEquiv (πG (r • a) • σY.asModuleEquiv.symm (f (ρX.asModuleEquiv x)))
        rw [smul_assoc, ρX.asModuleEquiv.map_smul r (a • x), hf_smul]
        have ha' := congrArg σY.asModuleEquiv ha
        rw [σY.asModuleEquiv.apply_symm_apply] at ha'
        have hπr : πG (r • a) = (PadicInt.toZMod r) • πG a := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1; ext g; simp [πG]
        change (PadicInt.toZMod r) • f (ρX.asModuleEquiv (a • x)) =
          σY.asModuleEquiv ((πG (r • a)) • σY.asModuleEquiv.symm (f (ρX.asModuleEquiv x)))
        rw [hπr, smul_assoc, σY.asModuleEquiv.map_smul (PadicInt.toZMod r), ha']
        rfl }

lemma asModuleCompHomLinearMap_apply {p : ℕ} [Fact p.Prime] {G X Y : Type*}
    [Group G] [AddCommGroup X] [Module ℤ_[p] X] [AddCommGroup Y] [Module (ZMod p) Y]
    (ρX : Representation ℤ_[p] G X) (σY : Representation (ZMod p) G Y)
    (f : X →+ Y) (hf_smul : ∀ (r : ℤ_[p]) (x : X), f (r • x) = (PadicInt.toZMod r) • f x)
    (hf_group : ∀ (g : G) (x : X), f (ρX g x) = σY g (f x)) (x : ρX.asModule) :
    σY.asModuleEquiv (asModuleCompHomLinearMap ρX σY f hf_smul hf_group x) =
      f (ρX.asModuleEquiv x) := by
  dsimp only [asModuleCompHomLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  exact σY.asModuleEquiv.apply_symm_apply _

lemma liftsToPadicInt_comp_mulEquiv_iff {p : ℕ} [Fact p.Prime] {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) G₂ V) :
    LiftsToPadicInt p (ρ.comp e.toMonoidHom) ↔ LiftsToPadicInt p ρ := by
  constructor
  · intro h
    rw [liftsToPadicInt_def] at h ⊢
    obtain ⟨W, _, _, _, _, ρW, hIso⟩ := h
    obtain ⟨eV⟩ := (isoRep_def _ _).mp hIso
    refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance,
      ρW.comp e.symm.toMonoidHom, (isoRep_def _ _).mpr ⟨?_⟩⟩
    refine Representation.Equiv.mk eV.toLinearEquiv fun g₂ ↦ LinearMap.ext fun q ↦ ?_
    rcases QuotientModP.mk_surjective p q with ⟨w, rfl⟩
    change eV (quotientPrimeRep p (ρW.comp e.symm.toMonoidHom) g₂ (QuotientModP.mk p w)) =
      ρ g₂ (eV (QuotientModP.mk p w))
    rw [quotientPrimeRep_apply_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have h1 := LinearMap.congr_fun (eV.isIntertwining' (e.symm g₂)) (QuotientModP.mk p w)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, quotientPrimeRep_apply_mk,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply] at h1
    exact h1
  · intro h
    rw [liftsToPadicInt_def] at h ⊢
    obtain ⟨W, _, _, _, _, ρW, hIso⟩ := h
    obtain ⟨eV⟩ := (isoRep_def _ _).mp hIso
    refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance,
      ρW.comp e.toMonoidHom, (isoRep_def _ _).mpr ⟨?_⟩⟩
    refine Representation.Equiv.mk eV.toLinearEquiv fun g₁ ↦ LinearMap.ext fun q ↦ ?_
    rcases QuotientModP.mk_surjective p q with ⟨w, rfl⟩
    change eV (quotientPrimeRep p (ρW.comp e.toMonoidHom) g₁ (QuotientModP.mk p w)) =
      (ρ.comp e.toMonoidHom) g₁ (eV (QuotientModP.mk p w))
    rw [quotientPrimeRep_apply_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have h1 := LinearMap.congr_fun (eV.isIntertwining' (e g₁)) (QuotientModP.mk p w)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, quotientPrimeRep_apply_mk] at h1
    exact h1

end Papers.arxiv_2411_16379
