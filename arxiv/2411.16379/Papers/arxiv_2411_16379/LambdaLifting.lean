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

public import Papers.arxiv_2411_16379.PolynomialStructure
public import Papers.arxiv_2411_16379.PrimeDegNonLift

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duality, Submodule Structure, and Lifting Classification for $\Lambda(p^r)$

Formalizes the dualization lifting argument (Section 4, lines 557--566), the submodule and
quotient structure of $\Lambda(p^r) = V_p(p^r)^*$ (Section 3, line 316), the complete corrected
lifting classification for $\Lambda(p^r)$, and standard-Lean-axiom refutations of the literal
claims in `Proposition \label{noplift}` (`LiftingRepresentations.tex`, line 494) and its dual
companion (`LiftingRepresentations.tex`, line 559).

## Main declarations

- `Papers.arxiv_2411_16379.quotientModPDualEquiv`,
  `Papers.arxiv_2411_16379.quotientPrimeRepDualIso`,
  `Papers.arxiv_2411_16379.isoRep_dual_dual`: compatibility of $W \mapsto W/pW$ and double
  duality with representation duality.
- `Papers.arxiv_2411_16379.liftsModPow_dual_iff`,
  `Papers.arxiv_2411_16379.liftsToPadicInt_dual_iff`,
  `Papers.arxiv_2411_16379.liftsToPadic_dual_iff`: liftability invariance under duality.
- `Papers.arxiv_2411_16379.lambdaSubmodule`,
  `Papers.arxiv_2411_16379.finrank_lambdaSubmodule`,
  `Papers.arxiv_2411_16379.lambdaSubmodule_iso_polyRep_sub_two`,
  `Papers.arxiv_2411_16379.lambdaQuotientFp_iso_polyRepFp_one`: dual submodule/quotient
  structure of $\Lambda(p^r)$.
- `Papers.arxiv_2411_16379.lambdaRepFp_lifting_iff`: complete lifting classification
  $\Lambda(p^r)\text{ lifts} \iff r = 1 \lor (p, r) = (2, 2)$.
- `Papers.arxiv_2411_16379.prop_noplift_literal_false`,
  `Papers.arxiv_2411_16379.prop_lambda_literal_false`: Case-2 refutations of the literal
  `Proposition \label{noplift}` and its $\Lambda(p^r)$ companion.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 3 (`\label{sec:structureV}`,
  line 316) and Section 4 (`\label{noplift}`, lines 494--566).
-/

public section

namespace Papers.arxiv_2411_16379

noncomputable section

section DualLifting

universe uG uV

private lemma quotientModP_mk_smul_of_ringHom {p : ℕ} [Fact p.Prime] {R W : Type*}
    [CommRing R] [AddCommGroup W] [Module R W] (π : R →+* ZMod p)
    (hπ_ker : ∀ r : R, π r = 0 → ∃ q : R, (p : R) * q = r) (r : R) (w : W) :
    QuotientModP.mk p (R := R) (r • w) = π r • QuotientModP.mk p (R := R) w := by
  rw [QuotientModP.mk_smul, QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
  have hzero : π (r - ((π r).val : R)) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨q, hq⟩ := hπ_ker _ hzero
  exact ⟨q • w, by rw [← mul_smul, hq, sub_smul]⟩

private lemma quotientModP_mk_sum {p : ℕ} {R W : Type*} [CommRing R] [AddCommGroup W]
    [Module R W] {ι : Type*} (s : Finset ι) (f : ι → W) :
    QuotientModP.mk p (R := R) (∑ i ∈ s, f i) = ∑ i ∈ s, QuotientModP.mk p (R := R) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, QuotientModP.mk_add, ih]

private def quotientModPDualFwd {p : ℕ} [Fact p.Prime] {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] (π : R →+* ZMod p) :
    QuotientModP p R (Module.Dual R W) →ₗ[ZMod p] Module.Dual (ZMod p) (QuotientModP p R W) :=
  QuotientModP.liftAddHom p
    { toFun := fun φ ↦ QuotientModP.liftAddHom p ((π.toAddMonoidHom).comp φ.toAddMonoidHom)
      map_zero' := by ext1 x; rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩; simp
      map_add' := fun φ₁ φ₂ ↦ by
        ext1 x; rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩; simp }

private lemma quotientModPDualFwd_apply_mk {p : ℕ} [Fact p.Prime] {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] (π : R →+* ZMod p) (φ : Module.Dual R W) (w : W) :
    quotientModPDualFwd π (QuotientModP.mk p (R := R) φ) (QuotientModP.mk p (R := R) w) =
      π (φ w) := by
  dsimp only [quotientModPDualFwd]
  rw [QuotientModP.liftAddHom_mk]
  change QuotientModP.liftAddHom p ((π.toAddMonoidHom).comp φ.toAddMonoidHom)
    (QuotientModP.mk p (R := R) w) = π (φ w)
  rw [QuotientModP.liftAddHom_mk]
  rfl

/-- Identification $(W^*) / p (W^*) \simeq_{\mathbb{F}_p} (W / pW)^*$ for a finite free $R$-module
$W$ with reduction $\pi : R \to \mathbb{Z}/p\mathbb{Z}$ whose kernel is $pR$. -/
def quotientModPDualEquiv {p : ℕ} [Fact p.Prime] {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    (π : R →+* ZMod p) (hπ_ker : ∀ r : R, π r = 0 → ∃ q : R, (p : R) * q = r) :
    QuotientModP p R (Module.Dual R W) ≃ₗ[ZMod p]
      Module.Dual (ZMod p) (QuotientModP p R W) := by
  classical
  let ι := Module.Free.ChooseBasisIndex R W
  let _ : Fintype ι := Fintype.ofFinite ι
  let b : Module.Basis ι R W := Module.Free.chooseBasis R W
  let fwd := quotientModPDualFwd (W := W) π
  let liftFunc : Module.Dual (ZMod p) (QuotientModP p R W) → Module.Dual R W :=
    fun ψ ↦ b.constr R fun i ↦ ((ψ (QuotientModP.mk p (b i))).val : R)
  have hker_constr : ∀ (f : ι → R), (∀ i, π (f i) = 0) →
      b.constr R f ∈ pTimesSubmodule p (R := R) (W := Module.Dual R W) := fun f hf ↦ by
    choose q hq using fun i ↦ hπ_ker (f i) (hf i)
    rw [mem_pTimesSubmodule_iff]
    refine ⟨b.constr R q, b.ext fun i ↦ ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, Module.Basis.constr_basis, b]
    exact hq i
  let bwd : Module.Dual (ZMod p) (QuotientModP p R W) →ₗ[ZMod p]
      QuotientModP p R (Module.Dual R W) :=
    { toFun := fun ψ ↦ QuotientModP.mk p (liftFunc ψ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← QuotientModP.mk_add, QuotientModP.mk_eq_mk_iff]
        have heq : liftFunc (ψ₁ + ψ₂) - (liftFunc ψ₁ + liftFunc ψ₂) = b.constr R fun i ↦
            (((ψ₁ + ψ₂) (QuotientModP.mk p (b i))).val : R) -
              (((ψ₁ (QuotientModP.mk p (b i))).val : R) +
                ((ψ₂ (QuotientModP.mk p (b i))).val : R)) := by
          apply b.ext; intro i
          simp [liftFunc]
        rw [heq]
        refine hker_constr _ fun i ↦ ?_
        simp only [LinearMap.add_apply, map_sub, map_add, map_natCast, ZMod.natCast_zmod_val,
          sub_self]
      map_smul' := fun a ψ ↦ by
        simp only [RingHom.id_apply, QuotientModP.mk_smul, QuotientModP.mk_eq_mk_iff]
        have heq : liftFunc (a • ψ) - (a.val : R) • liftFunc ψ = b.constr R fun i ↦
            (((a • ψ) (QuotientModP.mk p (b i))).val : R) -
              (a.val : R) * ((ψ (QuotientModP.mk p (b i))).val : R) := by
          apply b.ext; intro i
          simp [liftFunc, smul_eq_mul]
        rw [heq]
        refine hker_constr _ fun i ↦ ?_
        simp only [LinearMap.smul_apply, smul_eq_mul, map_sub, map_mul, map_natCast,
          ZMod.natCast_zmod_val, sub_self] }
  have hlinv : ∀ x, bwd (fwd x) = x := fun x ↦ by
    rcases QuotientModP.mk_surjective p x with ⟨φ, rfl⟩
    change QuotientModP.mk p (liftFunc (fwd (QuotientModP.mk p φ))) = QuotientModP.mk p φ
    rw [QuotientModP.mk_eq_mk_iff]
    have hdiff : liftFunc (fwd (QuotientModP.mk p φ)) - φ = b.constr R fun i ↦
        (((fwd (QuotientModP.mk p φ)) (QuotientModP.mk p (b i))).val : R) - φ (b i) := by
      apply b.ext; intro i
      simp [liftFunc]
    rw [hdiff]
    refine hker_constr _ fun i ↦ ?_
    have hval : (fwd (QuotientModP.mk p φ)) (QuotientModP.mk p (b i)) = π (φ (b i)) :=
      quotientModPDualFwd_apply_mk π φ (b i)
    rw [hval, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have hrinv : ∀ ψ, fwd (bwd ψ) = ψ := fun ψ ↦ by
    apply LinearMap.ext; intro q
    rcases QuotientModP.mk_surjective p q with ⟨w, rfl⟩
    change fwd (QuotientModP.mk p (R := R) (liftFunc ψ)) (QuotientModP.mk p (R := R) w) =
      ψ (QuotientModP.mk p (R := R) w)
    rw [quotientModPDualFwd_apply_mk]
    have hw : w = ∑ i : ι, b.repr w i • b i := (b.sum_repr w).symm
    have hmk : QuotientModP.mk p (R := R) w =
        ∑ i : ι, π (b.repr w i) • QuotientModP.mk p (R := R) (b i) := by
      conv_lhs => rw [hw, quotientModP_mk_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact quotientModP_mk_smul_of_ringHom π hπ_ker (b.repr w i) (b i)
    conv_lhs => rw [hw, map_sum]
    conv_rhs => rw [hmk, map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, map_mul, map_smul, smul_eq_mul]
    have hbi : liftFunc ψ (b i) = ((ψ (QuotientModP.mk p (b i))).val : R) := by
      simp [liftFunc, b]
    rw [hbi, map_natCast, ZMod.natCast_zmod_val]
  exact LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hrinv) (LinearMap.ext hlinv)

@[simp]
theorem quotientModPDualEquiv_apply_mk {p : ℕ} [Fact p.Prime] {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    (π : R →+* ZMod p) (hπ_ker : ∀ r : R, π r = 0 → ∃ q : R, (p : R) * q = r)
    (φ : Module.Dual R W) (w : W) :
    quotientModPDualEquiv π hπ_ker (QuotientModP.mk p (R := R) φ) (QuotientModP.mk p (R := R) w) =
      π (φ w) := by
  dsimp only [quotientModPDualEquiv]
  rw [LinearEquiv.coe_ofLinearMap]
  exact quotientModPDualFwd_apply_mk π φ w

/-- Representation isomorphism $(W^*) / p (W^*) \cong (W / pW)^*$ for a finite free $RG$-module
$W$. -/
theorem quotientPrimeRepDualIso {p : ℕ} [Fact p.Prime] {R G W : Type*} [CommRing R]
    [Group G] [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    (π : R →+* ZMod p) (hπ_ker : ∀ r : R, π r = 0 → ∃ q : R, (p : R) * q = r)
    (ρW : Representation R G W) :
    IsoRep (quotientPrimeRep p ρW.dual) (quotientPrimeRep p ρW).dual := by
  rw [isoRep_iff]
  refine ⟨quotientModPDualEquiv π hπ_ker, fun g x ↦ ?_⟩
  rcases QuotientModP.mk_surjective p x with ⟨φ, rfl⟩
  apply LinearMap.ext; intro y
  rcases QuotientModP.mk_surjective p y with ⟨w, rfl⟩
  rw [quotientPrimeRep_apply_mk, quotientModPDualEquiv_apply_mk,
    Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
  change π (φ (ρW g⁻¹ w)) =
    ((quotientPrimeRep p ρW).dual g (quotientModPDualEquiv π hπ_ker (QuotientModP.mk p φ)))
      (QuotientModP.mk p w)
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    quotientPrimeRep_apply_mk, quotientModPDualEquiv_apply_mk]

/-- Reflexive representations are isomorphic to their double dual (`V ≅ V**`). -/
theorem isoRep_dual_dual {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    [Module.IsReflexive k V] (ρ : Representation k G V) :
    IsoRep ρ (ρ.dual).dual := by
  rw [isoRep_iff]
  refine ⟨Module.evalEquiv k V, fun g v ↦ ?_⟩
  ext φ
  simp [Module.Dual.eval_apply, Representation.dual_apply, Module.Dual.transpose_apply]

/-- Liftability to $\mathbb{Z}/p^s\mathbb{Z}$ ($s \ge 1$) is invariant under taking duals. -/
theorem liftsModPow_dual_iff {p s : ℕ} [hp : Fact p.Prime] (hs : 1 ≤ s) {G : Type uG}
    {V : Type uV} [Group G] [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V) :
    LiftsModPow p s ρ.dual ↔ LiftsModPow p s ρ := by
  have hstep : ∀ {U : Type uV} [AddCommGroup U] [Module (ZMod p) U]
      (σ : Representation (ZMod p) G U),
      LiftsModPow p s σ → LiftsModPow p s σ.dual := fun σ hσ ↦ by
    rw [liftsModPow_def] at hσ ⊢
    obtain ⟨W, _, _, hFr, hFn, ρW, hIso⟩ := hσ
    have hpow_gt : 1 < p ^ s := by
      calc 1 < p := hp.out.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ s := Nat.pow_le_pow_right hp.out.pos hs
    have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.out.ne_zero⟩
    have : Fact (1 < p ^ s) := ⟨hpow_gt⟩
    let π := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hs)) (ZMod p)
    have hqIso := quotientPrimeRepDualIso π (fun _ hr ↦ (castHom_zmodPow_eq_zero_iff hs _).mp hr)
      ρW
    exact ⟨Module.Dual (ZMod (p ^ s)) W, inferInstance, inferInstance, inferInstance, inferInstance,
      ρW.dual, hqIso.trans hIso.dual⟩
  refine ⟨fun h ↦ ?_, hstep ρ⟩
  exact (LiftsModPow.congr (isoRep_dual_dual ρ)).mpr (hstep ρ.dual h)

/-- Liftability to $\mathbb{Z}_p$ is invariant under taking duals. -/
theorem liftsToPadicInt_dual_iff {p : ℕ} [Fact p.Prime] {G : Type uG} {V : Type uV} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V) :
    LiftsToPadicInt p ρ.dual ↔ LiftsToPadicInt p ρ := by
  have hker : ∀ r : ℤ_[p], PadicInt.toZMod r = 0 → ∃ q : ℤ_[p], (p : ℤ_[p]) * q = r := by
    intro r hr
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, dvd_def] at hr
    obtain ⟨q, hq⟩ := hr
    exact ⟨q, hq.symm⟩
  have hstep : ∀ {U : Type uV} [AddCommGroup U] [Module (ZMod p) U]
      (σ : Representation (ZMod p) G U),
      LiftsToPadicInt p σ → LiftsToPadicInt p σ.dual := fun σ hσ ↦ by
    rw [liftsToPadicInt_def] at hσ ⊢
    obtain ⟨W, _, _, hFr, hFn, ρW, hIso⟩ := hσ
    have hqIso := quotientPrimeRepDualIso (PadicInt.toZMod : ℤ_[p] →+* ZMod p) hker ρW
    exact ⟨Module.Dual ℤ_[p] W, inferInstance, inferInstance, inferInstance, inferInstance,
      ρW.dual, hqIso.trans hIso.dual⟩
  refine ⟨fun h ↦ ?_, hstep ρ⟩
  exact (LiftsToPadicInt.congr (isoRep_dual_dual ρ)).mpr (hstep ρ.dual h)

/-- Liftability to $\mathbb{Q}_p$ is invariant under taking duals. -/
theorem liftsToPadic_dual_iff {p : ℕ} [Fact p.Prime] {G : Type*} {V : Type*} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V) :
    LiftsToPadic p ρ.dual ↔ LiftsToPadic p ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact liftsToPadic_of_liftsToPadicInt
      ((liftsToPadicInt_dual_iff ρ).mp (liftsToPadicInt_of_liftsToPadic h))
  · exact liftsToPadic_of_liftsToPadicInt
      ((liftsToPadicInt_dual_iff ρ).mpr (liftsToPadicInt_of_liftsToPadic h))

end DualLifting

section LambdaStructure

/-- The $(p - 1)$-dimensional $\mathrm{SL}_2(p^r)$-submodule of $\Lambda(p^r) = V_p(p^r)^*$
annihilating $U = \langle x^p, y^p \rangle$ (`LiftingRepresentations.tex`, line 316). -/
def lambdaSubmodule (p r : ℕ) [Fact p.Prime] :
    Submodule (GaloisField p r) (Module.Dual (GaloisField p r) (PolySpace p r p)) :=
  LinearMap.ker (polyPowSubmodule p r).subtype.dualMap

@[simp]
theorem mem_lambdaSubmodule_iff {p r : ℕ} [Fact p.Prime]
    (φ : Module.Dual (GaloisField p r) (PolySpace p r p)) :
    φ ∈ lambdaSubmodule p r ↔ ∀ u ∈ polyPowSubmodule p r, φ u = 0 := by
  rw [lambdaSubmodule, LinearMap.mem_ker]
  constructor
  · intro hφ u hu
    exact LinearMap.congr_fun hφ ⟨u, hu⟩
  · intro hφ
    ext ⟨u, hu⟩
    exact hφ u hu

/-- `lambdaSubmodule p r` is $\mathrm{SL}_2(p^r)$-stable inside $\Lambda(p^r)$. -/
theorem lambdaSubmodule_le_comap (p r : ℕ) [Fact p.Prime] (g : SL2 p r) :
    lambdaSubmodule p r ≤ (lambdaSubmodule p r).comap (lambdaRep p r g) := by
  intro φ hφ
  rw [Submodule.mem_comap, mem_lambdaSubmodule_iff]
  intro u hu
  rw [lambdaRep_def, Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
  exact (mem_lambdaSubmodule_iff φ).mp hφ _ (polyPowSubmodule_le_comap p r g⁻¹ hu)

private theorem lambdaSubmodule_iso_polyRep_sub_two_gf (p r : ℕ) [hp : Fact p.Prime] :
    IsoRep ((lambdaRep p r).subrepresentation (lambdaSubmodule p r) (lambdaSubmodule_le_comap p r))
      (polyRep p r (p - 2)) := by
  let F := GaloisField p r
  let U := polyPowSubmodule p r
  obtain ⟨e, he⟩ := (isoRep_iff _ _).mp (polyQuotient_iso_polyRep p r)
  let fwd : Module.Dual F (PolySpace p r (p - 2)) →ₗ[F] lambdaSubmodule p r :=
    LinearMap.codRestrict (lambdaSubmodule p r) (e.toLinearMap.comp U.mkQ).dualMap
      fun ψ ↦ (mem_lambdaSubmodule_iff _).mpr fun u hu ↦ by
        simp only [LinearMap.dualMap_apply, LinearMap.comp_apply,
          Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hu, map_zero]
  let toAnn : lambdaSubmodule p r →ₗ[F] U.dualAnnihilator :=
    { toFun := fun φ ↦
      have hmem : φ.1 ∈ U.dualAnnihilator :=
        (Submodule.mem_dualAnnihilator (W := U) φ.1).mpr
          fun u hu ↦ (mem_lambdaSubmodule_iff φ.1).mp φ.2 u hu
      ⟨φ.1, hmem⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let bwd : lambdaSubmodule p r →ₗ[F] Module.Dual F (PolySpace p r (p - 2)) :=
    (e.symm.toLinearMap.dualMap).comp
      ((Submodule.dualQuotEquivDualAnnihilator U).symm.toLinearMap.comp toAnn)
  have hleft : bwd.comp fwd = LinearMap.id := by
    apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro v
    rcases e.surjective v with ⟨q, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ q with ⟨f, rfl⟩
    change (e.symm.toLinearMap.dualMap
        ((Submodule.dualQuotEquivDualAnnihilator U).symm
          ⟨(e.toLinearMap.comp U.mkQ).dualMap ψ, _⟩)) (e (Submodule.Quotient.mk f)) = ψ _
    simp only [LinearMap.dualMap_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk U _ f
  have hright : fwd.comp bwd = LinearMap.id := by
    apply LinearMap.ext; intro φ; apply Subtype.ext; apply LinearMap.ext; intro f
    change (bwd φ) (e (Submodule.Quotient.mk f)) = φ.1 f
    simp only [bwd, LinearMap.comp_apply, LinearMap.dualMap_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact Submodule.dualQuotEquivDualAnnihilator_symm_apply_mk U _ f
  let E : Module.Dual F (PolySpace p r (p - 2)) ≃ₗ[F] lambdaSubmodule p r :=
    LinearEquiv.ofLinearMap fwd bwd hright hleft
  have hIsoDual : IsoRep (polyRep p r (p - 2)).dual
      ((lambdaRep p r).subrepresentation (lambdaSubmodule p r) (lambdaSubmodule_le_comap p r)) := by
    rw [isoRep_iff]
    refine ⟨E, fun g ψ ↦ Subtype.ext <| LinearMap.ext fun f ↦ ?_⟩
    have hq : Submodule.mkQ U (polyRep p r p g⁻¹ f) =
        ((polyRep p r p).quotient U (polyPowSubmodule_le_comap p r)) g⁻¹
          (Submodule.Quotient.mk f) :=
      rfl
    change (fwd ((polyRep p r (p - 2)).dual g ψ)).1 f =
      ((lambdaRep p r g) (fwd ψ).1) f
    simp only [fwd, LinearMap.codRestrict_apply, LinearMap.dualMap_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, lambdaRep_def, Representation.dual_apply,
      Module.Dual.transpose_apply]
    rw [hq, he g⁻¹]
    rfl
  exact ((polyRep_self_dual p r (p - 2) (by have := hp.out.two_le; omega)).trans hIsoDual).symm

/-- Dimension of `lambdaSubmodule p r` over $\mathbb{F}_{p^r}$ is $p - 1$. -/
theorem finrank_lambdaSubmodule (p r : ℕ) [hp : Fact p.Prime] :
    Module.finrank (GaloisField p r) (lambdaSubmodule p r) = p - 1 := by
  obtain ⟨e, _⟩ := (isoRep_iff _ _).mp (lambdaSubmodule_iso_polyRep_sub_two_gf p r)
  rw [e.finrank_eq, finrank_polySpace]
  have := hp.out.two_le
  omega

/-- Restriction of the $(p - 1)$-dimensional submodule `lambdaSubmodule p r` of $\Lambda(p^r)$ to
$\mathbb{F}_p\mathrm{SL}_2(p^r)$ is isomorphic to $V_{p-2}(p^r)$
(`LiftingRepresentations.tex`, line 316). -/
theorem lambdaSubmodule_iso_polyRep_sub_two (p r : ℕ) [Fact p.Prime] :
    IsoRep
      (((lambdaRep p r).subrepresentation (lambdaSubmodule p r)
        (lambdaSubmodule_le_comap p r)).restrictScalars (ZMod p))
      (polyRepFp p r (p - 2)) := by
  obtain ⟨e, he⟩ := (isoRep_iff _ _).mp (lambdaSubmodule_iso_polyRep_sub_two_gf p r)
  refine (isoRep_iff _ _).mpr ⟨e.restrictScalars (ZMod p), fun g x ↦ ?_⟩
  simpa [polyRepFp_apply] using he g x

/-- Restriction of the quotient $\Lambda(p^r) / W$ by the $(p - 1)$-dimensional submodule $W$ to
$\mathbb{F}_p\mathrm{SL}_2(p^r)$ is isomorphic to $V_1(p^r)$ (`LiftingRepresentations.tex`,
line 316). -/
theorem lambdaQuotientFp_iso_polyRepFp_one (p r : ℕ) [hp : Fact p.Prime] :
    IsoRep
      ((lambdaRepFp p r).quotient ((lambdaSubmodule p r).restrictScalars (ZMod p))
        (fun g φ hφ ↦ by
          change lambdaRepFp p r g φ ∈ lambdaSubmodule p r
          rw [lambdaRepFp_apply, ← lambdaRep_def]
          exact lambdaSubmodule_le_comap p r g hφ))
      (polyRepFp p r 1) := by
  let F := GaloisField p r
  let U := polyPowSubmodule p r
  let W := lambdaSubmodule p r
  let WZ := W.restrictScalars (ZMod p)
  let ιDual : Module.Dual F (PolySpace p r p) →ₗ[F] Module.Dual F U := U.subtype.dualMap
  have hsurj : Function.Surjective ιDual :=
    LinearMap.dualMap_surjective_of_injective U.injective_subtype
  let Φq : (Module.Dual F (PolySpace p r p) ⧸ WZ) →ₗ[ZMod p] Module.Dual F U :=
    Submodule.liftQ WZ (ιDual.restrictScalars (ZMod p)) fun φ hφ ↦ hφ
  have hΦ_inj : Function.Injective Φq := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rcases Submodule.Quotient.mk_surjective _ x with ⟨φ, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]
    exact hx
  have hΦ_surj : Function.Surjective Φq := fun ψ ↦ by
    obtain ⟨φ, rfl⟩ := hsurj ψ
    exact ⟨Submodule.Quotient.mk φ, rfl⟩
  let eQuotZ : (Module.Dual F (PolySpace p r p) ⧸ WZ) ≃ₗ[ZMod p] Module.Dual F U :=
    LinearEquiv.ofBijective Φq ⟨hΦ_inj, hΦ_surj⟩
  have h1 : IsoRep
      ((lambdaRepFp p r).quotient WZ (fun g φ hφ ↦ by
        change lambdaRepFp p r g φ ∈ W
        rw [lambdaRepFp_apply, ← lambdaRep_def]
        exact lambdaSubmodule_le_comap p r g hφ))
      (((polyRep p r p).subrepresentation U
        (polyPowSubmodule_le_comap p r)).dual.restrictScalars (ZMod p)) := by
    rw [isoRep_iff]
    refine ⟨eQuotZ, fun g x ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ x with ⟨φ, rfl⟩
    ext ⟨u, hu⟩
    change ιDual (lambdaRepFp p r g φ) ⟨u, hu⟩ =
      ((((polyRep p r p).subrepresentation U (polyPowSubmodule_le_comap p r)).dual.restrictScalars
        (ZMod p)) g (ιDual φ)) ⟨u, hu⟩
    rw [lambdaRepFp_apply, Representation.dual_apply, Module.Dual.transpose_apply,
      LinearMap.dualMap_apply, LinearMap.comp_apply,
      Representation.restrictScalars_apply, Representation.dual_apply,
      Module.Dual.transpose_apply, LinearMap.comp_apply, LinearMap.dualMap_apply]
    rfl
  have : FiniteDimensional F (PolySpace p r p) := Module.Finite.of_basis (polyMonomialBasis p r p)
  have : FiniteDimensional F U := inferInstance
  have h2 := dualRestrictScalarsIso
    ((polyRep p r p).subrepresentation U (polyPowSubmodule_le_comap p r))
  have h3 := (polyPowSubmodule_iso_polyRep_one p r).dual
  have h4 := (polyRepFp_self_dual p r 1 hp.out.one_lt).symm
  exact h1.trans (h2.trans (h3.trans h4))

end LambdaStructure

section LambdaLiftingClassification

/-- As an $\mathbb{F}_p\mathrm{SL}_2(p^r)$-module, $\Lambda(p^r)$ is isomorphic to the
$\mathbb{F}_p$-dual of $V_p(p^r)$. -/
theorem isoRep_lambdaRepFp_polyRepFp_dual (p r : ℕ) [Fact p.Prime] :
    IsoRep (lambdaRepFp p r) (polyRepFp p r p).dual := by
  have : FiniteDimensional (GaloisField p r) (PolySpace p r p) :=
    Module.Finite.of_basis (polyMonomialBasis p r p)
  have hlam : IsoRep (lambdaRepFp p r) ((polyRep p r p).dual.restrictScalars (ZMod p)) :=
    (isoRep_iff _ _).mpr ⟨LinearEquiv.refl (ZMod p) _, fun g φ ↦ by ext v; simp⟩
  have hres : IsoRep ((polyRep p r p).restrictScalars (ZMod p)).dual (polyRepFp p r p).dual :=
    IsoRep.dual ((isoRep_iff _ _).mpr ⟨LinearEquiv.refl (ZMod p) _,
      fun g v ↦ by simp [Representation.restrictScalars_apply, polyRepFp_apply]⟩)
  exact hlam.trans ((dualRestrictScalarsIso (polyRep p r p)).trans hres)

/-- For every prime $p$, $\Lambda(p)$ lifts to $\mathbb{Z}_p\mathrm{SL}_2(p)$. -/
theorem liftsToPadicInt_lambdaRepFp_prime (p : ℕ) [Fact p.Prime] :
    LiftsToPadicInt p (lambdaRepFp p 1) := by
  have : Module.Finite (GaloisField p 1) (PolySpace p 1 p) :=
    Module.Finite.of_basis (polyMonomialBasis p 1 p)
  have : Module.Finite (ZMod p) (PolySpace p 1 p) := Module.Finite.trans (GaloisField p 1) _
  exact (LiftsToPadicInt.congr (isoRep_lambdaRepFp_polyRepFp_dual p 1)).mpr
    ((liftsToPadicInt_dual_iff (polyRepFp p 1 p)).mpr (liftsToPadicInt_polyRepFp_prime p))

/-- For every prime $p$, $\Lambda(p)$ lifts to $\mathbb{Q}_p\mathrm{SL}_2(p)$. -/
theorem liftsToPadic_lambdaRepFp_prime (p : ℕ) [Fact p.Prime] :
    LiftsToPadic p (lambdaRepFp p 1) :=
  liftsToPadic_of_liftsToPadicInt (liftsToPadicInt_lambdaRepFp_prime p)

/-- For every prime $p$ and $s \ge 1$, $\Lambda(p)$ lifts to
$(\mathbb{Z}/p^s\mathbb{Z})\mathrm{SL}_2(p)$. -/
theorem liftsModPow_lambdaRepFp_prime (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s) :
    LiftsModPow p s (lambdaRepFp p 1) :=
  liftsToPadicInt_implies_liftsModPow (liftsToPadicInt_lambdaRepFp_prime p) s hs

/-- For $(p, r) = (2, 2)$, $\Lambda(4)$ lifts to $\mathbb{Z}_2\mathrm{SL}_2(4)$. -/
theorem liftsToPadicInt_lambdaRepFp_two_two :
    LiftsToPadicInt 2 (lambdaRepFp 2 2) := by
  have : Module.Finite (GaloisField 2 2) (PolySpace 2 2 2) :=
    Module.Finite.of_basis (polyMonomialBasis 2 2 2)
  have : Module.Finite (ZMod 2) (PolySpace 2 2 2) := Module.Finite.trans (GaloisField 2 2) _
  exact (LiftsToPadicInt.congr (isoRep_lambdaRepFp_polyRepFp_dual 2 2)).mpr
    ((liftsToPadicInt_dual_iff (polyRepFp 2 2 2)).mpr liftsToPadicInt_polyRepFp_two_two_two)

/-- For $(p, r) = (2, 2)$, $\Lambda(4)$ lifts to $\mathbb{Q}_2\mathrm{SL}_2(4)$. -/
theorem liftsToPadic_lambdaRepFp_two_two :
    LiftsToPadic 2 (lambdaRepFp 2 2) :=
  liftsToPadic_of_liftsToPadicInt liftsToPadicInt_lambdaRepFp_two_two

/-- For $(p, r) = (2, 2)$ and all $s \ge 1$, $\Lambda(4)$ lifts to
$(\mathbb{Z}/2^s\mathbb{Z})\mathrm{SL}_2(4)$. -/
theorem liftsModPow_lambdaRepFp_two_two (s : ℕ) (hs : 1 ≤ s) :
    LiftsModPow 2 s (lambdaRepFp 2 2) :=
  liftsToPadicInt_implies_liftsModPow liftsToPadicInt_lambdaRepFp_two_two s hs

/-- For any prime $p$ and $r \ge 2$ with $(p, r) \ne (2, 2)$, $\Lambda(p^r)$ does not lift to
$\mathbb{Z}/p^2\mathbb{Z}$. -/
theorem not_liftsModPow_two_lambdaRepFp {p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r)
    (h22 : ¬ (p = 2 ∧ r = 2)) :
    ¬ LiftsModPow p 2 (lambdaRepFp p r) := by
  have : Module.Finite (GaloisField p r) (PolySpace p r p) :=
    Module.Finite.of_basis (polyMonomialBasis p r p)
  have : Module.Finite (ZMod p) (PolySpace p r p) := Module.Finite.trans (GaloisField p r) _
  intro hLift
  rw [LiftsModPow.congr (isoRep_lambdaRepFp_polyRepFp_dual p r),
    liftsModPow_dual_iff (by decide : 1 ≤ 2)] at hLift
  exact not_liftsModPow_two_polyRepFp_prime_deg hr h22 hLift

/-- For any prime $p$, $r \ge 2$ with $(p, r) \ne (2, 2)$, and $s \ge 2$, $\Lambda(p^r)$ does not
lift to $\mathbb{Z}/p^s\mathbb{Z}$. -/
theorem not_liftsModPow_lambdaRepFp {p r s : ℕ} [Fact p.Prime] (hr : 2 ≤ r) (hs : 2 ≤ s)
    (h22 : ¬ (p = 2 ∧ r = 2)) :
    ¬ LiftsModPow p s (lambdaRepFp p r) := fun h ↦
  not_liftsModPow_two_lambdaRepFp hr h22 (liftsModPow_two_of_liftsModPow hs h)

/-- For any prime $p$ and $r \ge 2$ with $(p, r) \ne (2, 2)$, $\Lambda(p^r)$ does not lift to
$\mathbb{Z}_p$ or $\mathbb{Q}_p$. -/
theorem not_liftsToPadic_lambdaRepFp {p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r)
    (h22 : ¬ (p = 2 ∧ r = 2)) :
    ¬ LiftsToPadicInt p (lambdaRepFp p r) ∧ ¬ LiftsToPadic p (lambdaRepFp p r) :=
  ⟨fun h ↦ not_liftsModPow_two_lambdaRepFp hr h22
      (liftsToPadicInt_implies_liftsModPow h 2 (by decide)),
   fun h ↦ not_liftsModPow_two_lambdaRepFp hr h22
      (liftsToPadicInt_implies_liftsModPow (liftsToPadicInt_of_liftsToPadic h) 2 (by decide))⟩

/-- Complete lifting classification for $\Lambda(p^r)$ ($r \ge 1$, $s \ge 2$), correcting
`LiftingRepresentations.tex` (line 559): $\Lambda(p^r)$ lifts to $\mathbb{Z}/p^s\mathbb{Z}$,
$\mathbb{Z}_p$, or $\mathbb{Q}_p$ if and only if $r = 1$ or $(p, r) = (2, 2)$. -/
theorem lambdaRepFp_lifting_iff {p r s : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hs : 2 ≤ s) :
    (LiftsModPow p s (lambdaRepFp p r) ↔ r = 1 ∨ (p = 2 ∧ r = 2)) ∧
      (LiftsToPadicInt p (lambdaRepFp p r) ↔ r = 1 ∨ (p = 2 ∧ r = 2)) ∧
      (LiftsToPadic p (lambdaRepFp p r) ↔ r = 1 ∨ (p = 2 ∧ r = 2)) := by
  refine ⟨⟨fun hLift ↦ ?_, ?_⟩, ⟨fun hLift ↦ ?_, ?_⟩, ⟨fun hLift ↦ ?_, ?_⟩⟩
  · by_contra hbad
    have hnot : r ≠ 1 ∧ ¬ (p = 2 ∧ r = 2) := not_or.mp hbad
    exact not_liftsModPow_lambdaRepFp (by omega) hs hnot.2 hLift
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact liftsModPow_lambdaRepFp_prime p s (by omega)
    · exact liftsModPow_lambdaRepFp_two_two s (by omega)
  · by_contra hbad
    have hnot : r ≠ 1 ∧ ¬ (p = 2 ∧ r = 2) := not_or.mp hbad
    exact (not_liftsToPadic_lambdaRepFp (by omega) hnot.2).1 hLift
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact liftsToPadicInt_lambdaRepFp_prime p
    · exact liftsToPadicInt_lambdaRepFp_two_two
  · by_contra hbad
    have hnot : r ≠ 1 ∧ ¬ (p = 2 ∧ r = 2) := not_or.mp hbad
    exact (not_liftsToPadic_lambdaRepFp (by omega) hnot.2).2 hLift
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact liftsToPadic_lambdaRepFp_prime p
    · exact liftsToPadic_lambdaRepFp_two_two

/-- **Case-2 Refutation of `Proposition \label{noplift}`** (`LiftingRepresentations.tex`,
line 494): the literal claim that $V_p(p^r)$ lifts to $\mathbb{Z}/p^2\mathbb{Z}$ if and only if
$p^r = 2$ is false under all standing hypotheses (e.g. $p = 3, r = 1$, and likewise $(p, r) =
(2, 2)$). -/
theorem prop_noplift_literal_false :
    ¬ (∀ (p r : ℕ) [Fact p.Prime], 1 ≤ r →
        (LiftsModPow p 2 (polyRepFp p r p) ↔ p ^ r = 2)) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 := (h 3 1 (by decide)).mp (liftsModPow_polyRepFp_prime 3 2 (by decide))
  norm_num at h3

/-- **Case-2 Refutation of the $\Lambda(p^r)$ Proposition** (`LiftingRepresentations.tex`,
line 559): the literal claim that $\Lambda(p^r)$ lifts to $\mathbb{Z}/p^2\mathbb{Z}$ if and only if
$p^r = 2$ is false under all standing hypotheses (e.g. $p = 3, r = 1$, and likewise $(p, r) =
(2, 2)$). -/
theorem prop_lambda_literal_false :
    ¬ (∀ (p r : ℕ) [Fact p.Prime], 1 ≤ r →
        (LiftsModPow p 2 (lambdaRepFp p r) ↔ p ^ r = 2)) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 := (h 3 1 (by decide)).mp (liftsModPow_lambdaRepFp_prime 3 2 (by decide))
  norm_num at h3

end LambdaLiftingClassification

end

end Papers.arxiv_2411_16379
