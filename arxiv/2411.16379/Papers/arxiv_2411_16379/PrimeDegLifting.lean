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

public import Papers.arxiv_2411_16379.HarderAndSteinberg

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Positive Lifting Results for $V_p(p)$ and $V_2(4)$

Proves two positive lifting results refuting the negative exclusion in `Proposition \label{noplift}`
of Parker--van Beek (`arXiv:2411.16379`, line 494):

1. For **every** prime $p$ (including all odd primes $p \ge 3$), $V_p(p)$ lifts to $\mathbb{Z}_p
   \mathrm{SL}_2(p)$, $\mathbb{Q}_p \mathrm{SL}_2(p)$, and $(\mathbb{Z}/p^s\mathbb{Z})
   \mathrm{SL}_2(p)$ for all $s \ge 1$. Over the Borel subgroup $B$, $V_p(p)|_B$ splits as
   $(\det_{11} \otimes V_{p-1}(p))|_B \oplus L_1$ via $(f, r) \mapsto x f + r (y^p - x^{p-1} y)$.
2. For $(p, r) = (2, 2)$, $V_2(4)$ lifts to $\mathbb{Z}_2 \mathrm{SL}_2(4)$, $\mathbb{Q}_2
   \mathrm{SL}_2(4)$, and $(\mathbb{Z}/2^s\mathbb{Z}) \mathrm{SL}_2(4)$ for all $s \ge 1$,
   constructed explicitly over the Borel subgroup $B(\mathbb{F}_4)$ via rank-$3$ matrices over the
   Eisenstein $2$-adic integers $\mathbb{Z}_2[\omega]$ ($\omega^2 + \omega + 1 = 0$).

## Main declarations

- `Papers.arxiv_2411_16379.liftsToPadicInt_polyRepFp_prime`,
  `Papers.arxiv_2411_16379.liftsToPadic_polyRepFp_prime`,
  `Papers.arxiv_2411_16379.liftsModPow_polyRepFp_prime`: $V_p(p)$ lifts for every prime $p$.
- `Papers.arxiv_2411_16379.liftsToPadicInt_polyRepFp_two_two_two`,
  `Papers.arxiv_2411_16379.liftsToPadic_polyRepFp_two_two_two`,
  `Papers.arxiv_2411_16379.liftsModPow_polyRepFp_two_two_two`: $V_2(4)$ lifts to $\mathbb{Z}_2$,
  $\mathbb{Q}_2$, and $\mathbb{Z}/2^s\mathbb{Z}$.

## Source correspondence

- Counterexamples to `Proposition \label{noplift}` (`LiftingRepresentations.tex`, lines
  494--555) and `Theorem \label{MT}` (`LiftingRepresentations.tex`, lines 207--214).
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix MvPolynomial

section PrimeDegPrimeField

private noncomputable def borelUnitAPrime {p : ℕ} [Fact p.Prime] (g : borelSL p 1) : (ZMod p)ˣ :=
  let eF := GaloisField.equivZmodP p
  have hb : g.1.1 0 1 = 0 := (mem_borelSL_iff g.1).mp g.2
  have hdet : g.1.1 0 0 * g.1.1 1 1 = 1 := by
    have hd := g.1.2; rw [Matrix.det_fin_two, hb, zero_mul, sub_zero] at hd; exact hd
  { val := eF (g.1.1 0 0)
    inv := eF (g.1.1 1 1)
    val_inv := by rw [← map_mul, hdet, map_one]
    inv_val := by rw [← map_mul, mul_comm, hdet, map_one] }

private noncomputable def borelCharAPrime (p : ℕ) [Fact p.Prime] : borelSL p 1 →* (ZMod p)ˣ where
  toFun := borelUnitAPrime
  map_one' := Units.ext (by simp [borelUnitAPrime])
  map_mul' g₁ g₂ := Units.ext <| by
    have hb₁ : g₁.1.1 0 1 = 0 := (mem_borelSL_iff g₁.1).mp g₁.2
    change GaloisField.equivZmodP p ((g₁.1 * g₂.1).1 0 0) =
      GaloisField.equivZmodP p (g₁.1.1 0 0) * GaloisField.equivZmodP p (g₂.1.1 0 0)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hb₁, zero_mul,
      add_zero, map_mul]

private noncomputable def borelCharDPrime (p : ℕ) [Fact p.Prime] : borelSL p 1 →* (ZMod p)ˣ where
  toFun g := (borelCharAPrime p g)⁻¹
  map_one' := by simp
  map_mul' g₁ g₂ := by rw [map_mul, mul_inv, mul_comm]

private lemma borelCharDPrime_coe {p : ℕ} [Fact p.Prime] (g : borelSL p 1) :
    ((borelCharDPrime p g : (ZMod p)ˣ) : ZMod p) = GaloisField.equivZmodP p (g.1.1 1 1) :=
  rfl

private lemma borelCharAPrime_coe {p : ℕ} [Fact p.Prime] (g : borelSL p 1) :
    ((borelCharAPrime p g : (ZMod p)ˣ) : ZMod p) = GaloisField.equivZmodP p (g.1.1 0 0) :=
  rfl

/-- The $1$-dimensional character representation $g \mapsto (g_{0,0}) \cdot (-)$ of `borelSL p 1` on
$\mathbb{F}_p$. -/
noncomputable def borelLineRep (p : ℕ) [Fact p.Prime] :
    Representation (ZMod p) (borelSL p 1) (ZMod p) where
  toFun g := LinearMap.mulLeft (ZMod p) (borelCharAPrime p g).1
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' g₁ g₂ := LinearMap.ext fun _ ↦ by simp [map_mul]

@[simp]
theorem borelLineRep_apply (p : ℕ) [Fact p.Prime] (g : borelSL p 1) (x : ZMod p) :
    borelLineRep p g x = GaloisField.equivZmodP p (g.1.1 0 0) * x := by
  simp only [borelLineRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mulLeft_apply]
  exact congrArg (· * x) (borelCharAPrime_coe g)

private lemma liftsToPadicInt_borelLineRep (p : ℕ) [Fact p.Prime] :
    LiftsToPadicInt p (borelLineRep p) := by
  let ρW : Representation ℤ_[p] (borelSL p 1) ℤ_[p] :=
    { toFun := fun g ↦
        LinearMap.mulLeft ℤ_[p] (zmodTeichmuller p (borelCharAPrime p g) : ℤ_[p]ˣ).1
      map_one' := LinearMap.ext fun _ ↦ by simp
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun _ ↦ by simp [map_mul] }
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
    dsimp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [QuotientModP.liftAddHom_mk]
    change QuotientModP.mk p ((PadicInt.toZMod r).val : ℤ_[p]) = QuotientModP.mk p r
    rw [QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
    have hker : (PadicInt.toZMod r).val - r ∈
        RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      dvd_def] at hker
    obtain ⟨q, hq⟩ := hker; exact ⟨q, by simpa [smul_eq_mul] using hq.symm⟩
  have hrinv : ∀ y, fwd (bwd y) = y := fun y ↦ by
    dsimp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [QuotientModP.liftAddHom_mk]
    simp
  let e : QuotientModP p ℤ_[p] ℤ_[p] ≃ₗ[ZMod p] ZMod p :=
    LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hrinv) (LinearMap.ext hlinv)
  rw [liftsToPadicInt_def]
  refine ⟨ℤ_[p], inferInstance, inferInstance, inferInstance, inferInstance, ρW,
    (isoRep_iff _ _).mpr ⟨e, fun g x ↦ ?_⟩⟩
  rcases QuotientModP.mk_surjective p x with ⟨r, rfl⟩
  rw [quotientPrimeRep_apply_mk]
  change fwd (QuotientModP.mk p (ρW g r)) =
    (borelCharAPrime p g).1 * fwd (QuotientModP.mk p r)
  dsimp only [fwd, ρW]
  rw [QuotientModP.liftAddHom_mk, QuotientModP.liftAddHom_mk]
  change PadicInt.toZMod ((zmodTeichmuller p (borelCharAPrime p g) : ℤ_[p]ˣ).1 * r) = _
  rw [map_mul, padicInt_toZMod_zmodTeichmuller]
  rfl

/-- The Borel-twisted Steinberg representation $(\det_{1,1}) \otimes V_{p-1}(p)|_B$ of
`borelSL p 1`. -/
noncomputable def borelSteinbergTwistRep (p : ℕ) [Fact p.Prime] :
    Representation (ZMod p) (borelSL p 1) (PolySpace p 1 (p - 1)) where
  toFun g := (borelCharDPrime p g).1 • ((polyRepFp p 1 (p - 1)).comp (borelSL p 1).subtype g)
  map_one' := by ext v; simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro v
    simp only [map_mul, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.map_smul_of_tower, smul_smul, Units.val_mul]

@[simp]
theorem borelSteinbergTwistRep_apply (p : ℕ) [Fact p.Prime] (g : borelSL p 1)
    (v : PolySpace p 1 (p - 1)) :
    borelSteinbergTwistRep p g v =
      GaloisField.equivZmodP p (g.1.1 1 1) • polyRepFp p 1 (p - 1) g.1 v := by
  simp only [borelSteinbergTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
    MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply]
  rw [borelCharDPrime_coe]

private lemma liftsToPadicInt_borelSteinbergTwistRep (p : ℕ) [Fact p.Prime] :
    LiftsToPadicInt p (borelSteinbergTwistRep p) := by
  have hS := liftsToPadicInt_polyRepFp_steinberg p
  rw [liftsToPadicInt_def] at hS ⊢
  obtain ⟨W, _, _, hFr, hFn, ρW, hIso⟩ := hS
  obtain ⟨e, he⟩ := (isoRep_iff _ _).mp hIso
  let ρW_twist : Representation ℤ_[p] (borelSL p 1) W :=
    { toFun := fun g ↦ ((zmodTeichmuller p (borelCharDPrime p g) : ℤ_[p]ˣ).1) • (ρW g.1)
      map_one' := by ext w; simp
      map_mul' := fun g₁ g₂ ↦ by
        apply LinearMap.ext; intro w
        simp only [Subgroup.coe_mul, map_mul, LinearMap.smul_apply, mul_apply_eq_comp,
          LinearMap.map_smul_of_tower, smul_smul, Units.val_mul] }
  refine ⟨W, inferInstance, inferInstance, hFr, hFn, ρW_twist,
    (isoRep_iff _ _).mpr ⟨e, fun g x ↦ ?_⟩⟩
  rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
  rw [quotientPrimeRep_apply_mk]
  have hmk_smul : ∀ (r : ℤ_[p]) (y : W),
      QuotientModP.mk p (r • y) = PadicInt.toZMod r • QuotientModP.mk p y := fun r y ↦ by
    rw [QuotientModP.mk_smul, QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
    have hker : r - ((PadicInt.toZMod r).val : ℤ_[p]) ∈
        RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      dvd_def] at hker
    obtain ⟨q, hq⟩ := hker
    exact ⟨q • y, by rw [← mul_smul, ← hq, sub_smul]⟩
  change e (QuotientModP.mk p
      (((zmodTeichmuller p (borelCharDPrime p g) : ℤ_[p]ˣ).1) • (ρW g.1 w))) = _
  rw [hmk_smul, padicInt_toZMod_zmodTeichmuller, map_smul, ← quotientPrimeRep_apply_mk, he g.1]
  rfl

/-- Over the Borel subgroup $B \le \mathrm{SL}_2(p)$, the representation $V_p(p)|_B$ splits as a
direct sum $((\det_{1,1}) \otimes V_{p-1}(p)|_B) \oplus L_1$. -/
theorem polyRepFp_prime_res_borel_iso (p : ℕ) [hp : Fact p.Prime] :
    IsoRep ((polyRepFp p 1 p).comp (borelSL p 1).subtype)
      ((borelSteinbergTwistRep p).prod (borelLineRep p)) := by
  let B := borelSL p 1
  let F := GaloisField p 1
  let eF := GaloisField.equivZmodP p
  have hp2 : 2 ≤ p := hp.out.two_le
  let qPoly : MvPolynomial (Fin 2) F := X 1 ^ p - X 0 ^ (p - 1) * X 1
  have hqPoly_hom : qPoly.IsHomogeneous p := by
    have h1 : (X 1 ^ p : MvPolynomial (Fin 2) F).IsHomogeneous p := by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X F 1).pow p
    have h2 : (X 0 ^ (p - 1) * X 1 : MvPolynomial (Fin 2) F).IsHomogeneous p := by
      have ha : (X 0 ^ (p - 1) : MvPolynomial (Fin 2) F).IsHomogeneous (p - 1) := by
        simpa only [one_mul] using (MvPolynomial.isHomogeneous_X F 0).pow (p - 1)
      have hb : (X 1 : MvPolynomial (Fin 2) F).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X F 1
      simpa only [Nat.sub_add_cancel hp.out.pos] using ha.mul hb
    exact h1.sub h2
  let Φ₀ : PolySpace p 1 (p - 1) × ZMod p →ₗ[ZMod p] PolySpace p 1 p :=
    { toFun := fun fr ↦ ⟨X 0 * fr.1.1 + algebraMap (ZMod p) F fr.2 • qPoly, by
        have hx0 : (X 0 * fr.1.1).IsHomogeneous p := by
          simpa only [show 1 + (p - 1) = p by omega] using
            (MvPolynomial.isHomogeneous_X F 0).mul fr.1.2
        have hq' : (algebraMap (ZMod p) F fr.2 • qPoly).IsHomogeneous p := by
          rw [MvPolynomial.smul_eq_C_mul]
          simpa only [zero_add] using
            (MvPolynomial.isHomogeneous_C (Fin 2) (algebraMap (ZMod p) F fr.2)).mul hqPoly_hom
        exact hx0.add hq'⟩
      map_add' := fun a b ↦ by
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, add_smul, mul_add]
        ring
      map_smul' := fun c a ↦ by
        apply Subtype.ext
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
          ← algebraMap_smul F c, smul_eq_mul, map_mul, MvPolynomial.smul_eq_C_mul]
        ring }
  have hinj : Function.Injective Φ₀ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, r⟩ hfr
    have hq_eval : MvPolynomial.eval ![0, 1] qPoly = 1 := by
      simp [qPoly, zero_pow (by omega : p - 1 ≠ 0)]
    have hval := congrArg (fun u : PolySpace p 1 p ↦ MvPolynomial.eval ![0, 1] u.1) hfr
    simp only [Φ₀, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul, MvPolynomial.eval_X,
      Matrix.cons_val_zero, zero_mul, zero_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_C,
      hq_eval, mul_one, Submodule.coe_zero, map_zero] at hval
    have hr0 : r = 0 := (algebraMap (ZMod p) F).injective (by simpa using hval)
    subst hr0
    have hf0 : X 0 * f.1 = 0 := by
      have h1 := congrArg Subtype.val hfr
      simpa [Φ₀] using h1
    have hf1 : f.1 = 0 := (mul_eq_zero.mp hf0).resolve_left (MvPolynomial.X_ne_zero 0)
    exact Prod.ext (Subtype.ext hf1) rfl
  have : Module.Finite (ZMod p) (PolySpace p 1 (p - 1)) :=
    Module.Finite.of_basis (polySpaceZModBasis p 1 (p - 1) le_rfl)
  have : Module.Finite (ZMod p) (PolySpace p 1 p) :=
    Module.Finite.of_basis (polySpaceZModBasis p 1 p le_rfl)
  have hfin : Module.finrank (ZMod p) (PolySpace p 1 (p - 1) × ZMod p) =
      Module.finrank (ZMod p) (PolySpace p 1 p) := by
    rw [Module.finrank_prod, finrank_zmod_polySpace p 1 (p - 1) le_rfl,
      finrank_zmod_polySpace p 1 p le_rfl, Module.finrank_self]
    omega
  let E : (PolySpace p 1 (p - 1) × ZMod p) ≃ₗ[ZMod p] PolySpace p 1 p :=
    LinearEquiv.ofBijective Φ₀
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  have heq : ∀ (g : B) (fr : PolySpace p 1 (p - 1) × ZMod p),
      E (((borelSteinbergTwistRep p).prod (borelLineRep p)) g fr) =
        ((polyRepFp p 1 p).comp B.subtype) g (E fr) := by
    intro g ⟨f, r⟩
    have hb : g.1.1 0 1 = 0 := (mem_borelSL_iff g.1).mp g.2
    have hdet : g.1.1 0 0 * g.1.1 1 1 = 1 := by
      have hd := g.1.2; rw [Matrix.det_fin_two, hb, zero_mul, sub_zero] at hd; exact hd
    have hinv : (g.1⁻¹).1 = !![g.1.1 1 1, 0; -g.1.1 1 0, g.1.1 0 0] := by
      have h0 : (g.1⁻¹).1 = !![g.1.1 1 1, -g.1.1 0 1; -g.1.1 1 0, g.1.1 0 0] := by
        rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
      rw [h0, hb, neg_zero]
    have hX0 : polyAlgHom p 1 g.1 (X 0) = g.1.1 1 1 • (X 0 : MvPolynomial (Fin 2) F) := by
      rw [polyAlgHom_X_zero, hinv]; simp
    have hX1 : polyAlgHom p 1 g.1 (X 1) =
        (-g.1.1 1 0) • (X 0 : MvPolynomial (Fin 2) F) + g.1.1 0 0 • X 1 := by
      rw [polyAlgHom_X_one, hinv]; simp
    have hpow_id : ∀ z : F, z ^ p = z := fun z ↦ by
      have hz : algebraMap (ZMod p) F (eF z) = z := eF.injective (eF.commutes (eF z))
      rw [← hz, ← map_pow, ZMod.pow_card]
    have hpow_neg : ∀ z : F, (-z) ^ p = -z := fun z ↦ hpow_id (-z)
    let _ : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = p := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p 1 one_ne_zero, pow_one]
    have hd_pow : (g.1.1 1 1) ^ (p - 1) = 1 := by
      have hd_ne : g.1.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
      have hexp : Fintype.card F - 1 = p - 1 := by rw [hcard]
      rw [← hexp]
      exact FiniteField.pow_card_sub_one_eq_one (g.1.1 1 1) hd_ne
    have hq_act : polyAlgHom p 1 g.1 qPoly = g.1.1 0 0 • qPoly := by
      dsimp only [qPoly]
      rw [map_sub, map_pow, map_mul, map_pow, hX0, hX1]
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
        MvPolynomial.smul_eq_C_mul, add_pow_char, mul_pow, mul_pow, mul_pow, ← MvPolynomial.C_pow,
        ← MvPolynomial.C_pow, ← MvPolynomial.C_pow, hpow_neg, hpow_id, hd_pow, MvPolynomial.C_1,
        one_mul]
      have hX0p : (X 0 : MvPolynomial (Fin 2) F) ^ (p - 1) * X 0 = X 0 ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
      have hstep :
          ((MvPolynomial.C (-g.1.1 1 0) : MvPolynomial (Fin 2) F) * X 0 ^ p +
              MvPolynomial.C (g.1.1 0 0) * X 1 ^ p) -
            X 0 ^ (p - 1) *
              (MvPolynomial.C (-g.1.1 1 0) * X 0 + MvPolynomial.C (g.1.1 0 0) * X 1) =
          MvPolynomial.C (-g.1.1 1 0) * (X 0 ^ p - X 0 ^ (p - 1) * X 0) +
            MvPolynomial.C (g.1.1 0 0) * (X 1 ^ p - X 0 ^ (p - 1) * X 1) := by ring
      rw [hstep, hX0p, sub_self, mul_zero, zero_add]
    apply Subtype.ext
    change (E (((borelSteinbergTwistRep p).prod (borelLineRep p)) g (f, r))).1 =
      (polyRepFp p 1 p g.1 (E (f, r))).1
    rw [polyRepFp_apply, polyRep_apply_val]
    have heF_a : algebraMap (ZMod p) F (borelCharAPrime p g).1 = g.1.1 0 0 := by
      rw [borelCharAPrime_coe]; exact eF.injective (eF.commutes _)
    have heF_d : algebraMap (ZMod p) F (borelCharDPrime p g).1 = g.1.1 1 1 := by
      rw [borelCharDPrime_coe]; exact eF.injective (eF.commutes _)
    have hprod_f : (((borelSteinbergTwistRep p).prod (borelLineRep p)) g (f, r)).1 =
        (borelCharDPrime p g).1 • polyRepFp p 1 (p - 1) g.1 f := rfl
    have hprod_r : (((borelSteinbergTwistRep p).prod (borelLineRep p)) g (f, r)).2 =
        (borelCharAPrime p g).1 * r := rfl
    change X 0 * ((((borelSteinbergTwistRep p).prod (borelLineRep p)) g (f, r)).1).1 +
        algebraMap (ZMod p) F
          ((((borelSteinbergTwistRep p).prod (borelLineRep p)) g (f, r)).2) • qPoly =
      polyAlgHom p 1 g.1 (X 0 * f.1 + algebraMap (ZMod p) F r • qPoly)
    rw [hprod_f, hprod_r, Submodule.coe_smul_of_tower, ← algebraMap_smul F, heF_d,
      polyRepFp_apply, polyRep_apply_val, map_add, map_mul (polyAlgHom p 1 g.1),
      AlgHom.map_smul_of_tower, hX0, hq_act, map_mul (algebraMap (ZMod p) F), heF_a, ← mul_smul]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring
  exact (isoRep_iff _ _).mpr ⟨E.symm, fun g x ↦ by
    apply E.injective
    have h := (heq g (E.symm x)).symm
    simp only [LinearEquiv.apply_symm_apply] at h ⊢
    exact h⟩

/-- For **every** prime $p$, $V_p(p)$ lifts to $\mathbb{Z}_p \mathrm{SL}_2(p)$. -/
theorem liftsToPadicInt_polyRepFp_prime (p : ℕ) [hp : Fact p.Prime] :
    LiftsToPadicInt p (polyRepFp p 1 p) := by
  let B := borelSL p 1
  have hB_lifts : LiftsToPadicInt p ((polyRepFp p 1 p).comp B.subtype) :=
    (LiftsToPadicInt.congr (polyRepFp_prime_res_borel_iso p)).mpr
      (liftsToPadicInt_repProd (liftsToPadicInt_borelSteinbergTwistRep p)
        (liftsToPadicInt_borelLineRep p))
  have hNB : Subgroup.normalizer (unipotentSylow p 1 le_rfl : Set (SL2 p 1)) = B := by
    change Subgroup.normalizer
      ((unipotentSylow p 1 le_rfl : Subgroup (SL2 p 1)) : Set (SL2 p 1)) = B
    rw [unipotentSylow_coe, normalizer_unipotentSubgroup]
  let eNB : Subgroup.normalizer (unipotentSylow p 1 le_rfl : Set (SL2 p 1)) ≃* B :=
    MulEquiv.subgroupCongr hNB
  have hN_lifts : LiftsToPadicInt p
      ((polyRepFp p 1 p).comp
        (Subgroup.normalizer (unipotentSylow p 1 le_rfl : Set (SL2 p 1))).subtype) := by
    rw [liftsToPadicInt_def] at hB_lifts ⊢
    obtain ⟨W', _, _, _, _, ρW', hIso⟩ := hB_lifts
    refine ⟨W', inferInstance, inferInstance, inferInstance, inferInstance,
      ρW'.comp eNB.toMonoidHom, ?_⟩
    obtain ⟨e⟩ := (isoRep_def _ _).mp hIso
    rw [isoRep_def]
    refine ⟨Representation.Equiv.mk e.toLinearEquiv fun g ↦ LinearMap.ext fun x ↦ ?_⟩
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    change e (quotientPrimeRep p (ρW'.comp eNB.toMonoidHom) g (QuotientModP.mk p w)) =
      ((polyRepFp p 1 p).comp _ ) g (e (QuotientModP.mk p w))
    rw [quotientPrimeRep_apply_mk]
    simpa [quotientPrimeRep_apply_mk, eNB] using
      LinearMap.congr_fun (e.isIntertwining' (eNB g)) (QuotientModP.mk p w)
  exact (liftsToPadicInt_iff_res_normalizer_of_ti_sylow (unipotentSylow p 1 le_rfl)
    (unipotentSylow_ti p 1 le_rfl) (polyRepFp p 1 p)).mpr hN_lifts

/-- For **every** prime $p$, $V_p(p)$ lifts to $\mathbb{Q}_p \mathrm{SL}_2(p)$. -/
theorem liftsToPadic_polyRepFp_prime (p : ℕ) [Fact p.Prime] :
    LiftsToPadic p (polyRepFp p 1 p) :=
  liftsToPadic_of_liftsToPadicInt (liftsToPadicInt_polyRepFp_prime p)

/-- For **every** prime $p$ and $s \ge 1$, $V_p(p)$ lifts to
$(\mathbb{Z}/p^s\mathbb{Z}) \mathrm{SL}_2(p)$. -/
theorem liftsModPow_polyRepFp_prime (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s) :
    LiftsModPow p s (polyRepFp p 1 p) :=
  liftsToPadicInt_implies_liftsModPow (liftsToPadicInt_polyRepFp_prime p) s hs

end PrimeDegPrimeField

section PrimeDegCharTwoFour

private structure EisensteinZ2 where
  fst : ℤ_[2]
  snd : ℤ_[2]

private lemma EisensteinZ2.ext {x y : EisensteinZ2} (h1 : x.1 = y.1) (h2 : x.2 = y.2) :
    x = y := by
  cases x; cases y; simp_all

private noncomputable instance : AddCommGroup EisensteinZ2 where
  add x y := ⟨x.1 + y.1, x.2 + y.2⟩
  add_assoc x y z := EisensteinZ2.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
  zero := ⟨0, 0⟩
  zero_add x := EisensteinZ2.ext (zero_add x.1) (zero_add x.2)
  add_zero x := EisensteinZ2.ext (add_zero x.1) (add_zero x.2)
  nsmul n x := ⟨n • x.1, n • x.2⟩
  nsmul_zero x := EisensteinZ2.ext (zero_nsmul x.1) (zero_nsmul x.2)
  nsmul_succ n x := EisensteinZ2.ext (succ_nsmul x.1 n) (succ_nsmul x.2 n)
  neg x := ⟨-x.1, -x.2⟩
  sub x y := ⟨x.1 - y.1, x.2 - y.2⟩
  sub_eq_add_neg x y := EisensteinZ2.ext (sub_eq_add_neg x.1 y.1) (sub_eq_add_neg x.2 y.2)
  zsmul n x := ⟨n • x.1, n • x.2⟩
  zsmul_zero' x := EisensteinZ2.ext (zero_zsmul x.1) (zero_zsmul x.2)
  zsmul_succ' n x := EisensteinZ2.ext
    (by change ((n + 1 : ℕ) : ℤ) • x.1 = (n : ℤ) • x.1 + x.1
        rw [Nat.cast_succ, add_zsmul, one_zsmul])
    (by change ((n + 1 : ℕ) : ℤ) • x.2 = (n : ℤ) • x.2 + x.2
        rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := EisensteinZ2.ext
    (by change Int.negSucc n • x.1 = -(((n.succ : ℕ) : ℤ) • x.1)
        rw [negSucc_zsmul, natCast_zsmul])
    (by change Int.negSucc n • x.2 = -(((n.succ : ℕ) : ℤ) • x.2)
        rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := EisensteinZ2.ext (neg_add_cancel x.1) (neg_add_cancel x.2)
  add_comm x y := EisensteinZ2.ext (add_comm x.1 y.1) (add_comm x.2 y.2)

private noncomputable instance : CommRing EisensteinZ2 where
  mul x y := ⟨x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2⟩
  mul_assoc x y z := by
    apply EisensteinZ2.ext
    · change (x.1 * y.1 - x.2 * y.2) * z.1 - (x.1 * y.2 + x.2 * y.1 - x.2 * y.2) * z.2 =
        x.1 * (y.1 * z.1 - y.2 * z.2) - x.2 * (y.1 * z.2 + y.2 * z.1 - y.2 * z.2); ring
    · change (x.1 * y.1 - x.2 * y.2) * z.2 + (x.1 * y.2 + x.2 * y.1 - x.2 * y.2) * z.1 -
          (x.1 * y.2 + x.2 * y.1 - x.2 * y.2) * z.2 =
        x.1 * (y.1 * z.2 + y.2 * z.1 - y.2 * z.2) + x.2 * (y.1 * z.1 - y.2 * z.2) -
          x.2 * (y.1 * z.2 + y.2 * z.1 - y.2 * z.2); ring
  one := ⟨1, 0⟩
  one_mul x := by
    apply EisensteinZ2.ext
    · change 1 * x.1 - 0 * x.2 = x.1; ring
    · change 1 * x.2 + 0 * x.1 - 0 * x.2 = x.2; ring
  mul_one x := by
    apply EisensteinZ2.ext
    · change x.1 * 1 - x.2 * 0 = x.1; ring
    · change x.1 * 0 + x.2 * 1 - x.2 * 0 = x.2; ring
  left_distrib x y z := by
    apply EisensteinZ2.ext
    · change x.1 * (y.1 + z.1) - x.2 * (y.2 + z.2) =
        (x.1 * y.1 - x.2 * y.2) + (x.1 * z.1 - x.2 * z.2); ring
    · change x.1 * (y.2 + z.2) + x.2 * (y.1 + z.1) - x.2 * (y.2 + z.2) =
        (x.1 * y.2 + x.2 * y.1 - x.2 * y.2) + (x.1 * z.2 + x.2 * z.1 - x.2 * z.2); ring
  right_distrib x y z := by
    apply EisensteinZ2.ext
    · change (x.1 + y.1) * z.1 - (x.2 + y.2) * z.2 =
        (x.1 * z.1 - x.2 * z.2) + (y.1 * z.1 - y.2 * z.2); ring
    · change (x.1 + y.1) * z.2 + (x.2 + y.2) * z.1 - (x.2 + y.2) * z.2 =
        (x.1 * z.2 + x.2 * z.1 - x.2 * z.2) + (y.1 * z.2 + y.2 * z.1 - y.2 * z.2); ring
  zero_mul x := by
    apply EisensteinZ2.ext
    · change 0 * x.1 - 0 * x.2 = 0; ring
    · change 0 * x.2 + 0 * x.1 - 0 * x.2 = 0; ring
  mul_zero x := by
    apply EisensteinZ2.ext
    · change x.1 * 0 - x.2 * 0 = 0; ring
    · change x.1 * 0 + x.2 * 0 - x.2 * 0 = 0; ring
  natCast n := ⟨n, 0⟩
  natCast_zero := EisensteinZ2.ext Nat.cast_zero rfl
  natCast_succ n := EisensteinZ2.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := EisensteinZ2.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := EisensteinZ2.ext
    (by
      change ((Int.negSucc n : ℤ) : ℤ_[2]) = -((n + 1 : ℕ) : ℤ_[2])
      rw [Int.cast_negSucc, Nat.cast_succ])
    (neg_zero).symm
  mul_comm x y := by
    apply EisensteinZ2.ext
    · change x.1 * y.1 - x.2 * y.2 = y.1 * x.1 - y.2 * x.2; ring
    · change x.1 * y.2 + x.2 * y.1 - x.2 * y.2 = y.1 * x.2 + y.2 * x.1 - y.2 * x.2; ring

private noncomputable instance : SMul ℤ_[2] EisensteinZ2 where
  smul c x := ⟨c * x.1, c * x.2⟩

private noncomputable instance : Module ℤ_[2] EisensteinZ2 where
  one_smul x := EisensteinZ2.ext (one_mul x.1) (one_mul x.2)
  mul_smul c₁ c₂ x := EisensteinZ2.ext (mul_assoc c₁ c₂ x.1) (mul_assoc c₁ c₂ x.2)
  smul_zero c := EisensteinZ2.ext (mul_zero c) (mul_zero c)
  smul_add c x y := EisensteinZ2.ext (mul_add c x.1 y.1) (mul_add c x.2 y.2)
  add_smul c₁ c₂ x := EisensteinZ2.ext (add_mul c₁ c₂ x.1) (add_mul c₁ c₂ x.2)
  zero_smul x := EisensteinZ2.ext (zero_mul x.1) (zero_mul x.2)

private lemma eisensteinZ2_zero_fst : (0 : EisensteinZ2).fst = 0 := rfl
private lemma eisensteinZ2_zero_snd : (0 : EisensteinZ2).snd = 0 := rfl
private lemma eisensteinZ2_one_fst : (1 : EisensteinZ2).fst = 1 := rfl
private lemma eisensteinZ2_one_snd : (1 : EisensteinZ2).snd = 0 := rfl
private lemma eisensteinZ2_add_fst (x y : EisensteinZ2) : (x + y).fst = x.fst + y.fst := rfl
private lemma eisensteinZ2_add_snd (x y : EisensteinZ2) : (x + y).snd = x.snd + y.snd := rfl
private lemma eisensteinZ2_mul_fst (x y : EisensteinZ2) :
    (x * y).fst = x.fst * y.fst - x.snd * y.snd := rfl
private lemma eisensteinZ2_mul_snd (x y : EisensteinZ2) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst - x.snd * y.snd := rfl
private lemma eisensteinZ2_smul_fst (c : ℤ_[2]) (x : EisensteinZ2) :
    (c • x).fst = c * x.fst := rfl
private lemma eisensteinZ2_smul_snd (c : ℤ_[2]) (x : EisensteinZ2) :
    (c • x).snd = c * x.snd := rfl

private lemma eisenstein_two_mul_val (x : EisensteinZ2) :
    (2 : ℤ_[2]) • x = (2 : EisensteinZ2) * x := by
  apply EisensteinZ2.ext
  · change 2 * x.1 = 2 * x.1 - 0 * x.2; ring
  · change 2 * x.2 = 2 * x.2 + 0 * x.1 - 0 * x.2; ring

private noncomputable def omegaEZ2 : EisensteinZ2 := ⟨0, 1⟩

private lemma omegaEZ2_sq : omegaEZ2 ^ 2 = -omegaEZ2 - 1 := by
  apply EisensteinZ2.ext
  · rw [pow_two, eisensteinZ2_mul_fst]
    change 0 * 0 - 1 * 1 = -0 - 1; ring
  · rw [pow_two, eisensteinZ2_mul_snd]
    change 0 * 1 + 1 * 0 - 1 * 1 = -1 - 0; ring

private lemma omegaEZ2_cube : omegaEZ2 ^ 3 = 1 := by
  rw [pow_succ, omegaEZ2_sq]
  apply EisensteinZ2.ext
  · rw [eisensteinZ2_mul_fst]
    change (-0 - 1) * 0 - (-1 - 0) * 1 = 1; ring
  · rw [eisensteinZ2_mul_snd]
    change (-0 - 1) * 1 + (-1 - 0) * 0 - (-1 - 0) * 1 = 0; ring

private lemma one_add_omega_add_omega_sq : 1 + omegaEZ2 + omegaEZ2 ^ 2 = 0 := by
  rw [omegaEZ2_sq]; ring

private noncomputable def f4_omega : (GaloisField 2 2)ˣ :=
  Classical.choose (exists_primitive_fieldMulMatrixGL 2 2 (by decide))

private lemma f4_omega_order : orderOf f4_omega = 3 :=
  (Classical.choose_spec (exists_primitive_fieldMulMatrixGL 2 2 (by decide))).1

private lemma f4_omega_cube : f4_omega.1 ^ 3 = 1 := by
  have h : f4_omega ^ 3 = 1 := f4_omega_order ▸ pow_orderOf_eq_one f4_omega
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

private lemma f4_omega_ne_one : f4_omega.1 ≠ 1 := by
  intro h1
  have hu : f4_omega = 1 := Units.ext h1
  have hord := f4_omega_order
  rw [hu, orderOf_one] at hord
  omega

private lemma f4_two_eq_zero : (2 : GaloisField 2 2) = 0 :=
  CharP.cast_eq_zero (GaloisField 2 2) 2

private lemma f4_omega_sq : f4_omega.1 ^ 2 = f4_omega.1 + 1 := by
  have hfac : (f4_omega.1 - 1) * (f4_omega.1 ^ 2 + f4_omega.1 + 1) = 0 := by
    linear_combination f4_omega_cube
  have h0 : f4_omega.1 ^ 2 + f4_omega.1 + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr f4_omega_ne_one)
  linear_combination h0 - (f4_omega.1 + 1) * f4_two_eq_zero

private lemma f4_neg_eq_self (z : GaloisField 2 2) : -z = z := by
  have h2 := f4_two_eq_zero
  calc -z = -z + 2 * z := by rw [h2, zero_mul, add_zero]
    _ = z := by ring

private lemma f4_cases (z : GaloisField 2 2) :
    z = 0 ∨ z = 1 ∨ z = f4_omega.1 ∨ z = f4_omega.1 + 1 := by
  classical
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]
    norm_num
  let s : Finset (GaloisField 2 2) := {0, 1, f4_omega.1, f4_omega.1 + 1}
  have h01 : (0 : GaloisField 2 2) ≠ 1 := zero_ne_one
  have h0w : (0 : GaloisField 2 2) ≠ f4_omega.1 := f4_omega.ne_zero.symm
  have h1w : (1 : GaloisField 2 2) ≠ f4_omega.1 := f4_omega_ne_one.symm
  have h0w1 : (0 : GaloisField 2 2) ≠ f4_omega.1 + 1 := by
    intro h; exact f4_omega_ne_one (by linear_combination -h - f4_two_eq_zero)
  have h1w1 : (1 : GaloisField 2 2) ≠ f4_omega.1 + 1 := by
    intro h; exact f4_omega.ne_zero (by linear_combination -h)
  have hww1 : f4_omega.1 ≠ f4_omega.1 + 1 := by
    intro h; exact one_ne_zero (by linear_combination -h)
  have hscard : s.card = 4 := by
    simp [s, h01, h0w, h1w, h0w1, h1w1, hww1]
  have hs_eq : s = Finset.univ := Finset.eq_univ_of_card s (hscard.trans hcard.symm)
  have hmem : z ∈ s := hs_eq ▸ Finset.mem_univ z
  simpa [s] using hmem

private noncomputable def eisensteinToF4 : EisensteinZ2 →+* GaloisField 2 2 where
  toFun x := algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod x.1) +
    algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod x.2) * f4_omega.1
  map_one' := by
    rw [eisensteinZ2_one_fst, eisensteinZ2_one_snd, map_one, map_zero, map_one, map_zero,
      zero_mul, add_zero]
  map_mul' x y := by
    rw [eisensteinZ2_mul_fst, eisensteinZ2_mul_snd]
    simp only [map_sub, map_add, map_mul]
    rw [show ∀ a b : GaloisField 2 2, a - b = a + b from fun a b ↦ by
      rw [sub_eq_add_neg, f4_neg_eq_self]]
    have hpow := f4_omega_sq
    linear_combination -(algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod x.2) *
        algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod y.2)) * hpow -
      (algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod x.2) *
        algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod y.2) * f4_omega.1) *
        f4_two_eq_zero
  map_zero' := by
    rw [eisensteinZ2_zero_fst, eisensteinZ2_zero_snd, map_zero, map_zero, zero_mul, add_zero]
  map_add' x y := by
    rw [eisensteinZ2_add_fst, eisensteinZ2_add_snd, map_add, map_add, map_add, map_add]
    ring

private lemma eisensteinToF4_smul (c : ℤ_[2]) (x : EisensteinZ2) :
    eisensteinToF4 (c • x) =
      algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod c) * eisensteinToF4 x := by
  change algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod (c • x).fst) +
      algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod (c • x).snd) * f4_omega.1 = _
  rw [eisensteinZ2_smul_fst, eisensteinZ2_smul_snd, map_mul, map_mul, map_mul, map_mul]
  change _ = algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod c) *
    (algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod x.fst) +
      algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod x.snd) * f4_omega.1)
  ring

private lemma eisensteinToF4_eq_zero_iff (x : EisensteinZ2) :
    eisensteinToF4 x = 0 ↔ x ∈ pTimesSubmodule 2 (R := ℤ_[2]) (W := EisensteinZ2) := by
  have hz2_cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := fun t ↦ by
    have hlt := ZMod.val_lt t
    have ht : t = (t.val : ZMod 2) := (ZMod.natCast_zmod_val t).symm
    interval_cases hv : t.val <;> simp [ht]
  constructor
  · intro hx
    dsimp only [eisensteinToF4, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hx
    have hzero : PadicInt.toZMod x.1 = 0 ∧ PadicInt.toZMod x.2 = 0 := by
      rcases hz2_cases (PadicInt.toZMod x.1) with h1 | h1 <;>
        rcases hz2_cases (PadicInt.toZMod x.2) with h2 | h2
      · exact ⟨h1, h2⟩
      · exfalso; rw [h1, h2, map_zero, map_one, zero_add, one_mul] at hx
        exact f4_omega.ne_zero hx
      · exfalso; rw [h1, h2, map_one, map_zero, zero_mul, add_zero] at hx
        exact one_ne_zero hx
      · exfalso; rw [h1, h2, map_one, one_mul] at hx
        exact f4_omega_ne_one (by linear_combination hx - f4_two_eq_zero)
    have h2nat : ((2 : ℕ) : ℤ_[2]) = (2 : ℤ_[2]) := rfl
    have hmem1 : x.1 ∈ Ideal.span {((2 : ℕ) : ℤ_[2])} := by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]; exact hzero.1
    have hmem2 : x.2 ∈ Ideal.span {((2 : ℕ) : ℤ_[2])} := by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]; exact hzero.2
    obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton.mp hmem1
    obtain ⟨q₂, hq₂⟩ := Ideal.mem_span_singleton.mp hmem2
    rw [mem_pTimesSubmodule_iff]
    exact ⟨⟨q₁, q₂⟩, EisensteinZ2.ext
      (by rw [eisensteinZ2_smul_fst, hq₁, h2nat])
      (by rw [eisensteinZ2_smul_snd, hq₂, h2nat])⟩
  · intro hmem
    obtain ⟨q, rfl⟩ := (mem_pTimesSubmodule_iff 2 x).mp hmem
    change eisensteinToF4 ((2 : ℤ_[2]) • q) = 0
    have h2 : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := rfl
    rw [eisensteinToF4_smul, h2, map_natCast, ZMod.natCast_self, map_zero, zero_mul]

private lemma eisensteinToF4_surjective : Function.Surjective eisensteinToF4 := by
  intro z
  rcases f4_cases z with rfl | rfl | rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨1, map_one _⟩
  · refine ⟨omegaEZ2, ?_⟩
    change algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod 0) +
      algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod 1) * f4_omega.1 = f4_omega.1
    simp
  · refine ⟨omegaEZ2 + 1, ?_⟩
    rw [map_add, map_one]
    have hom : eisensteinToF4 omegaEZ2 = f4_omega.1 := by
      change algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod 0) +
        algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod 1) * f4_omega.1 = f4_omega.1
      simp
    rw [hom]

private lemma exists_inv3Z2 : ∃ x : ℤ_[2], (3 : ℤ_[2]) * x = 1 :=
  IsUnit.exists_right_inv (IsLocalRing.notMem_maximalIdeal.mp (by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact show PadicInt.toZMod (3 : ℤ_[2]) ≠ 0 by
      have h3 : (3 : ℤ_[2]) = ((3 : ℕ) : ℤ_[2]) := rfl
      rw [h3, map_natCast]; decide))

private noncomputable def inv3Z2 : ℤ_[2] := Classical.choose exists_inv3Z2

private lemma three_mul_inv3Z2 : (3 : ℤ_[2]) * inv3Z2 = 1 := Classical.choose_spec exists_inv3Z2

private lemma toZMod_inv3Z2 : PadicInt.toZMod inv3Z2 = 1 := by
  have h := congrArg PadicInt.toZMod three_mul_inv3Z2
  have h3 : PadicInt.toZMod (3 : ℤ_[2]) = 1 := by
    have : (3 : ℤ_[2]) = ((3 : ℕ) : ℤ_[2]) := rfl
    rw [this, map_natCast]; decide
  rw [map_mul, h3, one_mul, map_one] at h
  exact h

private noncomputable def inv3EZ2 : EisensteinZ2 := ⟨inv3Z2, 0⟩

private lemma three_mul_inv3EZ2 : (3 : EisensteinZ2) * inv3EZ2 = 1 := by
  apply EisensteinZ2.ext
  · rw [eisensteinZ2_mul_fst, eisensteinZ2_one_fst]
    change 3 * inv3Z2 - 0 * 0 = 1; rw [three_mul_inv3Z2, mul_zero, sub_zero]
  · rw [eisensteinZ2_mul_snd, eisensteinZ2_one_snd]
    change 3 * 0 + 0 * inv3Z2 - 0 * 0 = 0; ring

private lemma eisensteinToF4_inv3 : eisensteinToF4 inv3EZ2 = 1 := by
  change algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod inv3Z2) +
    algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod 0) * f4_omega.1 = 1
  simp [toZMod_inv3Z2]

private noncomputable def liftM1 : Matrix (Fin 3) (Fin 3) EisensteinZ2 :=
  !![2 * inv3EZ2, inv3EZ2, inv3EZ2;
     4 * inv3EZ2, 2 * inv3EZ2, 2 * inv3EZ2;
     4 * inv3EZ2, 2 * inv3EZ2, 2 * inv3EZ2]

private noncomputable def diagEZ2 (z : EisensteinZ2) : Matrix (Fin 3) (Fin 3) EisensteinZ2 :=
  !![z, 0, 0; 0, 1, 0; 0, 0, z ^ 2]

private lemma diagEZ2_one : diagEZ2 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagEZ2]

private lemma diagEZ2_mul (z₁ z₂ : EisensteinZ2) :
    diagEZ2 z₁ * diagEZ2 z₂ = diagEZ2 (z₁ * z₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagEZ2, Matrix.mul_apply, Fin.sum_univ_three, mul_pow]

private lemma omegaEZ2_pow_four : omegaEZ2 ^ 4 = omegaEZ2 := by
  calc omegaEZ2 ^ 4 = omegaEZ2 ^ 3 * omegaEZ2 := by ring
    _ = omegaEZ2 := by rw [omegaEZ2_cube, one_mul]

private lemma omegaEZ2_pow_six : omegaEZ2 ^ 6 = 1 := by
  calc omegaEZ2 ^ 6 = (omegaEZ2 ^ 3) ^ 2 := by ring
    _ = 1 := by rw [omegaEZ2_cube, one_pow]

private noncomputable def m1Conj1 : Matrix (Fin 3) (Fin 3) EisensteinZ2 :=
  !![2 * inv3EZ2, omegaEZ2 * inv3EZ2, omegaEZ2 ^ 2 * inv3EZ2;
     4 * omegaEZ2 ^ 2 * inv3EZ2, 2 * inv3EZ2, 2 * omegaEZ2 * inv3EZ2;
     4 * omegaEZ2 * inv3EZ2, 2 * omegaEZ2 ^ 2 * inv3EZ2, 2 * inv3EZ2]

private noncomputable def m1Conj2 : Matrix (Fin 3) (Fin 3) EisensteinZ2 :=
  !![2 * inv3EZ2, omegaEZ2 ^ 2 * inv3EZ2, omegaEZ2 * inv3EZ2;
     4 * omegaEZ2 * inv3EZ2, 2 * inv3EZ2, 2 * omegaEZ2 ^ 2 * inv3EZ2;
     4 * omegaEZ2 ^ 2 * inv3EZ2, 2 * omegaEZ2 * inv3EZ2, 2 * inv3EZ2]

private lemma m1Conj1_eq :
    diagEZ2 omegaEZ2 * liftM1 * diagEZ2 (omegaEZ2 ^ 2) = m1Conj1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [diagEZ2, liftM1, m1Conj1, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination 2 * inv3EZ2 * omegaEZ2_cube
  · simp [diagEZ2, liftM1, m1Conj1, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [diagEZ2, liftM1, m1Conj1, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination omegaEZ2 ^ 2 * inv3EZ2 * omegaEZ2_cube
  · simp [diagEZ2, liftM1, m1Conj1, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [diagEZ2, liftM1, m1Conj1, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [diagEZ2, liftM1, m1Conj1, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination 2 * inv3EZ2 * omegaEZ2_pow_four
  · simp [diagEZ2, liftM1, m1Conj1, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination 4 * inv3EZ2 * omegaEZ2_pow_four
  · simp [diagEZ2, liftM1, m1Conj1, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [diagEZ2, liftM1, m1Conj1, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination 2 * inv3EZ2 * omegaEZ2_pow_six

private lemma m1Conj2_eq :
    diagEZ2 (omegaEZ2 ^ 2) * liftM1 * diagEZ2 omegaEZ2 = m1Conj2 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [diagEZ2, liftM1, m1Conj2, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination 2 * inv3EZ2 * omegaEZ2_cube
  · simp [diagEZ2, liftM1, m1Conj2, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [diagEZ2, liftM1, m1Conj2, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination inv3EZ2 * omegaEZ2_pow_four
  · simp [diagEZ2, liftM1, m1Conj2, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [diagEZ2, liftM1, m1Conj2, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [diagEZ2, liftM1, m1Conj2, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [diagEZ2, liftM1, m1Conj2, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination 4 * omegaEZ2 ^ 2 * inv3EZ2 * omegaEZ2_cube
  · simp [diagEZ2, liftM1, m1Conj2, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination 2 * inv3EZ2 * omegaEZ2_pow_four
  · simp [diagEZ2, liftM1, m1Conj2, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination 2 * inv3EZ2 * omegaEZ2_pow_six

private lemma liftM1_sq : liftM1 * liftM1 = (2 : EisensteinZ2) • liftM1 := by
  have h3 : (3 : EisensteinZ2) * inv3EZ2 = 1 := three_mul_inv3EZ2
  ext i j
  fin_cases i <;> fin_cases j
  · simp [liftM1, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination 4 * inv3EZ2 * h3
  · simp [liftM1, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination 2 * inv3EZ2 * h3
  · simp [liftM1, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination 2 * inv3EZ2 * h3
  · simp [liftM1, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination 8 * inv3EZ2 * h3
  · simp [liftM1, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination 4 * inv3EZ2 * h3
  · simp [liftM1, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination 4 * inv3EZ2 * h3
  · simp [liftM1, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination 8 * inv3EZ2 * h3
  · simp [liftM1, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination 4 * inv3EZ2 * h3
  · simp [liftM1, Matrix.mul_apply, Fin.sum_univ_three]; linear_combination 4 * inv3EZ2 * h3

private lemma liftM1_orth_m1Conj1 : liftM1 * m1Conj1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [liftM1, m1Conj1, Matrix.mul_apply, Fin.sum_univ_three, omegaEZ2_sq]; ring)

private lemma liftM1_orth_m1Conj2 : liftM1 * m1Conj2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [liftM1, m1Conj2, Matrix.mul_apply, Fin.sum_univ_three, omegaEZ2_sq]; ring)

private lemma liftM1_sum_m1Conj :
    liftM1 + m1Conj1 + m1Conj2 = (2 : EisensteinZ2) • 1 := by
  have h3 : (3 : EisensteinZ2) * inv3EZ2 = 1 := three_mul_inv3EZ2
  ext i j
  fin_cases i <;> fin_cases j
  · simp [liftM1, m1Conj1, m1Conj2, omegaEZ2_sq]; linear_combination 2 * h3
  · simp [liftM1, m1Conj1, m1Conj2, omegaEZ2_sq]; ring
  · simp [liftM1, m1Conj1, m1Conj2, omegaEZ2_sq]; ring
  · simp [liftM1, m1Conj1, m1Conj2, omegaEZ2_sq]; ring
  · simp [liftM1, m1Conj1, m1Conj2, omegaEZ2_sq]; linear_combination 2 * h3
  · simp [liftM1, m1Conj1, m1Conj2, omegaEZ2_sq]; ring
  · simp [liftM1, m1Conj1, m1Conj2, omegaEZ2_sq]; ring
  · simp [liftM1, m1Conj1, m1Conj2, omegaEZ2_sq]; ring
  · simp [liftM1, m1Conj1, m1Conj2, omegaEZ2_sq]; linear_combination 2 * h3

private noncomputable def teichEZ2 (c : GaloisField 2 2) : EisensteinZ2 :=
  @ite _ (c = 0) (Classical.propDecidable _) 0
    (@ite _ (c = 1) (Classical.propDecidable _) 1
      (@ite _ (c = f4_omega.1) (Classical.propDecidable _) omegaEZ2 (omegaEZ2 ^ 2)))

private lemma teichEZ2_zero : teichEZ2 0 = 0 := by simp [teichEZ2]
private lemma teichEZ2_one : teichEZ2 1 = 1 := by simp [teichEZ2]
private lemma teichEZ2_omega : teichEZ2 f4_omega.1 = omegaEZ2 := by
  have h1 : f4_omega ≠ 1 := fun h ↦ f4_omega_ne_one (congrArg Units.val h)
  simp [teichEZ2, f4_omega.ne_zero, h1]
private lemma teichEZ2_omega_sq : teichEZ2 (f4_omega.1 + 1) = omegaEZ2 ^ 2 := by
  have h0 : f4_omega.1 + 1 ≠ 0 := fun h ↦ f4_omega_ne_one
    (by rw [← f4_neg_eq_self 1]; linear_combination h)
  have h1 : f4_omega.1 + 1 ≠ 1 := fun h ↦ f4_omega.ne_zero (by linear_combination h)
  have hw : f4_omega.1 + 1 ≠ f4_omega.1 := fun h ↦ one_ne_zero (by linear_combination h)
  simp [teichEZ2, h0, h1, hw]

private lemma f4_cube_eq_one (a : GaloisField 2 2) (ha : a ≠ 0) : a ^ 3 = 1 := by
  rcases f4_cases a with h0 | rfl | rfl | rfl
  · exact absurd h0 ha
  · exact one_pow 3
  · exact f4_omega_cube
  · rw [← f4_omega_sq, ← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, f4_omega_cube, one_pow]

private lemma f4_inv_eq_sq (a : GaloisField 2 2) (ha : a ≠ 0) : a⁻¹ = a ^ 2 :=
  inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact f4_cube_eq_one a ha)

private lemma teichEZ2_mul (a b : GaloisField 2 2) :
    teichEZ2 (a * b) = teichEZ2 a * teichEZ2 b := by
  rcases f4_cases a with rfl | rfl | rfl | rfl <;>
    rcases f4_cases b with rfl | rfl | rfl | rfl <;>
    simp only [zero_mul, mul_zero, one_mul, mul_one, teichEZ2_zero, teichEZ2_one,
      teichEZ2_omega, teichEZ2_omega_sq]
  · rw [← pow_two, f4_omega_sq, teichEZ2_omega_sq, pow_two]
  · rw [mul_add, mul_one, ← pow_two, f4_omega_sq, add_right_comm, ← two_mul, f4_two_eq_zero,
      zero_mul, zero_add, teichEZ2_one, ← pow_succ', omegaEZ2_cube]
  · rw [add_mul, one_mul, ← pow_two, f4_omega_sq, add_right_comm, ← two_mul, f4_two_eq_zero,
      zero_mul, zero_add, teichEZ2_one, ← pow_succ, omegaEZ2_cube]
  · rw [← pow_two, add_pow_char, one_pow, f4_omega_sq, add_assoc, ← two_mul, f4_two_eq_zero,
      zero_mul, add_zero, teichEZ2_omega]
    exact (calc omegaEZ2 ^ 2 * omegaEZ2 ^ 2 = omegaEZ2 ^ 3 * omegaEZ2 := by ring
      _ = omegaEZ2 := by rw [omegaEZ2_cube, one_mul]).symm

private lemma eisensteinToF4_teichEZ2 (c : GaloisField 2 2) :
    eisensteinToF4 (teichEZ2 c) = c := by
  rcases f4_cases c with rfl | rfl | rfl | rfl
  · simp [teichEZ2_zero]
  · simp [teichEZ2_one]
  · rw [teichEZ2_omega]
    change algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod 0) +
      algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod 1) * f4_omega.1 = f4_omega.1
    simp
  · rw [teichEZ2_omega_sq, omegaEZ2_sq, map_sub, map_neg, map_one, f4_neg_eq_self,
      show eisensteinToF4 omegaEZ2 = f4_omega.1 by
        change algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod 0) +
          algebraMap (ZMod 2) (GaloisField 2 2) (PadicInt.toZMod 1) * f4_omega.1 = f4_omega.1
        simp,
      show f4_omega.1 - 1 = f4_omega.1 + 1 from by rw [sub_eq_add_neg, f4_neg_eq_self]]

private noncomputable def pMatEZ2 (c : GaloisField 2 2) : Matrix (Fin 3) (Fin 3) EisensteinZ2 :=
  diagEZ2 (teichEZ2 c) * liftM1 * diagEZ2 (teichEZ2 (c ^ 2))

private noncomputable def smatEZ2 (c : GaloisField 2 2) : Matrix (Fin 3) (Fin 3) EisensteinZ2 :=
  @ite _ (c = 0) (Classical.propDecidable _) 1 (pMatEZ2 c - 1)

private lemma smatEZ2_zero : smatEZ2 0 = 1 := by simp [smatEZ2]

private lemma smatEZ2_conj (a c : GaloisField 2 2) (ha : a ≠ 0) :
    diagEZ2 (teichEZ2 a) * smatEZ2 c * diagEZ2 (teichEZ2 (a⁻¹)) = smatEZ2 (a * c) := by
  by_cases hc : c = 0
  · subst hc; rw [mul_zero, smatEZ2_zero, Matrix.mul_one, diagEZ2_mul,
      ← teichEZ2_mul, mul_inv_cancel₀ ha, teichEZ2_one, diagEZ2_one]
  · have hac : a * c ≠ 0 := mul_ne_zero ha hc
    simp only [smatEZ2, pMatEZ2, hc, hac, ↓reduceIte, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one]
    have hd1 : diagEZ2 (teichEZ2 a) * diagEZ2 (teichEZ2 c) = diagEZ2 (teichEZ2 (a * c)) := by
      rw [diagEZ2_mul, teichEZ2_mul]
    have hd2 : diagEZ2 (teichEZ2 (c ^ 2)) * diagEZ2 (teichEZ2 a⁻¹) =
        diagEZ2 (teichEZ2 ((a * c) ^ 2)) := by
      rw [diagEZ2_mul, ← teichEZ2_mul, f4_inv_eq_sq a ha, mul_pow, mul_comm (c ^ 2)]
    have hd12 : diagEZ2 (teichEZ2 a) * diagEZ2 (teichEZ2 a⁻¹) = 1 := by
      rw [diagEZ2_mul, ← teichEZ2_mul, mul_inv_cancel₀ ha, teichEZ2_one, diagEZ2_one]
    calc diagEZ2 (teichEZ2 a) * (diagEZ2 (teichEZ2 c) * liftM1 * diagEZ2 (teichEZ2 (c ^ 2))) *
          diagEZ2 (teichEZ2 a⁻¹) - diagEZ2 (teichEZ2 a) * diagEZ2 (teichEZ2 a⁻¹)
      _ = (diagEZ2 (teichEZ2 a) * diagEZ2 (teichEZ2 c)) * liftM1 *
            (diagEZ2 (teichEZ2 (c ^ 2)) * diagEZ2 (teichEZ2 a⁻¹)) -
          diagEZ2 (teichEZ2 a) * diagEZ2 (teichEZ2 a⁻¹) := by simp only [Matrix.mul_assoc]
      _ = diagEZ2 (teichEZ2 (a * c)) * liftM1 * diagEZ2 (teichEZ2 ((a * c) ^ 2)) - 1 := by
          rw [hd1, hd2, hd12]

private lemma pMatEZ2_one : pMatEZ2 1 = liftM1 := by
  simp [pMatEZ2, teichEZ2_one, diagEZ2_one]

private lemma pMatEZ2_omega : pMatEZ2 f4_omega.1 = m1Conj1 := by
  simp only [pMatEZ2, teichEZ2_omega, f4_omega_sq, teichEZ2_omega_sq, m1Conj1_eq]

private lemma pMatEZ2_omega_sq : pMatEZ2 (f4_omega.1 + 1) = m1Conj2 := by
  have hsq : (f4_omega.1 + 1) ^ 2 = f4_omega.1 := by
    rw [add_pow_char, one_pow, f4_omega_sq, add_assoc, ← two_mul, f4_two_eq_zero,
      zero_mul, add_zero]
  simp only [pMatEZ2, teichEZ2_omega_sq, hsq, teichEZ2_omega, m1Conj2_eq]

private lemma pMatEZ2_conj_omega (c : GaloisField 2 2) :
    diagEZ2 omegaEZ2 * pMatEZ2 c * diagEZ2 (omegaEZ2 ^ 2) = pMatEZ2 (f4_omega.1 * c) := by
  dsimp only [pMatEZ2]
  rw [← teichEZ2_omega_sq, ← teichEZ2_omega]
  calc diagEZ2 (teichEZ2 f4_omega.1) * (diagEZ2 (teichEZ2 c) * liftM1 *
          diagEZ2 (teichEZ2 (c ^ 2))) * diagEZ2 (teichEZ2 (f4_omega.1 + 1))
    _ = (diagEZ2 (teichEZ2 f4_omega.1) * diagEZ2 (teichEZ2 c)) * liftM1 *
          (diagEZ2 (teichEZ2 (c ^ 2)) * diagEZ2 (teichEZ2 (f4_omega.1 + 1))) := by
        simp only [Matrix.mul_assoc]
    _ = diagEZ2 (teichEZ2 (f4_omega.1 * c)) * liftM1 *
          diagEZ2 (teichEZ2 ((f4_omega.1 * c) ^ 2)) := by
        rw [diagEZ2_mul, diagEZ2_mul, ← teichEZ2_mul, ← teichEZ2_mul, mul_pow, f4_omega_sq,
          mul_comm (c ^ 2)]

private lemma pMatEZ2_sq (c : GaloisField 2 2) (hc : c ≠ 0) :
    pMatEZ2 c * pMatEZ2 c = (2 : EisensteinZ2) • pMatEZ2 c := by
  have hinv : teichEZ2 (c ^ 2) * teichEZ2 c = 1 := by
    rw [← teichEZ2_mul, ← pow_succ, f4_cube_eq_one c hc, teichEZ2_one]
  dsimp only [pMatEZ2]
  calc (diagEZ2 (teichEZ2 c) * liftM1 * diagEZ2 (teichEZ2 (c ^ 2))) *
        (diagEZ2 (teichEZ2 c) * liftM1 * diagEZ2 (teichEZ2 (c ^ 2)))
    _ = diagEZ2 (teichEZ2 c) * (liftM1 * (diagEZ2 (teichEZ2 (c ^ 2)) * diagEZ2 (teichEZ2 c)) *
          liftM1) * diagEZ2 (teichEZ2 (c ^ 2)) := by simp only [Matrix.mul_assoc]
    _ = diagEZ2 (teichEZ2 c) * (liftM1 * liftM1) * diagEZ2 (teichEZ2 (c ^ 2)) := by
        rw [diagEZ2_mul, hinv, diagEZ2_one, Matrix.mul_one]
    _ = (2 : EisensteinZ2) • (diagEZ2 (teichEZ2 c) * liftM1 * diagEZ2 (teichEZ2 (c ^ 2))) := by
        rw [liftM1_sq, Matrix.mul_smul, Matrix.smul_mul]

private lemma pMatEZ2_mul_conj_step {a b : GaloisField 2 2} (hab : pMatEZ2 a * pMatEZ2 b = 0) :
    pMatEZ2 (f4_omega.1 * a) * pMatEZ2 (f4_omega.1 * b) = 0 := by
  have hd : diagEZ2 (omegaEZ2 ^ 2) * diagEZ2 omegaEZ2 = 1 := by
    rw [diagEZ2_mul, ← pow_succ, omegaEZ2_cube, diagEZ2_one]
  rw [← pMatEZ2_conj_omega, ← pMatEZ2_conj_omega]
  calc (diagEZ2 omegaEZ2 * pMatEZ2 a * diagEZ2 (omegaEZ2 ^ 2)) *
        (diagEZ2 omegaEZ2 * pMatEZ2 b * diagEZ2 (omegaEZ2 ^ 2))
    _ = diagEZ2 omegaEZ2 * (pMatEZ2 a * (diagEZ2 (omegaEZ2 ^ 2) * diagEZ2 omegaEZ2) * pMatEZ2 b) *
          diagEZ2 (omegaEZ2 ^ 2) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hd, Matrix.mul_one, hab, Matrix.mul_zero, Matrix.zero_mul]

private lemma sub_one_sq_of_sq_eq_two_smul (A : Matrix (Fin 3) (Fin 3) EisensteinZ2)
    (h2 : A * A = (2 : EisensteinZ2) • A) :
    (A - 1) * (A - 1) = 1 := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, h2]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  ring

private lemma sub_one_mul_sub_one_of_sum (A B C : Matrix (Fin 3) (Fin 3) EisensteinZ2)
    (h0 : A * B = 0) (hsum : A + B + C = (2 : EisensteinZ2) • 1) :
    (A - 1) * (B - 1) = C - 1 := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, h0]
  ext i j
  have h := congrFun (congrFun hsum i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h
  simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply]
  split_ifs at h ⊢ <;> linear_combination -h

private lemma pMatEZ2_sum_distinct (a b : GaloisField 2 2) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    pMatEZ2 a + pMatEZ2 b + pMatEZ2 (a + b) = (2 : EisensteinZ2) • 1 := by
  have hPsum : pMatEZ2 1 + pMatEZ2 f4_omega.1 + pMatEZ2 (f4_omega.1 + 1) =
      (2 : EisensteinZ2) • 1 := by
    rw [pMatEZ2_one, pMatEZ2_omega, pMatEZ2_omega_sq]
    exact liftM1_sum_m1Conj
  have hw1 : (1 : GaloisField 2 2) + (f4_omega.1 + 1) = f4_omega.1 := by
    rw [add_comm f4_omega.1 1, ← add_assoc, ← two_mul, f4_two_eq_zero, zero_mul, zero_add]
  have hw2 : f4_omega.1 + (f4_omega.1 + 1) = 1 := by
    rw [← add_assoc, ← two_mul, f4_two_eq_zero, zero_mul, zero_add]
  have hw3 : (f4_omega.1 + 1) + 1 = f4_omega.1 := by
    rw [add_assoc, ← two_mul, f4_two_eq_zero, zero_mul, add_zero]
  have hw4 : (f4_omega.1 + 1) + f4_omega.1 = 1 := by
    rw [add_comm f4_omega.1 1, add_assoc, ← two_mul, f4_two_eq_zero, zero_mul, add_zero]
  have h1w : (1 : GaloisField 2 2) + f4_omega.1 = f4_omega.1 + 1 := add_comm _ _
  have hreorder : ∀ X Y Z : Matrix (Fin 3) (Fin 3) EisensteinZ2,
      X + Y + Z = (2 : EisensteinZ2) • 1 →
      (Y + X + Z = (2 : EisensteinZ2) • 1 ∧ X + Z + Y = (2 : EisensteinZ2) • 1 ∧
       Y + Z + X = (2 : EisensteinZ2) • 1 ∧ Z + X + Y = (2 : EisensteinZ2) • 1 ∧
       Z + Y + X = (2 : EisensteinZ2) • 1) := fun X Y Z h ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [add_comm Y X]; exact h
    · rw [add_assoc, add_comm Z Y, ← add_assoc]; exact h
    · rw [add_comm (Y + Z) X, ← add_assoc]; exact h
    · rw [add_assoc, add_comm Z (X + Y)]; exact h
    · rw [add_assoc, add_comm Z (Y + X), add_comm Y X]; exact h
  obtain ⟨h213, h132, h231, h312, h321⟩ := hreorder _ _ _ hPsum
  rcases f4_cases a with h0a | rfl | rfl | rfl <;>
    rcases f4_cases b with h0b | rfl | rfl | rfl
  all_goals try exact absurd h0a ha
  all_goals try exact absurd h0b hb
  all_goals try exact absurd rfl hab
  · rw [h1w]; exact hPsum
  · rw [hw1]; exact h132
  · exact h213
  · rw [hw2]; exact h231
  · rw [hw3]; exact h312
  · rw [hw4]; exact h321

private lemma smatEZ2_add (c₁ c₂ : GaloisField 2 2) :
    smatEZ2 c₁ * smatEZ2 c₂ = smatEZ2 (c₁ + c₂) := by
  by_cases hc₁ : c₁ = 0
  · subst hc₁; simp [smatEZ2_zero]
  by_cases hc₂ : c₂ = 0
  · subst hc₂; simp [smatEZ2_zero]
  by_cases hcc : c₁ = c₂
  · subst hcc
    have hzero : c₁ + c₁ = 0 := by rw [← two_mul, f4_two_eq_zero, zero_mul]
    rw [hzero, smatEZ2_zero]
    simp only [smatEZ2, hc₁, ↓reduceIte]
    exact sub_one_sq_of_sq_eq_two_smul (pMatEZ2 c₁) (pMatEZ2_sq c₁ hc₁)
  have hsum_ne : c₁ + c₂ ≠ 0 := fun h ↦ hcc (by rw [← f4_neg_eq_self c₂]; linear_combination h)
  have hw_mul : f4_omega.1 * (f4_omega.1 + 1) = 1 := by
    rw [mul_add, mul_one, ← pow_two, f4_omega_sq, add_right_comm, ← two_mul, f4_two_eq_zero,
      zero_mul, zero_add]
  have hw_sq_self : f4_omega.1 * f4_omega.1 = f4_omega.1 + 1 := by
    rw [← pow_two, f4_omega_sq]
  have hP1w : pMatEZ2 1 * pMatEZ2 f4_omega.1 = 0 := by
    rw [pMatEZ2_one, pMatEZ2_omega]
    exact liftM1_orth_m1Conj1
  have hP1w2 : pMatEZ2 1 * pMatEZ2 (f4_omega.1 + 1) = 0 := by
    rw [pMatEZ2_one, pMatEZ2_omega_sq]
    exact liftM1_orth_m1Conj2
  have hPww2 : pMatEZ2 f4_omega.1 * pMatEZ2 (f4_omega.1 + 1) = 0 := by
    have h := pMatEZ2_mul_conj_step hP1w
    simpa only [mul_one, hw_sq_self] using h
  have hPw21 : pMatEZ2 (f4_omega.1 + 1) * pMatEZ2 1 = 0 := by
    have h := pMatEZ2_mul_conj_step hPww2
    simpa only [hw_sq_self, hw_mul] using h
  have hPw1 : pMatEZ2 f4_omega.1 * pMatEZ2 1 = 0 := by
    have h := pMatEZ2_mul_conj_step hP1w2
    simpa only [mul_one, hw_mul] using h
  have hPw2w : pMatEZ2 (f4_omega.1 + 1) * pMatEZ2 f4_omega.1 = 0 := by
    have h := pMatEZ2_mul_conj_step hPw1
    simpa only [hw_sq_self, mul_one] using h
  simp only [smatEZ2, hc₁, hc₂, hsum_ne, ↓reduceIte]
  refine sub_one_mul_sub_one_of_sum (pMatEZ2 c₁) (pMatEZ2 c₂) (pMatEZ2 (c₁ + c₂)) ?_
    (pMatEZ2_sum_distinct c₁ c₂ hc₁ hc₂ hcc)
  rcases f4_cases c₁ with h0₁ | rfl | rfl | rfl <;>
    rcases f4_cases c₂ with h0₂ | rfl | rfl | rfl
  all_goals try exact absurd h0₁ hc₁
  all_goals try exact absurd h0₂ hc₂
  all_goals try exact absurd rfl hcc
  · exact hP1w
  · exact hP1w2
  · exact hPw1
  · exact hPww2
  · exact hPw21
  · exact hPw2w

private noncomputable def borelMat22Hom :
    borelSL 2 2 →* Matrix (Fin 3) (Fin 3) EisensteinZ2 where
  toFun g := smatEZ2 ((g.1.1 0 0)⁻¹ * g.1.1 1 0) * diagEZ2 (teichEZ2 (g.1.1 0 0))
  map_one' := by simp [smatEZ2_zero, teichEZ2_one, diagEZ2_one]
  map_mul' g₁ g₂ := by
    have hb₁ : g₁.1.1 0 1 = 0 := (mem_borelSL_iff g₁.1).mp g₁.2
    have hb₂ : g₂.1.1 0 1 = 0 := (mem_borelSL_iff g₂.1).mp g₂.2
    have hd₁ : g₁.1.1 0 0 * g₁.1.1 1 1 = 1 := by
      have hd := g₁.1.2; rw [Matrix.det_fin_two, hb₁, zero_mul, sub_zero] at hd; exact hd
    have hd₂ : g₂.1.1 0 0 * g₂.1.1 1 1 = 1 := by
      have hd := g₂.1.2; rw [Matrix.det_fin_two, hb₂, zero_mul, sub_zero] at hd; exact hd
    have ha₁ : g₁.1.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd₁
    have ha₂ : g₂.1.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd₂
    have h00 : (g₁ * g₂).1.1 0 0 = g₁.1.1 0 0 * g₂.1.1 0 0 := by
      change (g₁.1 * g₂.1).1 0 0 = _
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hb₁, zero_mul,
        add_zero]
    have h10 : (g₁ * g₂).1.1 1 0 = g₁.1.1 1 0 * g₂.1.1 0 0 + g₁.1.1 1 1 * g₂.1.1 1 0 := by
      change (g₁.1 * g₂.1).1 1 0 = _
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hdiv : ((g₁ * g₂).1.1 0 0)⁻¹ * (g₁ * g₂).1.1 1 0 =
        (g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0 + g₁.1.1 0 0 * ((g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0) := by
      rw [h00, h10, _root_.mul_inv_rev]
      have hd₁' : g₁.1.1 1 1 = (g₁.1.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hd₁
      have ha13 : (g₁.1.1 0 0) ^ 3 = 1 := f4_cube_eq_one (g₁.1.1 0 0) ha₁
      have ha1_sq : (g₁.1.1 0 0)⁻¹ ^ 2 = g₁.1.1 0 0 := by
        have : (g₁.1.1 0 0)⁻¹ ^ 2 * (g₁.1.1 0 0) ^ 2 = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ ha₁, one_pow]
        calc (g₁.1.1 0 0)⁻¹ ^ 2
          _ = (g₁.1.1 0 0)⁻¹ ^ 2 * (g₁.1.1 0 0) ^ 3 := by rw [ha13, mul_one]
          _ = ((g₁.1.1 0 0)⁻¹ ^ 2 * (g₁.1.1 0 0) ^ 2) * g₁.1.1 0 0 := by ring
          _ = g₁.1.1 0 0 := by rw [this, one_mul]
      rw [hd₁']
      calc (g₂.1.1 0 0)⁻¹ * (g₁.1.1 0 0)⁻¹ *
            (g₁.1.1 1 0 * g₂.1.1 0 0 + (g₁.1.1 0 0)⁻¹ * g₂.1.1 1 0)
        _ = (g₂.1.1 0 0 * (g₂.1.1 0 0)⁻¹) * ((g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0) +
            (g₁.1.1 0 0)⁻¹ ^ 2 * ((g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0) := by ring
        _ = (g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0 + g₁.1.1 0 0 * ((g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0) := by
            rw [mul_inv_cancel₀ ha₂, one_mul, ha1_sq]
    have hconj := smatEZ2_conj (g₁.1.1 0 0) ((g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0) ha₁
    rw [hdiv, h00, ← smatEZ2_add, ← hconj, teichEZ2_mul, ← diagEZ2_mul]
    calc smatEZ2 ((g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0) *
          (diagEZ2 (teichEZ2 (g₁.1.1 0 0)) * smatEZ2 ((g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0) *
            diagEZ2 (teichEZ2 (g₁.1.1 0 0)⁻¹)) *
          (diagEZ2 (teichEZ2 (g₁.1.1 0 0)) * diagEZ2 (teichEZ2 (g₂.1.1 0 0)))
      _ = smatEZ2 ((g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0) * diagEZ2 (teichEZ2 (g₁.1.1 0 0)) *
            smatEZ2 ((g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0) *
            (diagEZ2 (teichEZ2 (g₁.1.1 0 0)⁻¹) * diagEZ2 (teichEZ2 (g₁.1.1 0 0))) *
            diagEZ2 (teichEZ2 (g₂.1.1 0 0)) := by simp only [Matrix.mul_assoc]
      _ = (smatEZ2 ((g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0) * diagEZ2 (teichEZ2 (g₁.1.1 0 0))) *
            (smatEZ2 ((g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0) * diagEZ2 (teichEZ2 (g₂.1.1 0 0))) := by
          have hda' :
              diagEZ2 (teichEZ2 (g₁.1.1 0 0)⁻¹) * diagEZ2 (teichEZ2 (g₁.1.1 0 0)) = 1 := by
            rw [diagEZ2_mul, ← teichEZ2_mul, inv_mul_cancel₀ ha₁, teichEZ2_one, diagEZ2_one]
          rw [hda', Matrix.mul_one, Matrix.mul_assoc]

private noncomputable def borelRep22EZ2 :
    Representation ℤ_[2] (borelSL 2 2) (Fin 3 → EisensteinZ2) where
  toFun g :=
    { toFun := fun w ↦ (borelMat22Hom g).mulVec w
      map_add' := fun u v ↦ Matrix.mulVec_add (borelMat22Hom g) u v
      map_smul' := fun r w ↦ by
        ext i
        change (∑ x : Fin 3, borelMat22Hom g i x * (r • w x)) =
          r • (∑ x : Fin 3, borelMat22Hom g i x * w x)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (borelMat22Hom g i j) * (r • w j) = r • (borelMat22Hom g i j * w j)
        apply EisensteinZ2.ext
        · change (borelMat22Hom g i j).1 * (r * (w j).1) -
              (borelMat22Hom g i j).2 * (r * (w j).2) =
            r * ((borelMat22Hom g i j).1 * (w j).1 - (borelMat22Hom g i j).2 * (w j).2); ring
        · change (borelMat22Hom g i j).1 * (r * (w j).2) +
              (borelMat22Hom g i j).2 * (r * (w j).1) -
              (borelMat22Hom g i j).2 * (r * (w j).2) =
            r * ((borelMat22Hom g i j).1 * (w j).2 + (borelMat22Hom g i j).2 * (w j).1 -
              (borelMat22Hom g i j).2 * (w j).2); ring }
  map_one' := by
    refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    change (borelMat22Hom 1).mulVec w i = w i
    rw [map_one, Matrix.one_mulVec]
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    change (borelMat22Hom (g₁ * g₂)).mulVec w i =
      ((borelMat22Hom g₁).mulVec ((borelMat22Hom g₂).mulVec w)) i
    rw [map_mul, Matrix.mulVec_mulVec]

private lemma eisensteinToF4_liftM1 :
    Matrix.map liftM1 eisensteinToF4 = !![0, 1, 1; 0, 0, 0; 0, 0, 0] := by
  have h2 : eisensteinToF4 2 = 0 := by
    change eisensteinToF4 ((2 : ℕ) : EisensteinZ2) = 0
    rw [map_natCast]
    exact f4_two_eq_zero
  have h4 : eisensteinToF4 4 = 0 := by
    change eisensteinToF4 ((4 : ℕ) : EisensteinZ2) = 0
    rw [map_natCast, show ((4 : ℕ) : GaloisField 2 2) = 2 * 2 by norm_num, f4_two_eq_zero,
      zero_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [liftM1, eisensteinToF4_inv3, h2, h4]

private lemma eisensteinToF4_diagEZ2 (c : GaloisField 2 2) :
    Matrix.map (diagEZ2 (teichEZ2 c)) eisensteinToF4 = !![c, 0, 0; 0, 1, 0; 0, 0, c ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagEZ2, eisensteinToF4_teichEZ2]

private lemma eisensteinToF4_smatEZ2 (t : GaloisField 2 2) :
    Matrix.map (smatEZ2 t) eisensteinToF4 = !![1, t, t ^ 2; 0, 1, 0; 0, 0, 1] := by
  by_cases ht : t = 0
  · subst ht; rw [smatEZ2_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · have ht3 : t ^ 3 = 1 := f4_cube_eq_one t ht
    have hp : Matrix.map (pMatEZ2 t) eisensteinToF4 = !![0, t, t ^ 2; 0, 0, 0; 0, 0, 0] := by
      rw [pMatEZ2, Matrix.map_mul, Matrix.map_mul, eisensteinToF4_diagEZ2, eisensteinToF4_liftM1,
        eisensteinToF4_diagEZ2]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · suffices h : t * (t ^ 2) ^ 2 = t ^ 2 by
          simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
        calc t * (t ^ 2) ^ 2 = t ^ 3 * t ^ 2 := by ring
          _ = t ^ 2 := by rw [ht3, one_mul]
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
    dsimp only [smatEZ2]
    simp only [ht, ↓reduceIte]
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub]
    have hp_ij := congrFun (congrFun hp i) j
    simp only [Matrix.map_apply] at hp_ij
    rw [hp_ij]
    fin_cases i <;> fin_cases j
    · simp [f4_neg_eq_self]
    · simp
    · simp
    · simp
    · simp [f4_neg_eq_self]
    · simp
    · simp
    · simp
    · simp [f4_neg_eq_self]

private lemma eisensteinToF4_borelMat22 (g : borelSL 2 2) :
    Matrix.map (borelMat22Hom g) eisensteinToF4 =
      !![g.1.1 0 0, (g.1.1 0 0)⁻¹ * g.1.1 1 0, g.1.1 1 0 ^ 2;
         0, 1, 0;
         0, 0, (g.1.1 0 0)⁻¹] := by
  have hb : g.1.1 0 1 = 0 := (mem_borelSL_iff g.1).mp g.2
  have hdet : g.1.1 0 0 * g.1.1 1 1 = 1 := by
    have hd := g.1.2; rw [Matrix.det_fin_two, hb, zero_mul, sub_zero] at hd; exact hd
  have ha_ne : g.1.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have ha_sq_inv : g.1.1 0 0 ^ 2 = (g.1.1 0 0)⁻¹ := (f4_inv_eq_sq _ ha_ne).symm
  have ha_inv_cube : (g.1.1 0 0)⁻¹ ^ 3 = 1 := by
    rw [inv_pow, f4_cube_eq_one _ ha_ne, inv_one]
  change Matrix.map (smatEZ2 ((g.1.1 0 0)⁻¹ * g.1.1 1 0) * diagEZ2 (teichEZ2 (g.1.1 0 0)))
      eisensteinToF4 = _
  rw [Matrix.map_mul, eisensteinToF4_smatEZ2, eisensteinToF4_diagEZ2]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · suffices h : ((g.1.1 0 0)⁻¹ * g.1.1 1 0) ^ 2 * (g.1.1 0 0)⁻¹ = g.1.1 1 0 ^ 2 by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, ha_sq_inv] using h
    calc ((g.1.1 0 0)⁻¹ * g.1.1 1 0) ^ 2 * (g.1.1 0 0)⁻¹
      _ = (g.1.1 0 0)⁻¹ ^ 3 * g.1.1 1 0 ^ 2 := by ring
      _ = g.1.1 1 0 ^ 2 := by rw [ha_inv_cube, one_mul]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, ha_sq_inv]

private lemma borel22_act_monomial (g : borelSL 2 2) (k : Fin 3) :
    (∑ i : Fin 3, eisensteinToF4 (borelMat22Hom g i k) • polyMonomial 2 2 2 i) =
      polyRep 2 2 2 g.1 (polyMonomial 2 2 2 k) := by
  have hb : g.1.1 0 1 = 0 := (mem_borelSL_iff g.1).mp g.2
  have hdet : g.1.1 0 0 * g.1.1 1 1 = 1 := by
    have hd := g.1.2; rw [Matrix.det_fin_two, hb, zero_mul, sub_zero] at hd; exact hd
  have ha_ne : g.1.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hd_eq : g.1.1 1 1 = (g.1.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  have ha2 : (g.1.1 0 0)⁻¹ ^ 2 = g.1.1 0 0 := by
    rw [f4_inv_eq_sq _ ha_ne]
    calc (g.1.1 0 0 ^ 2) ^ 2 = g.1.1 0 0 ^ 3 * g.1.1 0 0 := by ring
      _ = g.1.1 0 0 := by rw [f4_cube_eq_one _ ha_ne, one_mul]
  have ha_sq_inv : g.1.1 0 0 ^ 2 = (g.1.1 0 0)⁻¹ := (f4_inv_eq_sq _ ha_ne).symm
  have hinv : (g.1⁻¹).1 = !![(g.1.1 0 0)⁻¹, 0; g.1.1 1 0, g.1.1 0 0] := by
    have h0 : (g.1⁻¹).1 = !![g.1.1 1 1, -g.1.1 0 1; -g.1.1 1 0, g.1.1 0 0] := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
    rw [h0, hb, hd_eq, f4_neg_eq_self, f4_neg_eq_self]
  have hX0 : polyAlgHom 2 2 g.1 (X 0) = C (g.1.1 0 0)⁻¹ * X 0 := by
    rw [polyAlgHom_X_zero, hinv]; simp [MvPolynomial.smul_eq_C_mul]
  have hX1 : polyAlgHom 2 2 g.1 (X 1) = C (g.1.1 1 0) * X 0 + C (g.1.1 0 0) * X 1 := by
    rw [polyAlgHom_X_one, hinv]; simp [MvPolynomial.smul_eq_C_mul]
  have hred := eisensteinToF4_borelMat22 g
  have hentry : ∀ i j : Fin 3, eisensteinToF4 (borelMat22Hom g i j) =
      (!![g.1.1 0 0, (g.1.1 0 0)⁻¹ * g.1.1 1 0, g.1.1 1 0 ^ 2;
          0, 1, 0;
          0, 0, (g.1.1 0 0)⁻¹] : Matrix (Fin 3) (Fin 3) (GaloisField 2 2)) i j := fun i j ↦ by
    rw [← Matrix.map_apply (M := borelMat22Hom g) (f := eisensteinToF4), hred]
  have he00 : eisensteinToF4 (borelMat22Hom g 0 0) = g.1.1 0 0 := by simpa using hentry 0 0
  have he10 : eisensteinToF4 (borelMat22Hom g 1 0) = 0 := by simpa using hentry 1 0
  have he20 : eisensteinToF4 (borelMat22Hom g 2 0) = 0 := by simpa using hentry 2 0
  have he01 : eisensteinToF4 (borelMat22Hom g 0 1) = (g.1.1 0 0)⁻¹ * g.1.1 1 0 := by
    simpa using hentry 0 1
  have he11 : eisensteinToF4 (borelMat22Hom g 1 1) = 1 := by simpa using hentry 1 1
  have he21 : eisensteinToF4 (borelMat22Hom g 2 1) = 0 := by simpa using hentry 2 1
  have he02 : eisensteinToF4 (borelMat22Hom g 0 2) = g.1.1 1 0 ^ 2 := by simpa using hentry 0 2
  have he12 : eisensteinToF4 (borelMat22Hom g 1 2) = 0 := by simpa using hentry 1 2
  have he22 : eisensteinToF4 (borelMat22Hom g 2 2) = (g.1.1 0 0)⁻¹ := by
    simpa using hentry 2 2
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rw [Fin.sum_univ_three]
  rcases hk_cases with rfl | rfl | rfl
  · rw [he00, he10, he20]
    apply Subtype.ext
    have hlhs : ((((g.1.1 0 0) • polyMonomial 2 2 2 0 +
        (0 : GaloisField 2 2) • polyMonomial 2 2 2 1 +
        (0 : GaloisField 2 2) • polyMonomial 2 2 2 2 : PolySpace 2 2 2) :
        MvPolynomial (Fin 2) (GaloisField 2 2))) = C (g.1.1 0 0) * X 0 ^ 2 := by
      simp [polyMonomial_val, MvPolynomial.smul_eq_C_mul]
    have hrhs : ((polyRep 2 2 2 g.1 (polyMonomial 2 2 2 0) : PolySpace 2 2 2) :
        MvPolynomial (Fin 2) (GaloisField 2 2)) = (C (g.1.1 0 0)⁻¹ * X 0) ^ 2 := by
      simp only [polyRep_apply_val, polyMonomial_val, Fin.val_zero]
      rw [show (2 - 0 : ℕ) = 2 by decide, pow_zero, mul_one, map_pow, hX0]
    rw [hlhs, hrhs, mul_pow, ← MvPolynomial.C_pow, ha2]
  · rw [he01, he11, he21]
    apply Subtype.ext
    have hlhs : (((((g.1.1 0 0)⁻¹ * g.1.1 1 0) • polyMonomial 2 2 2 0 +
        (1 : GaloisField 2 2) • polyMonomial 2 2 2 1 +
        (0 : GaloisField 2 2) • polyMonomial 2 2 2 2 : PolySpace 2 2 2) :
        MvPolynomial (Fin 2) (GaloisField 2 2))) =
        C ((g.1.1 0 0)⁻¹ * g.1.1 1 0) * X 0 ^ 2 + X 0 * X 1 := by
      simp [polyMonomial_val, MvPolynomial.smul_eq_C_mul]
    have hrhs : ((polyRep 2 2 2 g.1 (polyMonomial 2 2 2 1) : PolySpace 2 2 2) :
        MvPolynomial (Fin 2) (GaloisField 2 2)) =
        (C (g.1.1 0 0)⁻¹ * X 0) * (C (g.1.1 1 0) * X 0 + C (g.1.1 0 0) * X 1) := by
      simp only [polyRep_apply_val, polyMonomial_val, Fin.val_one]
      rw [show (2 - 1 : ℕ) = 1 by decide, pow_one, pow_one, map_mul, hX0, hX1]
    have hCinv :
        (C (g.1.1 0 0)⁻¹ : MvPolynomial (Fin 2) (GaloisField 2 2)) * C (g.1.1 0 0) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha_ne, map_one]
    rw [hlhs, hrhs, map_mul]
    linear_combination -(X 0 * X 1) * hCinv
  · rw [he02, he12, he22]
    apply Subtype.ext
    have hlhs : ((((g.1.1 1 0 ^ 2) • polyMonomial 2 2 2 0 +
        (0 : GaloisField 2 2) • polyMonomial 2 2 2 1 +
        (g.1.1 0 0)⁻¹ • polyMonomial 2 2 2 2 : PolySpace 2 2 2) :
        MvPolynomial (Fin 2) (GaloisField 2 2))) =
        C (g.1.1 1 0 ^ 2) * X 0 ^ 2 + C (g.1.1 0 0)⁻¹ * X 1 ^ 2 := by
      simp [polyMonomial_val, MvPolynomial.smul_eq_C_mul]
    have hrhs : ((polyRep 2 2 2 g.1 (polyMonomial 2 2 2 2) : PolySpace 2 2 2) :
        MvPolynomial (Fin 2) (GaloisField 2 2)) =
        (C (g.1.1 1 0) * X 0 + C (g.1.1 0 0) * X 1) ^ 2 := by
      simp only [polyRep_apply_val, polyMonomial_val, Fin.val_two]
      rw [show (2 - 2 : ℕ) = 0 by decide, pow_zero, one_mul, map_pow, hX1]
    rw [hlhs, hrhs, add_pow_char, mul_pow, mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow,
      ha_sq_inv]

/-- $V_2(4)$ lifts to $\mathbb{Z}_2 \mathrm{SL}_2(4)$, refuting `Proposition \label{noplift}`
(`LiftingRepresentations.tex`, line 494). -/
theorem liftsToPadicInt_polyRepFp_two_two_two :
    LiftsToPadicInt 2 (polyRepFp 2 2 2) := by
  let B := borelSL 2 2
  let W := Fin 3 → EisensteinZ2
  let eFin : EisensteinZ2 ≃ₗ[ℤ_[2]] (Fin 2 → ℤ_[2]) :=
    { toFun := fun x ↦ ![x.1, x.2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      invFun := fun v ↦ ⟨v 0, v 1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  let bE : Module.Basis (Fin 2) ℤ_[2] EisensteinZ2 := (Pi.basisFun ℤ_[2] (Fin 2)).map eFin.symm
  have : Module.Free ℤ_[2] EisensteinZ2 := Module.Free.of_basis bE
  have : Module.Finite ℤ_[2] EisensteinZ2 := Module.Finite.of_basis bE
  have hFr : Module.Free ℤ_[2] W := inferInstance
  have hFn : Module.Finite ℤ_[2] W := inferInstance
  let φ0 : W →+ PolySpace 2 2 2 :=
    { toFun := fun w ↦ ∑ k : Fin 3, eisensteinToF4 (w k) • polyMonomial 2 2 2 k
      map_zero' := by
        change (∑ k : Fin 3, eisensteinToF4 (0 : EisensteinZ2) • polyMonomial 2 2 2 k) = 0
        simp only [map_zero, zero_smul, Finset.sum_const_zero]
      map_add' := fun u v ↦ by
        change (∑ k : Fin 3, eisensteinToF4 (u k + v k) • polyMonomial 2 2 2 k) =
          (∑ k : Fin 3, eisensteinToF4 (u k) • polyMonomial 2 2 2 k) +
          (∑ k : Fin 3, eisensteinToF4 (v k) • polyMonomial 2 2 2 k)
        simp only [map_add, add_smul, Finset.sum_add_distrib] }
  let Φ : QuotientModP 2 ℤ_[2] W →ₗ[ZMod 2] PolySpace 2 2 2 :=
    QuotientModP.liftAddHom 2 φ0
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rcases QuotientModP.mk_surjective 2 x with ⟨w, rfl⟩
    rw [QuotientModP.liftAddHom_mk] at hx
    have hcoeff : ∀ k : Fin 3, eisensteinToF4 (w k) = 0 := fun k ↦ by
      have hk := congrArg (fun u : PolySpace 2 2 2 ↦ (polyMonomialBasis 2 2 2).coord k u) hx
      simp only [φ0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_smul,
        ← polyMonomialBasis_apply, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, map_zero] at hk
      exact hk
    have hw : ∀ k : Fin 3, ∃ q : EisensteinZ2, (2 : ℤ_[2]) • q = w k := fun k ↦
      (mem_pTimesSubmodule_iff 2 _).mp ((eisensteinToF4_eq_zero_iff (w k)).mp (hcoeff k))
    choose q hq using hw
    rw [QuotientModP.mk_eq_zero_iff, mem_pTimesSubmodule_iff]
    exact ⟨q, funext fun k ↦ hq k⟩
  have hsurj : Function.Surjective Φ := by
    intro y
    have hy := polySpace_sum_repr 2 2 2 y
    have hex : ∀ k : Fin 3, ∃ w : EisensteinZ2,
        eisensteinToF4 w = (polyMonomialBasis 2 2 2).repr y k := fun k ↦
      eisensteinToF4_surjective _
    choose w hw using hex
    refine ⟨QuotientModP.mk 2 w, ?_⟩
    rw [QuotientModP.liftAddHom_mk]
    dsimp only [φ0, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp_rw [hw]; exact hy.symm
  let E : QuotientModP 2 ℤ_[2] W ≃ₗ[ZMod 2] PolySpace 2 2 2 :=
    LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have heq : ∀ (g : B) (x : QuotientModP 2 ℤ_[2] W),
      E (quotientPrimeRep 2 borelRep22EZ2 g x) = ((polyRepFp 2 2 2).comp B.subtype) g (E x) := by
    intro g x
    rcases QuotientModP.mk_surjective 2 x with ⟨w, rfl⟩
    rw [quotientPrimeRep_apply_mk]
    change E (QuotientModP.mk 2 ((borelMat22Hom g).mulVec w)) =
      polyRepFp 2 2 2 g.1 (E (QuotientModP.mk 2 w))
    have hE : ∀ q, E q = Φ q := fun _ ↦ rfl
    rw [hE, hE, QuotientModP.liftAddHom_mk, QuotientModP.liftAddHom_mk, polyRepFp_apply]
    dsimp only [φ0, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    calc (∑ i : Fin 3, eisensteinToF4 ((borelMat22Hom g).mulVec w i) • polyMonomial 2 2 2 i)
      _ = ∑ i : Fin 3, ∑ k : Fin 3,
            (eisensteinToF4 (borelMat22Hom g i k) * eisensteinToF4 (w k)) •
              polyMonomial 2 2 2 i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_smul]
      _ = ∑ k : Fin 3, eisensteinToF4 (w k) •
            (∑ i : Fin 3, eisensteinToF4 (borelMat22Hom g i k) • polyMonomial 2 2 2 i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, mul_comm]
      _ = ∑ k : Fin 3, eisensteinToF4 (w k) • polyRep 2 2 2 g.1 (polyMonomial 2 2 2 k) := by
          refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (borel22_act_monomial g k)
      _ = polyRep 2 2 2 g.1 (∑ k : Fin 3, eisensteinToF4 (w k) • polyMonomial 2 2 2 k) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ (map_smul (polyRep 2 2 2 g.1) _ _).symm
  have hB_lifts : LiftsToPadicInt 2 ((polyRepFp 2 2 2).comp B.subtype) := by
    rw [liftsToPadicInt_def]
    exact ⟨W, inferInstance, inferInstance, hFr, hFn, borelRep22EZ2, (isoRep_iff _ _).mpr ⟨E, heq⟩⟩
  have hNB : Subgroup.normalizer (unipotentSylow 2 2 (by decide) : Set (SL2 2 2)) = B := by
    change Subgroup.normalizer
      ((unipotentSylow 2 2 (by decide) : Subgroup (SL2 2 2)) : Set (SL2 2 2)) = B
    rw [unipotentSylow_coe, normalizer_unipotentSubgroup]
  let eNB : Subgroup.normalizer (unipotentSylow 2 2 (by decide) : Set (SL2 2 2)) ≃* B :=
    MulEquiv.subgroupCongr hNB
  have hN_lifts : LiftsToPadicInt 2
      ((polyRepFp 2 2 2).comp
        (Subgroup.normalizer (unipotentSylow 2 2 (by decide) : Set (SL2 2 2))).subtype) := by
    rw [liftsToPadicInt_def] at hB_lifts ⊢
    obtain ⟨W', _, _, _, _, ρW', hIso⟩ := hB_lifts
    refine ⟨W', inferInstance, inferInstance, inferInstance, inferInstance,
      ρW'.comp eNB.toMonoidHom, ?_⟩
    obtain ⟨e⟩ := (isoRep_def _ _).mp hIso
    rw [isoRep_def]
    refine ⟨Representation.Equiv.mk e.toLinearEquiv fun g ↦ LinearMap.ext fun x ↦ ?_⟩
    rcases QuotientModP.mk_surjective 2 x with ⟨w, rfl⟩
    change e (quotientPrimeRep 2 (ρW'.comp eNB.toMonoidHom) g (QuotientModP.mk 2 w)) =
      ((polyRepFp 2 2 2).comp _) g (e (QuotientModP.mk 2 w))
    rw [quotientPrimeRep_apply_mk]
    simpa [quotientPrimeRep_apply_mk, eNB] using
      LinearMap.congr_fun (e.isIntertwining' (eNB g)) (QuotientModP.mk 2 w)
  exact (liftsToPadicInt_iff_res_normalizer_of_ti_sylow (unipotentSylow 2 2 (by decide))
    (unipotentSylow_ti 2 2 (by decide)) (polyRepFp 2 2 2)).mpr hN_lifts

/-- $V_2(4)$ lifts to $\mathbb{Q}_2 \mathrm{SL}_2(4)$. -/
theorem liftsToPadic_polyRepFp_two_two_two :
    LiftsToPadic 2 (polyRepFp 2 2 2) :=
  liftsToPadic_of_liftsToPadicInt liftsToPadicInt_polyRepFp_two_two_two

/-- $V_2(4)$ lifts to $(\mathbb{Z}/2^s\mathbb{Z}) \mathrm{SL}_2(4)$ for every $s \ge 1$. -/
theorem liftsModPow_polyRepFp_two_two_two (s : ℕ) (hs : 1 ≤ s) :
    LiftsModPow 2 s (polyRepFp 2 2 2) :=
  liftsToPadicInt_implies_liftsModPow liftsToPadicInt_polyRepFp_two_two_two s hs

end PrimeDegCharTwoFour

end Papers.arxiv_2411_16379
