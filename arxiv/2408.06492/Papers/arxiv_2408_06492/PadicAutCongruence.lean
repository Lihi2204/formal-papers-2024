module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2408_06492.PadicAutHaar
public import Papers.arxiv_2408_06492.Operators
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Rank-1 $\mathbb{Z}_p$ Unit Orbits and Congruence Subgroups $U_l(H)$

Rank-1 $\mathbb{Z}_p$ unit orbit Haar measure (Section 2.1.4, Example L1885) and congruence
subgroups $U_l(H) \trianglelefteq \mathrm{Aut}(H)$ with their exact block decomposition and
index formula (`\label{lem:sublemmaexpression2}`, L2511 & L3033)
from Nikita Lvov, *A Random Walk on the Category of Finite Abelian $p$-groups*
(`arXiv:2408.06492v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_06492.haarProb_autOrbit_padicInt_single`
* `Papers.arxiv_2408_06492.congruenceAutSubgroup`
* `Papers.arxiv_2408_06492.index_congruenceAutSubgroup`
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Rank-1 $\mathbb{Z}_p$ Unit Orbit Measure -/

section PadicIntSingleOrbit

private lemma haarProb_padicInt_span_pow {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (haarProb ℤ_[p]).real ((Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p]) =
      ((p : ℝ) ^ n)⁻¹ := by
  let U : AddSubgroup ℤ_[p] := (PadicInt.toZModPow (p := p) n).toAddMonoidHom.ker
  have hU_open : IsOpen (U : Set ℤ_[p]) :=
    (PadicInt.continuous_toZModPow n).isOpen_preimage {0} (isOpen_discrete _)
  have hsurj : Surjective (PadicInt.toZModPow (p := p) n).toAddMonoidHom := fun z ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(k : ℤ_[p]), map_intCast (PadicInt.toZModPow n) k⟩
  have hind : U.index = p ^ n := by
    rw [AddSubgroup.index,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv,
      Nat.card_zmod]
  have hset : ((Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p]) =
      ((0 : ℤ_[p]) + ·) '' (U : Set ℤ_[p]) := by
    ext y
    simp only [SetLike.mem_coe, zero_add, image_id', U, AddMonoidHom.mem_ker,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, PadicInt.toZModPow_eq_zero_iff_dvd,
      Ideal.mem_span_singleton]
  rw [hset, haarProb_real_coset_of_isOpen hU_open 0, hind, Nat.cast_pow]

/-- Example (L1885): For nonzero $x \in \mathbb{Z}_p$, the Haar probability of the unit orbit
$\mathbb{Z}_p^\times \cdot x$ equals $\frac{p - 1}{p} |\mathbb{Z}_p / (x)|^{-1}$. -/
theorem haarProb_autOrbit_padicInt_single {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) :
    (haarProb ℤ_[p]).real (MulAction.orbit ℤ_[p]ˣ x) =
      ((p : ℝ) - 1) / p * (Nat.card (ℤ_[p] ⧸ Ideal.span {x}) : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  let n : ℕ := x.valuation
  have horb : MulAction.orbit ℤ_[p]ˣ x =
      ((Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p]) \
        ((Ideal.span {(p : ℤ_[p]) ^ (n + 1)} : Ideal ℤ_[p]) : Set ℤ_[p]) := by
    ext y
    simp only [MulAction.mem_orbit_iff, Units.smul_def, smul_eq_mul, Set.mem_sdiff,
      SetLike.mem_coe, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      have hu0 : (u : ℤ_[p]) ≠ 0 := u.ne_zero
      have hux : (u : ℤ_[p]) * x ≠ 0 := mul_ne_zero hu0 hx
      have hval : ((u : ℤ_[p]) * x).valuation = n := by
        rw [PadicInt.valuation_mul hu0 hx, PadicInt.valuation_eq_zero_of_isUnit u.isUnit, zero_add]
      refine ⟨?_, ?_⟩
      · rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hux n, hval]
      · intro hdvd
        have hle := (PadicInt.mem_span_pow_iff_le_valuation _ hux (n + 1)).mp
          (Ideal.mem_span_singleton.mpr hdvd)
        omega
    · rintro ⟨hd1, hd2⟩
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact hd2 (dvd_zero _)
      have hyn : n ≤ y.valuation :=
        (PadicInt.mem_span_pow_iff_le_valuation y hy0 n).mp (Ideal.mem_span_singleton.mpr hd1)
      have hyn1 : ¬ n + 1 ≤ y.valuation := fun h ↦
        hd2 (Ideal.mem_span_singleton.mp
          ((PadicInt.mem_span_pow_iff_le_valuation y hy0 (n + 1)).mpr h))
      have hval_eq : y.valuation = n := by omega
      let uy : ℤ_[p]ˣ := PadicInt.unitCoeff hy0
      let ux : ℤ_[p]ˣ := PadicInt.unitCoeff hx
      refine ⟨uy * ux⁻¹, ?_⟩
      have hy_spec : y = (uy : ℤ_[p]) * (p : ℤ_[p]) ^ n := by
        rw [← hval_eq]; exact PadicInt.unitCoeff_spec hy0
      have hx_spec : x = (ux : ℤ_[p]) * (p : ℤ_[p]) ^ n := PadicInt.unitCoeff_spec hx
      calc
        ((uy * ux⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * x =
            ((uy : ℤ_[p]) * ((ux⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * ((ux : ℤ_[p]) * (p : ℤ_[p]) ^ n) := by
          rw [Units.val_mul, ← hx_spec]
        _ = (uy : ℤ_[p]) * ((((ux⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (ux : ℤ_[p])) * (p : ℤ_[p]) ^ n) := by
          ring
        _ = y := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, ← hy_spec]
  have hsub : ((Ideal.span {(p : ℤ_[p]) ^ (n + 1)} : Ideal ℤ_[p]) : Set ℤ_[p]) ⊆
      ((Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p]) := by
    intro y hy
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hy ⊢
    exact (pow_dvd_pow (p : ℤ_[p]) (Nat.le_succ n)).trans hy
  have hmeas : MeasurableSet
      ((Ideal.span {(p : ℤ_[p]) ^ (n + 1)} : Ideal ℤ_[p]) : Set ℤ_[p]) := by
    have hset : ((Ideal.span {(p : ℤ_[p]) ^ (n + 1)} : Ideal ℤ_[p]) : Set ℤ_[p]) =
        (PadicInt.toZModPow (p := p) (n + 1)) ⁻¹' {0} := by
      ext y; simp [PadicInt.toZModPow_eq_zero_iff_dvd, Ideal.mem_span_singleton]
    rw [hset]
    exact ((PadicInt.continuous_toZModPow (n + 1)).isOpen_preimage {0}
      (isOpen_discrete _)).measurableSet
  rw [horb, Measure.real_def, measure_sdiff hsub hmeas.nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _),
    ← Measure.real_def, ← Measure.real_def, haarProb_padicInt_span_pow n,
    haarProb_padicInt_span_pow (n + 1), PadicInt.natCard_quotient_span hx, Nat.cast_pow]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [pow_succ]
  field_simp [hp0]
  ring

end PadicIntSingleOrbit

/-! ### 2. Congruence Subgroups $U_l(H) \trianglelefteq \mathrm{Aut}(H)$ and Exact Index -/

section CongruenceSubgroups

lemma exists_pow_nsmul_eq_zero_group0 {p : ℕ} [Fact p.Prime] (G : X0 p) :
    ∃ r : ℕ, ∀ g : Group0 G, (p ^ r) • g = 0 := by
  refine ⟨G.part.1, fun g ↦ ?_⟩
  have hord : addOrderOf g ∣ p ^ G.part.1 := by
    rw [← natCard_group0 Fact.out G, Nat.card_eq_fintype_card]
    exact addOrderOf_dvd_card
  obtain ⟨m, hm⟩ := hord
  rw [hm, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]

private lemma prod_padicInt_pow_smul_mem {p k : ℕ} [Fact p.Prime] (H : Xk p k) {l : ℕ}
    (hl : ∀ g : Group0 H.tors, (p ^ l) • g = 0) (x : GroupK H) :
    x ∈ ((p : ℤ_[p]) ^ l • (⊤ : Submodule ℤ_[p] (GroupK H))) ↔
      x.1 = 0 ∧ ∀ i : Fin k, (p : ℤ_[p]) ^ l ∣ x.2 i := by
  constructor
  · rintro ⟨w, _, rfl⟩
    refine ⟨?_, fun i ↦ ⟨w.2 i, rfl⟩⟩
    change ((p : ℤ_[p]) ^ l) • w.1 = 0
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hl w.1]
  · rintro ⟨hx1, hx2⟩
    choose y hy using hx2
    refine ⟨(0, y), Submodule.mem_top, Prod.ext ?_ (funext fun i ↦ (hy i).symm)⟩
    change ((p : ℤ_[p]) ^ l) • (0 : Group0 H.tors) = x.1
    rw [smul_zero, hx1]

/-- The $l$-th congruence subgroup
$U_l(H) = \{ \alpha \in \mathrm{Aut}_{\mathbb{Z}_p}(\mathrm{GroupK}\,H) \mid
\forall x, \alpha(x) - x \in p^l \mathrm{GroupK}\,H \}$. -/
noncomputable def congruenceAutSubgroup (p k : ℕ) [Fact p.Prime] (H : Xk p k) (l : ℕ) :
    Subgroup (GroupK H ≃ₗ[ℤ_[p]] GroupK H) where
  carrier := {α | ∀ x : GroupK H, ∃ y : GroupK H, α x - x = ((p : ℤ_[p]) ^ l) • y}
  one_mem' x := ⟨0, by simp⟩
  mul_mem' {α β} hα hβ x := by
    obtain ⟨y₁, hy₁⟩ := hα (β x)
    obtain ⟨y₂, hy₂⟩ := hβ x
    refine ⟨y₁ + y₂, ?_⟩
    have hmul : (α * β) x - x = (α (β x) - β x) + (β x - x) := by
      change α (β x) - x = _; abel
    rw [hmul, hy₁, hy₂, smul_add]
  inv_mem' {α} hα x := by
    obtain ⟨y, hy⟩ := hα (α.symm x)
    refine ⟨-y, ?_⟩
    have hinv : α⁻¹ x - x = -(α (α.symm x) - α.symm x) := by
      change α.symm x - x = -(α (α.symm x) - α.symm x)
      rw [α.apply_symm_apply]; abel
    rw [hinv, hy, smul_neg]

@[simp, grind =]
lemma mem_congruenceAutSubgroup {p k : ℕ} [Fact p.Prime] {H : Xk p k} {l : ℕ}
    {α : GroupK H ≃ₗ[ℤ_[p]] GroupK H} :
    α ∈ congruenceAutSubgroup p k H l ↔
      ∀ x : GroupK H, ∃ y : GroupK H, α x - x = ((p : ℤ_[p]) ^ l) • y := by rfl

instance instNormalCongruenceAutSubgroup (p k : ℕ) [Fact p.Prime] (H : Xk p k) (l : ℕ) :
    (congruenceAutSubgroup p k H l).Normal where
  conj_mem α hα γ x := by
    obtain ⟨y, hy⟩ := hα (γ⁻¹ x)
    refine ⟨γ y, ?_⟩
    have hmul : (γ * α * γ⁻¹) x - x = γ (α (γ⁻¹ x) - γ⁻¹ x) := by
      change γ (α (γ.symm x)) - x = γ (α (γ.symm x) - γ.symm x)
      rw [map_sub, γ.apply_symm_apply]
    rw [hmul, hy, map_smul]

private lemma linearEquiv_torsion_fst {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H) (g : Group0 H.tors) :
    (α (g, 0)).2 = 0 := by
  obtain ⟨m, hm⟩ := isAddPGroup_group0 H.tors g
  have hzero : α ((p ^ m) • (g, (0 : Fin k → ℤ_[p]))) = 0 := by
    have hgm : (p ^ m) • (g, (0 : Fin k → ℤ_[p])) = 0 :=
      Prod.ext hm (smul_zero (p ^ m))
    rw [hgm, map_zero]
  rw [map_nsmul] at hzero
  have hsnd : (p ^ m) • (α (g, 0)).2 = 0 := congr_arg Prod.snd hzero
  have hp0 : (p : ℤ_[p]) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  refine funext fun i ↦ ?_
  have hi := congr_fun hsnd i
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_pow] at hi
  exact (mul_eq_zero.mp hi).resolve_left hp0

/-- Torsion automorphism component of a $\mathbb{Z}_p$-linear automorphism of `GroupK H`. -/
noncomputable def autTorsOfAutGroupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H) : Group0 H.tors ≃+ Group0 H.tors where
  toFun g := (α (g, 0)).1
  invFun g := (α.symm (g, 0)).1
  left_inv g := by
    change (α.symm ((α (g, 0)).1, 0)).1 = g
    have hpair : ((α (g, 0)).1, (0 : Fin k → ℤ_[p])) = α (g, 0) :=
      Prod.ext rfl (linearEquiv_torsion_fst H α g).symm
    rw [hpair, α.symm_apply_apply]
  right_inv g := by
    change (α ((α.symm (g, 0)).1, 0)).1 = g
    have hpair : ((α.symm (g, 0)).1, (0 : Fin k → ℤ_[p])) = α.symm (g, 0) :=
      Prod.ext rfl (linearEquiv_torsion_fst H α.symm g).symm
    rw [hpair, α.apply_symm_apply]
  map_add' a b := by
    have h : (a + b, (0 : Fin k → ℤ_[p])) = (a, 0) + (b, 0) :=
      Prod.ext rfl (add_zero 0).symm
    rw [h, map_add]; rfl

private noncomputable def autFreeLinEquivOfAutGroupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H) : (Fin k → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin k → ℤ_[p]) :=
  let f : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] (Fin k → ℤ_[p]) :=
    { toFun := fun v ↦ (α (0, v)).2
      map_add' := fun u v ↦ by
        have h : ((0 : Group0 H.tors), u + v) = (0, u) + (0, v) :=
          Prod.ext (add_zero 0).symm rfl
        rw [h, map_add]; rfl
      map_smul' := fun c v ↦ by
        have h : ((0 : Group0 H.tors), c • v) = c • (0, v) :=
          Prod.ext (smul_zero c).symm rfl
        rw [h, map_smul]; rfl }
  let g : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] (Fin k → ℤ_[p]) :=
    { toFun := fun v ↦ (α.symm (0, v)).2
      map_add' := fun u v ↦ by
        have h : ((0 : Group0 H.tors), u + v) = (0, u) + (0, v) :=
          Prod.ext (add_zero 0).symm rfl
        rw [h, map_add]; rfl
      map_smul' := fun c v ↦ by
        have h : ((0 : Group0 H.tors), c • v) = c • (0, v) :=
          Prod.ext (smul_zero c).symm rfl
        rw [h, map_smul]; rfl }
  have hcomp_fg : f.comp g = LinearMap.id := LinearMap.ext fun v ↦ by
    change (α (0, (α.symm (0, v)).2)).2 = v
    have hdiff : α.symm (0, v) = ((α.symm (0, v)).1, 0) + (0, (α.symm (0, v)).2) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    have hfst : α ((α.symm (0, v)).1, 0) = ((α ((α.symm (0, v)).1, 0)).1, 0) :=
      Prod.ext rfl (linearEquiv_torsion_fst H α _)
    have hα := congr_arg α hdiff
    rw [α.apply_symm_apply, map_add, hfst] at hα
    have hsnd := congr_arg Prod.snd hα
    simpa only [Prod.snd_add, zero_add] using hsnd.symm
  have hcomp_gf : g.comp f = LinearMap.id := LinearMap.ext fun v ↦ by
    change (α.symm (0, (α (0, v)).2)).2 = v
    have hdiff : α (0, v) = ((α (0, v)).1, 0) + (0, (α (0, v)).2) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    have hfst : α.symm ((α (0, v)).1, 0) = ((α.symm ((α (0, v)).1, 0)).1, 0) :=
      Prod.ext rfl (linearEquiv_torsion_fst H α.symm _)
    have hα := congr_arg α.symm hdiff
    rw [α.symm_apply_apply, map_add, hfst] at hα
    have hsnd := congr_arg Prod.snd hα
    simpa only [Prod.snd_add, zero_add] using hsnd.symm
  LinearEquiv.ofLinearMap f g hcomp_fg hcomp_gf

/-- Free-part $GL_k(\mathbb{Z}_p)$ matrix component of a $\mathbb{Z}_p$-linear automorphism of
`GroupK H`. -/
noncomputable def autFreeMatrixOfAutGroupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H) :
    Matrix.GeneralLinearGroup (Fin k) ℤ_[p] :=
  Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (autFreeLinEquivOfAutGroupK H α))

private lemma autFreeMatrixOfAutGroupK_mulVec {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H) (v : Fin k → ℤ_[p]) :
    ((autFreeMatrixOfAutGroupK H α : Matrix (Fin k) (Fin k) ℤ_[p])).mulVec v = (α (0, v)).2 := by
  have h := congr_arg
    (fun f : LinearMap.GeneralLinearGroup ℤ_[p] (Fin k → ℤ_[p]) ↦
      (f : (Fin k → ℤ_[p]) → (Fin k → ℤ_[p])) v)
    (Matrix.GeneralLinearGroup.toLin.apply_symm_apply
      (LinearMap.GeneralLinearGroup.ofLinearEquiv (autFreeLinEquivOfAutGroupK H α)))
  rw [Matrix.GeneralLinearGroup.coe_toLin] at h
  exact h

private lemma autTorsOfAutGroupK_mul {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (α β : GroupK H ≃ₗ[ℤ_[p]] GroupK H) :
    autTorsOfAutGroupK H (α * β) =
      (autTorsOfAutGroupK H β).trans (autTorsOfAutGroupK H α) := by
  refine AddEquiv.ext fun g ↦ ?_
  change (α (β (g, 0))).1 = (α ((β (g, 0)).1, 0)).1
  have hpair : β (g, 0) = ((β (g, 0)).1, 0) :=
    Prod.ext rfl (linearEquiv_torsion_fst H β g)
  rw [← hpair]

private lemma autFreeMatrixOfAutGroupK_mul {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (α β : GroupK H ≃ₗ[ℤ_[p]] GroupK H) :
    autFreeMatrixOfAutGroupK H (α * β) =
      autFreeMatrixOfAutGroupK H α * autFreeMatrixOfAutGroupK H β := by
  refine Units.ext (Matrix.ext_of_mulVec_single fun j ↦ ?_)
  rw [Matrix.GeneralLinearGroup.coe_mul, ← mulVec_mulVec,
    autFreeMatrixOfAutGroupK_mulVec, autFreeMatrixOfAutGroupK_mulVec,
    autFreeMatrixOfAutGroupK_mulVec]
  have hsplit : β (0, Pi.single j 1) =
      ((β (0, Pi.single j 1)).1, 0) + (0, (β (0, Pi.single j 1)).2) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  have hfst : α ((β (0, Pi.single j 1)).1, 0) =
      ((α ((β (0, Pi.single j 1)).1, 0)).1, 0) :=
    Prod.ext rfl (linearEquiv_torsion_fst H α _)
  change (α (β (0, Pi.single j 1))).2 = (α (0, (β (0, Pi.single j 1)).2)).2
  conv_lhs => rw [hsplit, map_add, hfst, Prod.snd_add, zero_add]

/-- Construct a $\mathbb{Z}_p$-linear automorphism of `GroupK H` from its torsion automorphism,
free-to-torsion shear homomorphism, and $GL_k(\mathbb{Z}_p)$ matrix component. -/
noncomputable def buildAutGroupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (αT : Group0 H.tors ≃+ Group0 H.tors) (τ : Fin k → Group0 H.tors)
    (A : Matrix.GeneralLinearGroup (Fin k) ℤ_[p]) : GroupK H ≃ₗ[ℤ_[p]] GroupK H :=
  let αTL := (padicLinearEquivEquivAddEquiv (isAddPGroup_group0 H.tors)).symm αT
  let τL : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] Group0 H.tors :=
    { toFun := fun v ↦ ∑ i : Fin k, v i • τ i
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [mul_smul, Finset.smul_sum] }
  let AL : (Fin k → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin k → ℤ_[p]) :=
    (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv
  let toFun : GroupK H →ₗ[ℤ_[p]] GroupK H :=
    { toFun := fun x ↦ (αTL x.1 + τL x.2, AL x.2)
      map_add' := fun x y ↦ Prod.ext (by simp [map_add]; abel) (map_add AL x.2 y.2)
      map_smul' := fun c x ↦ Prod.ext (by simp [map_smul, smul_add]) (map_smul AL c x.2) }
  let invFun : GroupK H →ₗ[ℤ_[p]] GroupK H :=
    { toFun := fun y ↦ (αTL.symm (y.1 - τL (AL.symm y.2)), AL.symm y.2)
      map_add' := fun x y ↦ Prod.ext
        (by simp [map_add, map_sub]; abel) (map_add AL.symm x.2 y.2)
      map_smul' := fun c x ↦ Prod.ext
        (by simp [map_smul, map_sub, smul_sub]) (map_smul AL.symm c x.2) }
  LinearEquiv.ofLinearMap toFun invFun
    (LinearMap.ext fun y ↦ Prod.ext (by simp [toFun, invFun]) (AL.apply_symm_apply y.2))
    (LinearMap.ext fun x ↦ Prod.ext (by simp [toFun, invFun]) (AL.symm_apply_apply x.2))

@[simp]
lemma buildAutGroupK_apply {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (αT : Group0 H.tors ≃+ Group0 H.tors) (τ : Fin k → Group0 H.tors)
    (A : Matrix.GeneralLinearGroup (Fin k) ℤ_[p]) (x : GroupK H) :
    buildAutGroupK H αT τ A x =
      ((padicLinearEquivEquivAddEquiv (isAddPGroup_group0 H.tors)).symm αT x.1 +
          ∑ i : Fin k, x.2 i • τ i,
        (A : Matrix (Fin k) (Fin k) ℤ_[p]).mulVec x.2) := by
  refine Prod.ext rfl ?_
  change ((Matrix.GeneralLinearGroup.toLin A :
    (Fin k → ℤ_[p]) → (Fin k → ℤ_[p])) x.2) = _
  rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply]

lemma autTors_buildAutGroupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (αT : Group0 H.tors ≃+ Group0 H.tors) (τ : Fin k → Group0 H.tors)
    (A : Matrix.GeneralLinearGroup (Fin k) ℤ_[p]) :
    autTorsOfAutGroupK H (buildAutGroupK H αT τ A) = αT := by
  refine AddEquiv.ext fun g ↦ ?_
  change (padicLinearEquivEquivAddEquiv (isAddPGroup_group0 H.tors)).symm αT g +
      ∑ i : Fin k, (0 : ℤ_[p]) • τ i = αT g
  simp

lemma autTau_buildAutGroupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (αT : Group0 H.tors ≃+ Group0 H.tors) (τ : Fin k → Group0 H.tors)
    (A : Matrix.GeneralLinearGroup (Fin k) ℤ_[p]) (i : Fin k) :
    (buildAutGroupK H αT τ A (0, Pi.single i 1)).1 = τ i := by
  change (padicLinearEquivEquivAddEquiv (isAddPGroup_group0 H.tors)).symm αT 0 +
      ∑ j : Fin k, (Pi.single (M := fun _ ↦ ℤ_[p]) i 1 j) • τ j = τ i
  rw [map_zero, zero_add, Finset.sum_eq_single i
    (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, zero_smul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_smul]

lemma autFreeMatrix_buildAutGroupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (αT : Group0 H.tors ≃+ Group0 H.tors) (τ : Fin k → Group0 H.tors)
    (A : Matrix.GeneralLinearGroup (Fin k) ℤ_[p]) :
    autFreeMatrixOfAutGroupK H (buildAutGroupK H αT τ A) = A := by
  refine Units.ext (Matrix.ext_of_mulVec_single fun j ↦ ?_)
  rw [autFreeMatrixOfAutGroupK_mulVec]
  change ((Matrix.GeneralLinearGroup.toLin A :
      (Fin k → ℤ_[p]) → (Fin k → ℤ_[p])) (Pi.single j 1)) =
    (A : Matrix (Fin k) (Fin k) ℤ_[p]).mulVec (Pi.single j 1)
  rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply]

lemma pi_eq_sum_single {R : Type*} [Semiring R] {k : ℕ} (v : Fin k → R) :
    v = ∑ j : Fin k, v j • Pi.single (M := fun _ ↦ R) j 1 := funext fun r ↦ by
  rw [Finset.sum_apply]
  change v r = ∑ j : Fin k, v j * Pi.single (M := fun _ ↦ R) j 1 r
  rw [Finset.sum_eq_single r (fun j _ hjr ↦ by rw [Pi.single_eq_of_ne hjr.symm, mul_zero])
    (fun hr ↦ absurd (Finset.mem_univ r) hr), Pi.single_eq_same, mul_one]

lemma eq_buildAutGroupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H) :
    α = buildAutGroupK H (autTorsOfAutGroupK H α) (fun i ↦ (α (0, Pi.single i 1)).1)
      (autFreeMatrixOfAutGroupK H α) := by
  refine LinearEquiv.ext fun ⟨g, v⟩ ↦ Prod.ext ?_ ?_
  · have hsum : (g, v) = (g, (0 : Fin k → ℤ_[p])) +
        ∑ i : Fin k, v i • ((0 : Group0 H.tors), Pi.single (M := fun _ ↦ ℤ_[p]) i 1) := by
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      rw [Prod.snd_add, zero_add, Prod.snd_sum]
      exact pi_eq_sum_single v
    have hleft := congr_arg α hsum
    rw [map_add, map_sum] at hleft
    simp_rw [map_smul] at hleft
    have hfst := congr_arg Prod.fst hleft
    rw [Prod.fst_add, Prod.fst_sum] at hfst
    simpa [buildAutGroupK, autTorsOfAutGroupK] using hfst
  · have hsplit : (g, v) = (g, 0) + (0, v) := Prod.ext (add_zero g).symm (zero_add v).symm
    have hfst : (α (g, 0)).2 = 0 := linearEquiv_torsion_fst H α g
    have hsnd : (α (g, v)).2 = (α (0, v)).2 := by
      conv_lhs => rw [hsplit, map_add, Prod.snd_add, hfst, zero_add]
    rw [hsnd, ← autFreeMatrixOfAutGroupK_mulVec H α v]
    change _ = (Matrix.GeneralLinearGroup.toLin (autFreeMatrixOfAutGroupK H α) :
      (Fin k → ℤ_[p]) → (Fin k → ℤ_[p])) v
    rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply]

lemma dvd_sub_one_of_map_eq_one {p k l : ℕ} [Fact p.Prime]
    {B : Matrix.GeneralLinearGroup (Fin k) ℤ_[p]}
    (hB : Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l) B = 1) (i j : Fin k) :
    (p : ℤ_[p]) ^ l ∣
      ((B : Matrix (Fin k) (Fin k) ℤ_[p]) i j - (1 : Matrix (Fin k) (Fin k) ℤ_[p]) i j) := by
  rw [← neg_sub, dvd_neg, ← PadicInt.toZModPow_eq_iff_dvd_sub]
  have hmat := ((Matrix.GeneralLinearGroup.ext_iff _ _).mp hB) i j
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_one,
    Matrix.one_apply] at hmat
  rw [hmat, Matrix.one_apply]
  split_ifs <;> simp

lemma apply_of_coords_eq {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H) (hT : autTorsOfAutGroupK H α = AddEquiv.refl _)
    (htau : ∀ i : Fin k, (α (0, Pi.single i 1)).1 = 0) (x : GroupK H) :
    α x = (x.1, (autFreeMatrixOfAutGroupK H α : Matrix (Fin k) (Fin k) ℤ_[p]).mulVec x.2) := by
  have hval := LinearEquiv.congr_fun (eq_buildAutGroupK H α) x
  rw [hT] at hval
  refine Prod.ext (by simpa [buildAutGroupK, htau] using congr_arg Prod.fst hval) ?_
  have h2 := congr_arg Prod.snd hval
  change (α x).2 = (Matrix.GeneralLinearGroup.toLin (autFreeMatrixOfAutGroupK H α) :
    (Fin k → ℤ_[p]) → (Fin k → ℤ_[p])) x.2 at h2
  rwa [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply] at h2

lemma mem_congruenceAutSubgroup_iff_coords {p k : ℕ} [Fact p.Prime] {H : Xk p k} {l : ℕ}
    (hl : ∀ g : Group0 H.tors, (p ^ l) • g = 0) (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H) :
    α ∈ congruenceAutSubgroup p k H l ↔
      autTorsOfAutGroupK H α = AddEquiv.refl _ ∧
        (∀ i : Fin k, (α (0, Pi.single i 1)).1 = 0) ∧
        Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l)
          (autFreeMatrixOfAutGroupK H α) = 1 := by
  constructor
  · intro hα
    have hcoord : ∀ x : GroupK H,
        (α x).1 = x.1 ∧ ∀ j : Fin k, (p : ℤ_[p]) ^ l ∣ (α x).2 j - x.2 j := fun x ↦ by
      obtain ⟨y, hy⟩ := hα x
      have hmem : α x - x ∈ ((p : ℤ_[p]) ^ l • (⊤ : Submodule ℤ_[p] (GroupK H))) :=
        ⟨y, Submodule.mem_top, hy.symm⟩
      rw [prod_padicInt_pow_smul_mem H hl] at hmem
      exact ⟨sub_eq_zero.mp hmem.1, hmem.2⟩
    refine ⟨AddEquiv.ext fun g ↦ (hcoord (g, 0)).1,
      fun i ↦ (hcoord (0, Pi.single i 1)).1, ?_⟩
    rw [Matrix.GeneralLinearGroup.ext_iff]
    intro i j
    rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
    have hdvd := (hcoord (0, Pi.single j 1)).2 i
    rw [← autFreeMatrixOfAutGroupK_mulVec H α (Pi.single j 1), Matrix.mulVec_single_one,
      Matrix.col_apply] at hdvd
    change (p : ℤ_[p]) ^ l ∣
      ((autFreeMatrixOfAutGroupK H α : Matrix (Fin k) (Fin k) ℤ_[p]) i j -
        Pi.single (M := fun _ ↦ ℤ_[p]) j 1 i) at hdvd
    have hdvd' : (p : ℤ_[p]) ^ l ∣
        ((1 : Matrix (Fin k) (Fin k) ℤ_[p]) i j -
          (autFreeMatrixOfAutGroupK H α : Matrix (Fin k) (Fin k) ℤ_[p]) i j) := by
      rw [Matrix.one_apply, ← neg_sub]
      refine dvd_neg.mpr ?_
      simpa [Pi.single_apply, eq_comm] using hdvd
    rw [(PadicInt.toZModPow_eq_iff_dvd_sub l).mpr hdvd']
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  · rintro ⟨hT, htau, hGL⟩ x
    have hsplit : α x - x =
        (0, (autFreeMatrixOfAutGroupK H α : Matrix (Fin k) (Fin k) ℤ_[p]).mulVec x.2 - x.2) := by
      rw [apply_of_coords_eq H α hT htau x]
      exact Prod.ext (sub_self x.1) rfl
    have hmem : α x - x ∈ ((p : ℤ_[p]) ^ l • (⊤ : Submodule ℤ_[p] (GroupK H))) := by
      rw [hsplit, prod_padicInt_pow_smul_mem H hl]
      refine ⟨rfl, fun i ↦ ?_⟩
      change (p : ℤ_[p]) ^ l ∣
        ((autFreeMatrixOfAutGroupK H α : Matrix (Fin k) (Fin k) ℤ_[p]).mulVec x.2 - x.2) i
      have hvec :
          ((autFreeMatrixOfAutGroupK H α : Matrix (Fin k) (Fin k) ℤ_[p]).mulVec x.2 - x.2) i =
            ∑ j : Fin k,
              ((autFreeMatrixOfAutGroupK H α : Matrix (Fin k) (Fin k) ℤ_[p]) i j -
                (1 : Matrix (Fin k) (Fin k) ℤ_[p]) i j) * x.2 j := by
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hvec]
      refine Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (dvd_sub_one_of_map_eq_one hGL i j) _
    obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists (M := GroupK H) _ _ _).mp hmem
    exact ⟨y, hy.symm⟩

private lemma map_padicInt_toZModPow_GL_surjective {p k l : ℕ} [Fact p.Prime] (hl : 1 ≤ l) :
    Surjective (Matrix.GeneralLinearGroup.map (n := Fin k) (PadicInt.toZModPow (p := p) l)) := by
  intro B
  let A : Matrix (Fin k) (Fin k) ℤ_[p] := fun i j ↦ ((B i j).val : ℤ_[p])
  have hmap : (PadicInt.toZModPow (p := p) l).mapMatrix A = B := by
    ext i j
    change PadicInt.toZModPow l ((B i j).val : ℤ_[p]) = B i j
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hdet_unit_mod : IsUnit (PadicInt.toZModPow (p := p) l A.det) := by
    rw [RingHom.map_det, hmap]
    exact (Matrix.isUnit_iff_isUnit_det (B : Matrix (Fin k) (Fin k) (ZMod (p ^ l)))).mp B.isUnit
  have hdet_unit : IsUnit A.det := by
    by_contra hnu
    rw [PadicInt.not_isUnit_iff_dvd] at hnu
    have hp1 : p ∣ p ^ l := dvd_pow_self p (by omega)
    have hz : (ZMod.castHom hp1 (ZMod p)) (PadicInt.toZModPow l A.det) = 0 := by
      have hcast : (ZMod.castHom hp1 (ZMod p)).comp (PadicInt.toZModPow (p := p) l) =
          PadicInt.toZMod := by
        ext x
        change ZMod.cast (PadicInt.toZModPow l x) = PadicInt.toZMod x
        exact PadicInt.cast_toZModPow_eq_toZMod (by omega) x
      have h0 : PadicInt.toZMod A.det = 0 := (PadicInt.toZMod_eq_zero_iff_dvd A.det).mpr hnu
      rw [← RingHom.comp_apply, hcast, h0]
    have hunit_p : IsUnit ((0 : ZMod p)) := hz ▸ hdet_unit_mod.map (ZMod.castHom hp1 (ZMod p))
    have : Nontrivial (ZMod p) := ⟨⟨1, 0, by simp⟩⟩
    exact not_isUnit_zero hunit_p
  refine ⟨Matrix.GeneralLinearGroup.mk'' A hdet_unit, ?_⟩
  rw [Matrix.GeneralLinearGroup.ext_iff]
  intro i j
  change PadicInt.toZModPow l (A i j) = B i j
  rw [show A i j = ((B i j).val : ℤ_[p]) from rfl, map_natCast, ZMod.natCast_zmod_val]

/-- Lemma (`\label{lem:sublemmaexpression2}`, L2511 / L2751 / L3033): For $l \ge 1$ such that
$p^l$ annihilates $H_{\mathrm{tors}}$, `congruenceAutSubgroup p k H l` has finite index equal to
$|\mathrm{Aut}(H_{\mathrm{tors}})| \cdot |H_{\mathrm{tors}}|^k \cdot
|\mathrm{GL}_k(\mathbb{Z}/p^l\mathbb{Z})|$. -/
theorem index_congruenceAutSubgroup {p k l : ℕ} [Fact p.Prime] (H : Xk p k) (hl1 : 1 ≤ l)
    (hl : ∀ g : Group0 H.tors, (p ^ l) • g = 0) :
    (congruenceAutSubgroup p k H l).index =
      Nat.card (Group0 H.tors ≃+ Group0 H.tors) * (Nat.card (Group0 H.tors)) ^ k *
        Nat.card (Matrix.GeneralLinearGroup (Fin k) (ZMod (p ^ l))) := by
  let Q := (Group0 H.tors ≃+ Group0 H.tors) × (Fin k → Group0 H.tors) ×
    Matrix.GeneralLinearGroup (Fin k) (ZMod (p ^ l))
  let φ : (GroupK H ≃ₗ[ℤ_[p]] GroupK H) → Q := fun α ↦
    (autTorsOfAutGroupK H α, (fun i ↦ (α (0, Pi.single i 1)).1,
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l)
        (autFreeMatrixOfAutGroupK H α)))
  have hsurj : Surjective φ := by
    rintro ⟨αT, τ, B⟩
    obtain ⟨A, hA⟩ := map_padicInt_toZModPow_GL_surjective (p := p) (k := k) hl1 B
    refine ⟨buildAutGroupK H αT τ A, ?_⟩
    refine Prod.ext (autTors_buildAutGroupK H αT τ A) (Prod.ext ?_ ?_)
    · ext i; exact congr_arg (fun g : Group0 H.tors ↦ g.val _) (autTau_buildAutGroupK H αT τ A i)
    · change Matrix.GeneralLinearGroup.map (PadicInt.toZModPow l)
        (autFreeMatrixOfAutGroupK H (buildAutGroupK H αT τ A)) = B
      rw [autFreeMatrix_buildAutGroupK, hA]
  have hfib : ∀ α β : GroupK H ≃ₗ[ℤ_[p]] GroupK H,
      φ α = φ β ↔ α⁻¹ * β ∈ congruenceAutSubgroup p k H l := by
    intro α β
    have hmulT : autTorsOfAutGroupK H (α⁻¹ * β) =
        (autTorsOfAutGroupK H β).trans (autTorsOfAutGroupK H α).symm := by
      have h := autTorsOfAutGroupK_mul H α (α⁻¹ * β)
      rw [← mul_assoc, mul_inv_cancel, one_mul] at h
      refine AddEquiv.ext fun g ↦ (autTorsOfAutGroupK H α).injective ?_
      change ((autTorsOfAutGroupK H (α⁻¹ * β)).trans (autTorsOfAutGroupK H α)) g =
        (autTorsOfAutGroupK H α) ((autTorsOfAutGroupK H α).symm ((autTorsOfAutGroupK H β) g))
      rw [← h, AddEquiv.apply_symm_apply]
    have hmulA : autFreeMatrixOfAutGroupK H (α⁻¹ * β) =
        (autFreeMatrixOfAutGroupK H α)⁻¹ * autFreeMatrixOfAutGroupK H β := by
      have h := autFreeMatrixOfAutGroupK_mul H α (α⁻¹ * β)
      rw [← mul_assoc, mul_inv_cancel, one_mul] at h
      exact eq_inv_mul_of_mul_eq h.symm
    have hT_iff : autTorsOfAutGroupK H (α⁻¹ * β) = AddEquiv.refl _ ↔
        autTorsOfAutGroupK H α = autTorsOfAutGroupK H β := by
      rw [hmulT]
      constructor
      · intro h
        refine AddEquiv.ext fun g ↦ ?_
        have h' := congr_arg (fun e : Group0 H.tors ≃+ Group0 H.tors ↦ e g) h
        change (autTorsOfAutGroupK H α).symm ((autTorsOfAutGroupK H β) g) = g at h'
        exact (autTorsOfAutGroupK H α).eq_symm_apply.mp h'.symm
      · intro h
        refine AddEquiv.ext fun g ↦ ?_
        change (autTorsOfAutGroupK H α).symm ((autTorsOfAutGroupK H β) g) = g
        rw [← h, AddEquiv.symm_apply_apply]
    have hGL_iff : Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l)
          (autFreeMatrixOfAutGroupK H (α⁻¹ * β)) = 1 ↔
        Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l)
            (autFreeMatrixOfAutGroupK H α) =
          Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l)
            (autFreeMatrixOfAutGroupK H β) := by
      rw [hmulA, map_mul, map_inv, inv_mul_eq_one]
    have hstep : Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l)
          (autFreeMatrixOfAutGroupK H (α⁻¹ * β)) = 1 →
        ∀ i : Fin k, (β (0, Pi.single i 1)).1 =
          (autTorsOfAutGroupK H α) ((α⁻¹ * β) (0, Pi.single i 1)).1 +
            (α (0, Pi.single i 1)).1 := by
      intro hγGL i
      let γ : GroupK H ≃ₗ[ℤ_[p]] GroupK H := α⁻¹ * β
      let v : Fin k → ℤ_[p] := (γ (0, Pi.single i 1)).2
      have hv_eq : v =
          ((autFreeMatrixOfAutGroupK H γ : Matrix (Fin k) (Fin k) ℤ_[p]).mulVec (Pi.single i 1)) :=
        (autFreeMatrixOfAutGroupK_mulVec H γ (Pi.single i 1)).symm
      have hdvd : ∀ j : Fin k, (p : ℤ_[p]) ^ l ∣ (v j - if j = i then 1 else 0) := fun j ↦ by
        rw [hv_eq, Matrix.mulVec_single_one, Matrix.col_apply]
        simpa [Matrix.one_apply] using dvd_sub_one_of_map_eq_one hγGL j i
      have hsplit : γ (0, Pi.single i 1) =
          ((γ (0, Pi.single i 1)).1, (0 : Fin k → ℤ_[p])) +
            ∑ j : Fin k, v j • ((0 : Group0 H.tors), Pi.single (M := fun _ ↦ ℤ_[p]) j 1) := by
        refine Prod.ext (by simp [Prod.fst_sum]) ?_
        rw [Prod.snd_add, zero_add, Prod.snd_sum]
        exact pi_eq_sum_single v
      have hαβ : (β (0, Pi.single i 1)).1 = (α (γ (0, Pi.single i 1))).1 := by
        change _ = (α (α.symm (β (0, Pi.single i 1)))).1
        rw [α.apply_symm_apply]
      rw [hsplit, map_add, map_sum, Prod.fst_add, Prod.fst_sum] at hαβ
      have hterm : ∀ j : Fin k,
          (α (v j • ((0 : Group0 H.tors), Pi.single j 1))).1 =
            (if j = i then (α (0, Pi.single i 1)).1 else 0) := fun j ↦ by
        rw [map_smul, Prod.smul_fst]
        obtain ⟨q, hq⟩ := hdvd j
        have hsub0 : (v j - if j = i then 1 else 0) • (α (0, Pi.single j 1)).1 = 0 := by
          rw [hq, mul_comm, mul_smul]
          change q • (((p : ℤ_[p]) ^ l) • (α (0, Pi.single j 1)).1) = 0
          rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hl _, smul_zero]
        have hveq : v j • (α (0, Pi.single j 1)).1 =
            (if j = i then (1 : ℤ_[p]) else 0) • (α (0, Pi.single j 1)).1 :=
          sub_eq_zero.mp (by rw [← sub_smul]; exact hsub0)
        rw [hveq]
        split_ifs with hji
        · subst hji; rw [one_smul]
        · rw [zero_smul]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hαβ
      exact hαβ
    rw [mem_congruenceAutSubgroup_iff_coords hl, hT_iff, hGL_iff]
    constructor
    · intro hφ
      have h1 : autTorsOfAutGroupK H α = autTorsOfAutGroupK H β := congr_arg Prod.fst hφ
      have h2 : (fun i ↦ (α (0, Pi.single i 1)).1) = (fun i ↦ (β (0, Pi.single i 1)).1) :=
        congr_arg (fun q : Q ↦ q.2.1) hφ
      have h3 : Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l)
            (autFreeMatrixOfAutGroupK H α) =
          Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l)
            (autFreeMatrixOfAutGroupK H β) := congr_arg (fun q : Q ↦ q.2.2) hφ
      refine ⟨h1, fun i ↦ ?_, h3⟩
      have hs := hstep (hGL_iff.mpr h3) i
      rw [← congr_fun h2 i] at hs
      simpa using hs.symm
    · rintro ⟨h1, h2, h3⟩
      refine Prod.ext h1 (Prod.ext (funext fun i ↦ ?_) h3)
      have hs := hstep (hGL_iff.mpr h3) i
      rw [h2 i, map_zero, zero_add] at hs
      exact hs.symm
  let ψ : ((GroupK H ≃ₗ[ℤ_[p]] GroupK H) ⧸ congruenceAutSubgroup p k H l) → Q :=
    Quotient.lift φ fun α β h ↦ (hfib α β).mpr (QuotientGroup.leftRel_apply.mp h)
  have hψ_inj : Injective ψ := by
    refine Quotient.ind₂' fun α β h ↦ Quotient.sound' ?_
    exact QuotientGroup.leftRel_apply.mpr ((hfib α β).mp h)
  have hψ_surj : Surjective ψ := fun q ↦
    let ⟨α, hα⟩ := hsurj q
    ⟨QuotientGroup.mk α, hα⟩
  rw [Subgroup.index, Nat.card_congr (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩), Nat.card_prod,
    Nat.card_prod, Nat.card_pi, Finset.prod_const, Finset.card_fin, mul_assoc]

end CongruenceSubgroups


end Papers.arxiv_2408_06492
