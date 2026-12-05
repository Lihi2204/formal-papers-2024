module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shripad Garge, Uday Bhaskar Sharma, "A
   Frobenius-Type Formula for Compact Lie Groups", arXiv:2410.12282,
   https://arxiv.org/abs/2410.12282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12282.FCGroupStructure
public import Papers.arxiv_2410_12282.FiniteGroups
public import Papers.arxiv_2410_12282.TorusCharacters

import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.RepresentationTheory.Compact.DegreeSum
import TauCeti.RepresentationTheory.Compact.PeterWeyl
import TauCeti.RepresentationTheory.Continuous.Schur
import TauCeti.RepresentationTheory.Continuous.Transport
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-!
# Frobenius-Type Formula for Compact Lie FC Groups

Formalization of Lemma 4.1 (`\label{LemSnFin}`) and Theorem 1.2 (Section 4) of Garge and Sharma
(`arXiv:2410.12282`) under standard Lean axioms:
1. External product `IrrepClass ℂ A × (Fin k → ℤ) ≃ IrrepClass ℂ (A × CompactTorus k)` and the
   product Frobenius limit (`frobenius_formula_finite_prod_compactTorus`).
2. Surjective quotient pullback on `IrrepClass`, intrinsic central-torus weight characterization
   of `fcQuotientIrrepBall`, Haar commutator-fiber decomposition, central-character orthogonality,
   and Theorem 1.2 (`frobenius_formula_fc_quotient`, `exists_fc_structure_frobenius_formula`) for
   every `g₀ : G`.

## Main declarations

* `Papers.«arxiv-2410.12282».prodTorusIrrepEquiv`,
  `Papers.«arxiv-2410.12282».prodTorusIrrepBall`,
  `Papers.«arxiv-2410.12282».frobenius_formula_finite_prod_compactTorus`: Lemma 4.1 (`A × T`).
* `Papers.«arxiv-2410.12282».quotientPullbackIrrepClass`,
  `Papers.«arxiv-2410.12282».connectedTorusProdIrrepBall`,
  `Papers.«arxiv-2410.12282».card_connectedTorusProdIrrepBall`,
  `Papers.«arxiv-2410.12282».frobenius_formula_connectedTorus_prod_finite`: pullback and
  connected-torus product formula.
* `Papers.«arxiv-2410.12282».fcQuotientIrrepBall`,
  `Papers.«arxiv-2410.12282».mem_fcQuotientIrrepBall_iff`,
  `Papers.«arxiv-2410.12282».frobenius_formula_fc_quotient`,
  `Papers.«arxiv-2410.12282».exists_fc_structure_frobenius_formula`: Theorem 1.2 for compact Lie
  FC groups.
* `Papers.«arxiv-2410.12282».exists_fc_structure_frobenius_formula_circle_prod_perm_three`:
  non-abelian disconnected positive-dimensional witness `Circle × Equiv.Perm (Fin 3)`.

## Source correspondence

* `main.tex` (`arXiv:2410.12282`):
  * Section 4, Lemma 4.1 (`lines 379–401`): `frobenius_formula_finite_prod_compactTorus`,
    `frobenius_formula_connectedTorus_prod_finite`.
  * Section 1, Theorem 1.2 (`lines 124–128`) and Section 4 (`lines 426–470`):
    `frobenius_formula_fc_quotient`, `exists_fc_structure_frobenius_formula`.
  * Section 3, Remark 3.3 (`line 226`) witness `S¹ × S₃`:
    `exists_fc_structure_frobenius_formula_circle_prod_perm_three`.

-/

public section

namespace Papers.arxiv_2410_12282

open Filter Function MeasureTheory TauCeti TopologicalGroup Topology
open scoped ContDiff Manifold commutatorElement

section SchurAndCentralHelpers

private noncomputable def congrToRepEquiv {𝕜 G V W : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : V ≃L[𝕜] W) (π : ContRepresentation 𝕜 G V) :
    π.toRepresentation.Equiv (ContinuousLinearEquiv.congr e π).toRepresentation :=
  let φ := π.congrEquiv e
  Representation.Equiv.mk φ.toContinuousLinearEquiv.toLinearEquiv fun g ↦
    LinearMap.ext fun v ↦ congr($(φ.isIntertwining g) v)

private lemma central_rep_eq_smul_one {G : Type*} [Group G] [TopologicalSpace G]
    (M : IrrepModel ℂ G) {z : G} (hz : z ∈ Subgroup.center G) :
    M.rep z = (((M.dim : ℂ)⁻¹ * ContRepresentation.character M.rep M.continuous_rep z) •
      (1 : EuclideanSpace ℂ (Fin M.dim) →L[ℂ] EuclideanSpace ℂ (Fin M.dim))) := by
  have hd_ne : (Module.finrank ℂ (EuclideanSpace ℂ (Fin M.dim)) : ℂ) ≠ 0 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; exact Nat.cast_ne_zero.mpr M.dim_pos.ne'
  let f : ContIntertwiningMap M.rep M.rep :=
    ⟨M.rep z, fun g ↦ by
      change M.rep z * M.rep g = M.rep g * M.rep z
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g]⟩
  have hschur := M.rep.eq_finrank_inv_mul_trace_smul_id_of_isIrreducible hd_ne M.isIrreducible f
  change f.toContinuousLinearMap = _
  rw [hschur, ContRepresentation.character_apply, finrank_euclideanSpace, Fintype.card_fin]; rfl

private lemma smul_one_eq_iff {G : Type*} [Group G] [TopologicalSpace G] (M : IrrepModel ℂ G)
    (c₁ c₂ : ℂ) :
    (c₁ • (1 : EuclideanSpace ℂ (Fin M.dim) →L[ℂ] EuclideanSpace ℂ (Fin M.dim))) = c₂ • 1 ↔
      c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  let v₀ : EuclideanSpace ℂ (Fin M.dim) := M.basis ⟨0, M.dim_pos⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖v₀‖ = 1 := M.basis.orthonormal.1 ⟨0, M.dim_pos⟩; simp [h0] at hn
  exact smul_left_injective ℂ hv₀_ne (by simpa [smul_apply, one_apply_eq_self] using congr($h v₀))

/-- For an irreducible continuous representation model `M` of `H` and `n ∈ Subgroup.center H`,
`χ_M(n) = M.dim` if and only if `M.rep n = 1`. -/
theorem character_eq_dim_iff_rep_eq_one {H : Type*} [Group H] [TopologicalSpace H]
    (M : IrrepModel ℂ H) {n : H} (hn : n ∈ Subgroup.center H) :
    ContRepresentation.character M.rep M.continuous_rep n = (M.dim : ℂ) ↔ M.rep n = 1 := by
  have hd_ne : (M.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr M.dim_pos.ne'
  refine ⟨fun hchar ↦ ?_, fun hrep ↦ ?_⟩
  · rw [central_rep_eq_smul_one M hn, hchar, inv_mul_cancel₀ hd_ne, one_smul]
  · rw [ContRepresentation.character_apply, hrep]
    change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin M.dim)) LinearMap.id = (M.dim : ℂ)
    rw [LinearMap.trace_id, finrank_euclideanSpace, Fintype.card_fin]

/-- Orthogonality sum for any multiplicative character `ψ : N →* ℂ` of a finite group `N`. -/
theorem sum_central_char_eq {N : Type*} [Group N] [Fintype N] (ψ : N →* ℂ) :
    (∑ n : N, ψ n) = if ∀ n : N, ψ n = 1 then (Nat.card N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, Nat.card_eq_fintype_card]
  · push Not at h; obtain ⟨n₀, hn₀⟩ := h
    have hmul : ψ n₀ * ∑ n : N, ψ n = ∑ n : N, ψ n := by
      rw [Finset.mul_sum]; simp_rw [← map_mul]
      exact Fintype.sum_bijective (n₀ * ·) (Group.mulLeft_bijective n₀) _ _ fun _ ↦ rfl
    have hsub : (ψ n₀ - 1) * ∑ n : N, ψ n = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hn₀)

end SchurAndCentralHelpers

section ExternalTorusProduct

private noncomputable def torusCharScalar (k : ℕ) (m : Fin k → ℤ) (t : CompactTorus k) : ℂ :=
  ∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j))

private lemma torusCharScalar_one (k : ℕ) (m : Fin k → ℤ) : torusCharScalar k m 1 = 1 := by
  simp [torusCharScalar]

private lemma torusCharScalar_mul (k : ℕ) (m : Fin k → ℤ) (t₁ t₂ : CompactTorus k) :
    torusCharScalar k m (t₁ * t₂) = torusCharScalar k m t₁ * torusCharScalar k m t₂ := by
  simp only [torusCharScalar, Pi.mul_apply, toAdd_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma norm_torusCharScalar (k : ℕ) (m : Fin k → ℤ) (t : CompactTorus k) :
    ‖torusCharScalar k m t‖ = 1 := by
  rw [torusCharScalar, norm_prod]
  exact Finset.prod_eq_one fun j _ ↦ by rw [fourier_apply, Circle.norm_coe]

private lemma continuous_torusCharScalar (k : ℕ) (m : Fin k → ℤ) :
    Continuous (torusCharScalar k m) :=
  continuous_finsetProd Finset.univ fun j _ ↦
    (fourier (T := (1 : ℝ)) (m j)).continuous.comp (continuous_toAdd.comp (continuous_apply j))

private lemma torusCharScalar_injective (k : ℕ) : Function.Injective (torusCharScalar k) := by
  intro m₁ m₂ h; ext j
  refine fourier_injective (T := (1 : ℝ)) one_ne_zero (ContinuousMap.ext fun x ↦ ?_)
  have hx := congrFun h (Pi.mulSingle j (Multiplicative.ofAdd x))
  have hs : ∀ m, torusCharScalar k m (Pi.mulSingle j (Multiplicative.ofAdd x)) =
      fourier (T := (1 : ℝ)) (m j) x := fun m ↦ by
    rw [torusCharScalar, Finset.prod_eq_single j
      (fun l _ hlj ↦ by simp [Pi.mulSingle_eq_of_ne hlj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
  rwa [hs m₁, hs m₂] at hx

private noncomputable def twistRep {A : Type*} [Group A] [TopologicalSpace A] {k : ℕ}
    (η : IrrepClass ℂ A) (m : Fin k → ℤ) :
    ContRepresentation ℂ (A × CompactTorus k) (EuclideanSpace ℂ (Fin (IrrepClass.model η).dim)) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun p ↦ torusCharScalar k m p.2 • (IrrepClass.model η).rep p.1
      map_one' := by simp [torusCharScalar_one]
      map_mul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [torusCharScalar_mul, map_mul, smul_smul, mul_comm] }

private lemma continuous_twistRep {A : Type*} [Group A] [TopologicalSpace A] {k : ℕ}
    (η : IrrepClass ℂ A) (m : Fin k → ℤ) : Continuous (twistRep η m) :=
  ((continuous_torusCharScalar k m).comp continuous_snd).smul
    ((IrrepClass.model η).continuous_rep.comp continuous_fst)

private lemma isUnitary_twistRep {A : Type*} [Group A] [TopologicalSpace A] {k : ℕ}
    (η : IrrepClass ℂ A) (m : Fin k → ℤ) : ContRepresentation.IsUnitary (twistRep η m) :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun p v ↦ by
    change ‖torusCharScalar k m p.2 • (IrrepClass.model η).rep p.1 v‖ = ‖v‖
    rw [norm_smul, norm_torusCharScalar, one_mul]
    exact (IrrepClass.model η).isUnitary.norm_map _ v

private lemma isIrreducible_twistRep {A : Type*} [Group A] [TopologicalSpace A] {k : ℕ}
    (η : IrrepClass ℂ A) (m : Fin k → ℤ) : (twistRep η m).toRepresentation.IsIrreducible :=
  OrderIso.isSimpleOrder_iff
    { toFun := fun (W : Subrepresentation (twistRep η m).toRepresentation) ↦
        ⟨W.toSubmodule, fun a v hv ↦ by
          have ha := W.apply_mem_toSubmodule (a, 1) hv
          change torusCharScalar k m 1 • (IrrepClass.model η).rep a v ∈ W.toSubmodule at ha
          rwa [torusCharScalar_one, one_smul] at ha⟩
      invFun := fun W ↦ ⟨W.toSubmodule, fun p v hv ↦
        W.toSubmodule.smul_mem (torusCharScalar k m p.2) (W.apply_mem_toSubmodule p.1 hv)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    |>.mpr (IrrepClass.model η).isIrreducible

/-- Twisted irreducible unitary representation model on `A × CompactTorus k` acting on the carrier
of `IrrepClass.model η` via `(a, t) ↦ (∏ j, fourier (m j) (t j)) • η(a)`. -/
noncomputable def twistIrrepModel {A : Type*} [Group A] [TopologicalSpace A] {k : ℕ}
    (η : IrrepClass ℂ A) (m : Fin k → ℤ) : IrrepModel ℂ (A × CompactTorus k) :=
  ⟨(IrrepClass.model η).dim, twistRep η m, continuous_twistRep η m, isUnitary_twistRep η m,
    isIrreducible_twistRep η m⟩

private lemma exists_irrepClass_prodTorus {A : Type*} [Group A] [TopologicalSpace A] {k : ℕ}
    (η : IrrepClass ℂ A) (m : Fin k → ℤ) :
    ∃ (i : IrrepClass ℂ (A × CompactTorus k))
      (e : EuclideanSpace ℂ (Fin (IrrepClass.model η).dim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (IrrepClass.model i).dim)),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv (twistRep η m) =
        (IrrepClass.model i).rep :=
  (isIrrepSkeleton_model ℂ (A × CompactTorus k)).exists_congr_eq (IrrepClass.model η).dim
    (twistRep η m) (continuous_twistRep η m) (isUnitary_twistRep η m) (isIrreducible_twistRep η m)

/-- Unitary equivalence class of `twistIrrepModel η m` in `IrrepClass ℂ (A × CompactTorus k)`. -/
noncomputable def prodTorusIrrepClass {A : Type*} [Group A] [TopologicalSpace A] {k : ℕ}
    (η : IrrepClass ℂ A) (m : Fin k → ℤ) : IrrepClass ℂ (A × CompactTorus k) :=
  (exists_irrepClass_prodTorus η m).choose

private lemma model_prodTorusIrrepClass_equiv {A : Type*} [Group A] [TopologicalSpace A] {k : ℕ}
    (η : IrrepClass ℂ A) (m : Fin k → ℤ) :
    Nonempty ((twistRep η m).toRepresentation.Equiv
      (IrrepClass.model (prodTorusIrrepClass η m)).rep.toRepresentation) := by
  obtain ⟨e, he⟩ := (exists_irrepClass_prodTorus η m).choose_spec
  have hc := congrToRepEquiv e.toContinuousLinearEquiv (twistRep η m); rw [he] at hc; exact ⟨hc⟩

/-- Pointwise character formula for `prodTorusIrrepClass η m`. -/
theorem character_prodTorusIrrepClass_apply {A : Type*} [Group A] [TopologicalSpace A] {k : ℕ}
    (η : IrrepClass ℂ A) (m : Fin k → ℤ) (p : A × CompactTorus k) :
    ContRepresentation.character (IrrepClass.model (prodTorusIrrepClass η m)).rep
        (IrrepClass.model (prodTorusIrrepClass η m)).continuous_rep p =
      ContRepresentation.character (IrrepClass.model η).rep
          (IrrepClass.model η).continuous_rep p.1 *
        ∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (p.2 j)) := by
  obtain ⟨φ⟩ := model_prodTorusIrrepClass_equiv η m
  rw [ContRepresentation.coe_character, (congrFun (Representation.char_iso φ) p).symm]
  change LinearMap.trace ℂ _
      (torusCharScalar k m p.2 • ((IrrepClass.model η).rep p.1).toLinearMap) = _
  rw [map_smul, smul_eq_mul, mul_comm, ← ContRepresentation.character_apply]; rfl

/-- Dimension of `prodTorusIrrepClass η m` equals the dimension of `η`. -/
@[simp] theorem dim_prodTorusIrrepClass {A : Type*} [Group A] [TopologicalSpace A] {k : ℕ}
    (η : IrrepClass ℂ A) (m : Fin k → ℤ) :
    (IrrepClass.model (prodTorusIrrepClass η m)).dim = (IrrepClass.model η).dim := by
  have hc := character_irrepClass_model_one (prodTorusIrrepClass η m)
  rw [character_prodTorusIrrepClass_apply] at hc
  have h1 : (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j)
      (Multiplicative.toAdd ((1 : CompactTorus k) j))) = 1 := by simp
  simp only [Prod.fst_one, Prod.snd_one, h1, mul_one, character_irrepClass_model_one] at hc
  exact_mod_cast hc.symm

/-- Bijectivity of `(η, m) ↦ prodTorusIrrepClass η m` onto `IrrepClass ℂ (A × CompactTorus k)`. -/
theorem prodTorusIrrepClass_bijective (A : Type*) [Group A] [TopologicalSpace A] (k : ℕ) :
    Function.Bijective (Function.uncurry (prodTorusIrrepClass (A := A) (k := k))) := by
  constructor
  · rintro ⟨η₁, m₁⟩ ⟨η₂, m₂⟩ h; dsimp only [Function.uncurry] at h
    obtain ⟨φ₁⟩ := model_prodTorusIrrepClass_equiv η₁ m₁
    obtain ⟨φ₂⟩ := model_prodTorusIrrepClass_equiv η₂ m₂
    have hEq : (twistRep η₁ m₁).toRepresentation.Equiv (twistRep η₂ m₂).toRepresentation := by
      rw [h] at φ₁; exact φ₁.trans φ₂.symm
    have hη : η₁ = η₂ := irrepClass_eq_of_nonempty_repEquiv
      ⟨Representation.Equiv.mk hEq.toLinearEquiv fun a ↦ LinearMap.ext fun v ↦ by
        have hv := congr($(hEq.toIntertwiningMap.isIntertwining' (a, 1)) v)
        change hEq.toLinearEquiv (torusCharScalar k m₁ 1 • (IrrepClass.model η₁).rep a v) =
          torusCharScalar k m₂ 1 • (IrrepClass.model η₂).rep a (hEq.toLinearEquiv v) at hv
        rwa [torusCharScalar_one, torusCharScalar_one, one_smul, one_smul] at hv⟩
    subst hη
    refine Prod.ext rfl (torusCharScalar_injective k (funext fun t ↦ ?_))
    have hc := congrArg (fun c ↦ ContRepresentation.character (IrrepClass.model c).rep
      (IrrepClass.model c).continuous_rep ((1 : A), t)) h
    simp only [character_prodTorusIrrepClass_apply, character_irrepClass_model_one] at hc
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (IrrepClass.model η₁).dim_pos.ne') hc
  · intro i; let M := IrrepClass.model i
    have hcent : ∀ t : CompactTorus k, ((1 : A), t) ∈ Subgroup.center (A × CompactTorus k) :=
      fun t ↦ Subgroup.mem_center_iff.mpr fun ⟨_, s⟩ ↦ Prod.ext (by simp) (mul_comm s t)
    let c : CompactTorus k → ℂ := fun t ↦
      (M.dim : ℂ)⁻¹ * ContRepresentation.character M.rep M.continuous_rep (1, t)
    have hrep_t : ∀ t, M.rep (1, t) = c t • 1 := fun t ↦ central_rep_eq_smul_one M (hcent t)
    have hc_one : c 1 = 1 :=
      (smul_one_eq_iff M _ _).mp (by rw [← hrep_t 1, one_smul]; exact map_one M.rep)
    have hc_mul : ∀ t₁ t₂, c (t₁ * t₂) = c t₁ * c t₂ := fun t₁ t₂ ↦
      (smul_one_eq_iff M _ _).mp <| by
      rw [← hrep_t (t₁ * t₂), show ((1 : A), t₁ * t₂) = ((1 : A), t₁) * (1, t₂) by simp,
        map_mul, hrep_t t₁, hrep_t t₂]; ext v; simp [smul_smul, mul_comm]
    have hc_norm : ∀ t, ‖c t‖ = 1 := fun t ↦ by
      let v₀ := M.basis ⟨0, M.dim_pos⟩
      have hv₀ : ‖v₀‖ = 1 := M.basis.orthonormal.1 ⟨0, M.dim_pos⟩
      have hu := M.isUnitary.norm_map (1, t) v₀
      rwa [hrep_t t, smul_apply, one_apply_eq_self, norm_smul, hv₀, mul_one] at hu
    have hc_cont : Continuous c := continuous_const.mul
      ((ContRepresentation.character M.rep M.continuous_rep).continuous.comp
        (continuous_const.prodMk continuous_id))
    let πT : ContRepresentation ℂ (CompactTorus k) ℂ := ContRepresentation.ofMonoidHom
      { toFun := fun t ↦ c t • (1 : ℂ →L[ℂ] ℂ), map_one' := by simp [hc_one]
        map_mul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [hc_mul]; ring }
    have hπT_unit : ContRepresentation.IsUnitary πT :=
      (ContRepresentation.isUnitary_iff_norm_map _).mpr fun t z ↦ by
        change ‖c t • z‖ = ‖z‖; rw [norm_smul, hc_norm t, one_mul]
    have hπT_irr : πT.toRepresentation.IsIrreducible := by
      have hlin : πT.toRepresentation = Representation.ofLinearCharacter
          { toFun := fun t ↦ Units.mk0 (c t) fun h0 ↦ by simpa [h0] using hc_norm t
            map_one' := Units.ext hc_one, map_mul' := fun _ _ ↦ Units.ext (hc_mul _ _) } :=
        MonoidHom.ext fun t ↦ LinearMap.ext fun z ↦ by
          change (c t • (1 : ℂ →L[ℂ] ℂ)) z = _; simp [Representation.ofLinearCharacter_apply]
      rw [hlin]; infer_instance
    let e1 := IrrepModel.oneDimensionalEquiv (𝕜 := ℂ)
    obtain ⟨jT, uT, huT⟩ := (isIrrepSkeleton_model ℂ (CompactTorus k)).exists_congr_eq 1
      (ContinuousLinearEquiv.congr e1.toContinuousLinearEquiv πT)
      (ContinuousLinearEquiv.continuous_congr _ (hc_cont.smul continuous_const))
      (hπT_unit.congr e1) (ContinuousLinearEquiv.isIrreducible_congr _ hπT_irr)
    obtain ⟨m, rfl⟩ := torusIrrepClass_surjective k jT
    have hc_eq : ∀ t, c t = torusCharScalar k m t := fun t ↦ by
      have hcharT := character_torusIrrepClass_apply k m t
      have h1 := congrToRepEquiv e1.toContinuousLinearEquiv πT
      have h2 : (ContinuousLinearEquiv.congr e1.toContinuousLinearEquiv πT).toRepresentation.Equiv
          (IrrepClass.model (torusIrrepClass k m)).rep.toRepresentation := by
        have hc := congrToRepEquiv uT.toContinuousLinearEquiv
          (ContinuousLinearEquiv.congr e1.toContinuousLinearEquiv πT); rwa [huT] at hc
      rw [ContRepresentation.coe_character,
        ← congrFun (Representation.char_iso (h1.trans h2)) t] at hcharT
      change LinearMap.trace ℂ ℂ (c t • LinearMap.id) = _ at hcharT
      simpa [torusCharScalar, LinearMap.trace_id] using hcharT
    let πA : ContRepresentation ℂ A (EuclideanSpace ℂ (Fin M.dim)) :=
      ContRepresentation.ofMonoidHom
        { toFun := fun a ↦ M.rep (a, 1), map_one' := map_one M.rep
          map_mul' := fun _ _ ↦ by rw [← map_mul]; simp }
    have hπA_irr : πA.toRepresentation.IsIrreducible := OrderIso.isSimpleOrder_iff
      { toFun := fun (W : Subrepresentation M.rep.toRepresentation) ↦
          ⟨W.toSubmodule, fun a _ hv ↦ W.apply_mem_toSubmodule (a, 1) hv⟩
        invFun := fun W ↦ ⟨W.toSubmodule, fun p v hv ↦ by
          have hp : M.rep p v = c p.2 • M.rep (p.1, 1) v := by
            rw [show p = (p.1, 1) * (1, p.2) by ext <;> simp, map_mul, hrep_t p.2]; simp
          change M.rep p v ∈ W.toSubmodule; rw [hp]
          exact W.toSubmodule.smul_mem (c p.2) (W.apply_mem_toSubmodule p.1 hv)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      |>.mp M.isIrreducible
    obtain ⟨η, uA, huA⟩ := (isIrrepSkeleton_model ℂ A).exists_congr_eq M.dim πA
      (M.continuous_rep.comp (continuous_id.prodMk continuous_const))
      ((ContRepresentation.isUnitary_iff_norm_map _).mpr fun a v ↦ M.isUnitary.norm_map (a, 1) v)
      hπA_irr
    have hEqA : πA.toRepresentation.Equiv (IrrepClass.model η).rep.toRepresentation := by
      have hc := congrToRepEquiv uA.toContinuousLinearEquiv πA; rwa [huA] at hc
    refine ⟨(η, m), irrepClass_eq_of_nonempty_repEquiv ?_⟩
    obtain ⟨φ_mod⟩ := model_prodTorusIrrepClass_equiv η m
    have hp_act : ∀ (p : A × CompactTorus k) (v : EuclideanSpace ℂ (Fin M.dim)),
        M.rep p v = torusCharScalar k m p.2 • πA p.1 v := fun p v ↦ by
      have hp_eq : p = (1, p.2) * (p.1, 1) := Prod.ext (one_mul p.1).symm (mul_one p.2).symm
      have hm_eq : M.rep ((1, p.2) * (p.1, 1)) = (torusCharScalar k m p.2 • 1) * πA p.1 := by
        rw [map_mul, hrep_t p.2, hc_eq p.2]; rfl
      rw [← hp_eq] at hm_eq
      have hv := congr($hm_eq v)
      rwa [mul_apply_eq_comp, smul_apply, one_apply_eq_self] at hv
    let L := hEqA.toLinearEquiv
    have φ_twist : M.rep.toRepresentation.Equiv (twistRep η m).toRepresentation :=
      Representation.Equiv.mk L fun p ↦ LinearMap.ext fun v ↦ by
        have ha : L (πA p.1 v) = (IrrepClass.model η).rep p.1 (L v) :=
          congr($(hEqA.toIntertwiningMap.isIntertwining' p.1) v)
        calc L (M.rep p v) = L (torusCharScalar k m p.2 • πA p.1 v) := congrArg L (hp_act p v)
          _ = torusCharScalar k m p.2 • L (πA p.1 v) := map_smul L _ _
          _ = (twistRep η m p) (L v) := congrArg (torusCharScalar k m p.2 • ·) ha
    exact ⟨φ_mod.symm.trans φ_twist.symm⟩

/-- Canonical bijection `IrrepClass ℂ A × (Fin k → ℤ) ≃ IrrepClass ℂ (A × CompactTorus k)`. -/
noncomputable def prodTorusIrrepEquiv (A : Type*) [Group A] [TopologicalSpace A] (k : ℕ) :
    IrrepClass ℂ A × (Fin k → ℤ) ≃ IrrepClass ℂ (A × CompactTorus k) :=
  Equiv.ofBijective (Function.uncurry (prodTorusIrrepClass (A := A) (k := k)))
    (prodTorusIrrepClass_bijective A k)

/-- Pointwise evaluation of `prodTorusIrrepEquiv`. -/
@[simp] theorem prodTorusIrrepEquiv_apply {A : Type*} [Group A] [TopologicalSpace A] {k : ℕ}
    (p : IrrepClass ℂ A × (Fin k → ℤ)) :
    prodTorusIrrepEquiv A k p = prodTorusIrrepClass p.1 p.2 := by
  rw [prodTorusIrrepEquiv]; rfl

/-- Canonical bijection
`IrrepClass ℂ A × IrrepClass ℂ (CompactTorus k) ≃ IrrepClass ℂ (A × CompactTorus k)`. -/
noncomputable def prodTorusIrrepClassEquiv (A : Type*) [Group A] [TopologicalSpace A] (k : ℕ) :
    IrrepClass ℂ A × IrrepClass ℂ (CompactTorus k) ≃ IrrepClass ℂ (A × CompactTorus k) :=
  (Equiv.prodCongr (Equiv.refl _) (torusIrrepClassEquiv k).symm).trans (prodTorusIrrepEquiv A k)

end ExternalTorusProduct

section ProductFrobeniusFormula

/-- Weight-bounded irreducible ball `Irr(A × T)_n = Irr(A) × Irr(T)_n` on `A × CompactTorus k`. -/
noncomputable def prodTorusIrrepBall (A : Type*) [Group A] [Finite A] [TopologicalSpace A]
    [T1Space A] (k n : ℕ) : Finset (IrrepClass ℂ (A × CompactTorus k)) :=
  (irrepClassFinset A ×ˢ torusWeightBox k n).map (prodTorusIrrepEquiv A k).toEmbedding

/-- Definitional unfolding of `prodTorusIrrepBall`. -/
theorem prodTorusIrrepBall_def (A : Type*) [Group A] [Finite A] [TopologicalSpace A] [T1Space A]
    (k n : ℕ) :
    prodTorusIrrepBall A k n =
      (irrepClassFinset A ×ˢ torusWeightBox k n).map (prodTorusIrrepEquiv A k).toEmbedding := by
  rfl

/-- Membership characterization for `prodTorusIrrepBall`. -/
@[simp] theorem mem_prodTorusIrrepBall_iff {A : Type*} [Group A] [Finite A] [TopologicalSpace A]
    [T1Space A] {k n : ℕ} {i : IrrepClass ℂ (A × CompactTorus k)} :
    i ∈ prodTorusIrrepBall A k n ↔
      ∃ (η : IrrepClass ℂ A) (m : Fin k → ℤ),
        m ∈ torusWeightBox k n ∧ prodTorusIrrepClass η m = i := by
  simp only [prodTorusIrrepBall_def, Finset.mem_map, Finset.mem_product, mem_irrepClassFinset,
    true_and, Equiv.coe_toEmbedding, Prod.exists, prodTorusIrrepEquiv_apply]

/-- Factorization of `frobeniusCharSum` over `prodTorusIrrepBall A k n`. -/
theorem frobeniusCharSum_prodTorusIrrepBall (A : Type*) [Group A] [Finite A] [TopologicalSpace A]
    [T1Space A] (k n : ℕ) (p : A × CompactTorus k) :
    frobeniusCharSum (prodTorusIrrepBall A k n) p =
      frobeniusCharSum (irrepClassFinset A) p.1 *
        frobeniusCharSum (torusIrrepBall k n) p.2 := by
  rw [frobeniusCharSum_def, prodTorusIrrepBall_def, Finset.sum_map, Finset.sum_product,
    frobeniusCharSum_def, frobeniusCharSum_torusIrrepBall, Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Equiv.coe_toEmbedding, prodTorusIrrepEquiv_apply, character_prodTorusIrrepClass_apply,
    dim_prodTorusIrrepClass, mul_div_right_comm]

/-- Pushforward of `haarProb H` along any continuous surjective homomorphism `q : H →* G` between
compact Borel topological groups equals `haarProb G`. -/
theorem map_haarProb_eq_of_surjective {H G : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (q : H →* G) (hq_cont : Continuous q) (hq_surj : Function.Surjective q) :
    (haarProb H).map q = haarProb G := by
  have _ : IsProbabilityMeasure ((haarProb H).map q) :=
    ⟨by rw [Measure.map_apply hq_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have _ : ((haarProb H).map q).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure (haarProb H) q hq_cont hq_surj
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((haarProb H).map q) (haarProb G)

private lemma secondCountable_of_finite (X : Type*) [Finite X] [TopologicalSpace X] :
    SecondCountableTopology X := by
  have _ := Fintype.ofFinite X
  exact TopologicalSpace.IsTopologicalBasis.secondCountableTopology (b := {u : Set X | IsOpen u})
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hs ↦ hs)
      fun _ u hxu hu ↦ ⟨u, hu, hxu, Set.Subset.rfl⟩)
    (Set.toFinite _).countable

private lemma commutatorProb_prod {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [CompactSpace G₁] [T2Space G₁]
    [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [CompactSpace G₂] [T2Space G₂]
    [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂] (g₁ : G₁) (g₂ : G₂) :
    commutatorProb (G₁ × G₂) (g₁, g₂) = commutatorProb G₁ g₁ * commutatorProb G₂ g₂ := by
  let μ₁ := (haarProb G₁).prod (haarProb G₁)
  let μ₂ := (haarProb G₂).prod (haarProb G₂)
  let μ₁₂ := (haarProb (G₁ × G₂)).prod (haarProb (G₁ × G₂))
  let sw : (G₁ × G₁) × (G₂ × G₂) →* (G₁ × G₂) × (G₁ × G₂) :=
    ⟨⟨Homeomorph.prodProdProdComm G₁ G₁ G₂ G₂, rfl⟩, fun _ _ ↦ rfl⟩
  have hsw_c : Continuous sw := (Homeomorph.prodProdProdComm G₁ G₁ G₂ G₂).continuous
  have hprod_eq : μ₁.prod μ₂ = haarProb ((G₁ × G₁) × (G₂ × G₂)) := by
    rw [Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ₁ (haarProb (G₁ × G₁)),
      Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ₂ (haarProb (G₂ × G₂))]
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hmap_eq : (μ₁.prod μ₂).map sw = μ₁₂ := by
    rw [hprod_eq, map_haarProb_eq_of_surjective sw hsw_c
      (Homeomorph.prodProdProdComm G₁ G₁ G₂ G₂).surjective]
    exact (Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ₁₂ _).symm
  have hpre : sw ⁻¹' commutatorFiber (G₁ × G₂) (g₁, g₂) =
      commutatorFiber G₁ g₁ ×ˢ commutatorFiber G₂ g₂ := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
    simp only [Set.mem_preimage, Set.mem_prod, mem_commutatorFiber_iff]; exact Prod.ext_iff
  rw [commutatorProb_def, commutatorProb_def, commutatorProb_def, measureReal_def,
    measureReal_def, measureReal_def]
  change (μ₁₂ (commutatorFiber (G₁ × G₂) (g₁, g₂))).toReal = _
  rw [← hmap_eq, Measure.map_apply hsw_c.measurable (measurableSet_commutatorFiber (g₁, g₂)),
    hpre, Measure.prod_prod, ENNReal.toReal_mul]

private lemma commutatorProb_compactTorus (k : ℕ) (t₀ : CompactTorus k) :
    commutatorProb (CompactTorus k) t₀ = if t₀ = 1 then 1 else 0 := by
  rw [commutatorProb_def]; split_ifs with ht₀
  · subst ht₀
    rw [show commutatorFiber (CompactTorus k) 1 = Set.univ by
      ext ⟨x, y⟩; simp [commutatorElement_eq_one_iff_mul_comm, mul_comm], probReal_univ]
  · rw [show commutatorFiber (CompactTorus k) t₀ = ∅ by
      ext ⟨x, y⟩; simp only [mem_commutatorFiber_iff, Set.mem_empty_iff_false, iff_false]
      rw [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm x y)]; exact Ne.symm ht₀,
      measureReal_empty]

private lemma secondCountable_compactTorus (k : ℕ) :
    SecondCountableTopology (CompactTorus k) :=
  Homeomorph.secondCountableTopology
    { toFun := fun t : CompactTorus k ↦ fun j ↦ Multiplicative.toAdd (t j)
      invFun := fun f j ↦ Multiplicative.ofAdd (f j)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun j ↦ continuous_toAdd.comp (continuous_apply j)
      continuous_invFun := continuous_pi fun j ↦ continuous_ofAdd.comp (continuous_apply j) }

/-- For a finite discrete group `A` and `CompactTorus k`, the normalized Frobenius character sum
over `prodTorusIrrepBall A k n` converges to `commutatorProb (A × CompactTorus k) x₀`. -/
theorem frobenius_formula_finite_prod_compactTorus (A : Type*) [Group A] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (k : ℕ) (x₀ : A × CompactTorus k) :
    Tendsto (fun n ↦
        (1 / ((Nat.card A : ℂ) * ((torusIrrepBall k n).card : ℂ))) *
          frobeniusCharSum (prodTorusIrrepBall A k n) x₀)
      atTop (𝓝 (commutatorProb (A × CompactTorus k) x₀ : ℂ)) := by
  have _ := secondCountable_of_finite A; have _ := secondCountable_compactTorus k
  rcases x₀ with ⟨a₀, t₀⟩
  rw [commutatorProb_prod a₀ t₀, Complex.ofReal_mul,
    commutatorProb_finite_eq_inv_card_sum_irrepClass A a₀]
  have hrew : (fun n : ℕ ↦ (1 / ((Nat.card A : ℂ) * ((torusIrrepBall k n).card : ℂ))) *
      frobeniusCharSum (prodTorusIrrepBall A k n) (a₀, t₀)) = fun n ↦
      ((Nat.card A : ℂ)⁻¹ * frobeniusCharSum (irrepClassFinset A) a₀) *
        ((1 / ((torusIrrepBall k n).card : ℂ)) * frobeniusCharSum (torusIrrepBall k n) t₀) := by
    ext n; rw [frobeniusCharSum_prodTorusIrrepBall]; ring
  rw [hrew]; refine tendsto_const_nhds.mul ?_; rw [commutatorProb_compactTorus k t₀]
  split_ifs with ht₀
  · subst ht₀; simpa using tendsto_frobeniusCharSum_compactTorus_one k
  · simpa using tendsto_frobeniusCharSum_compactTorus_ne_one k ht₀

/-- Concrete witness on `Equiv.Perm (Fin 3) × CompactTorus k` verifying typeclass inferability of
`frobenius_formula_finite_prod_compactTorus` without explicit `@` arguments. -/
theorem frobenius_formula_perm_three_prod_compactTorus (k : ℕ)
    (x₀ : Equiv.Perm (Fin 3) × CompactTorus k) :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))
    let _ : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    Tendsto (fun n ↦
        (1 / ((Nat.card (Equiv.Perm (Fin 3)) : ℂ) * ((torusIrrepBall k n).card : ℂ))) *
          frobeniusCharSum (prodTorusIrrepBall (Equiv.Perm (Fin 3)) k n) x₀)
      atTop (𝓝 (commutatorProb (Equiv.Perm (Fin 3) × CompactTorus k) x₀ : ℂ)) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))
  have _ : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  exact frobenius_formula_finite_prod_compactTorus (Equiv.Perm (Fin 3)) k x₀

end ProductFrobeniusFormula

section QuotientPullbackAndFCFormula

private noncomputable def surjPullbackRep {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (q : H →ₜ* G) (M : IrrepModel ℂ G) :
    ContRepresentation ℂ H (EuclideanSpace ℂ (Fin M.dim)) :=
  ContRepresentation.ofMonoidHom (M.rep.toMonoidHom.comp q.toMonoidHom)

private lemma isIrreducible_surjPullbackRep {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (q : H →ₜ* G) (hq : Function.Surjective q)
    (M : IrrepModel ℂ G) : (surjPullbackRep q M).toRepresentation.IsIrreducible :=
  OrderIso.isSimpleOrder_iff
    { toFun := fun (W : Subrepresentation (surjPullbackRep q M).toRepresentation) ↦
        ⟨W.toSubmodule, fun g _ hv ↦ by
          obtain ⟨h, rfl⟩ := hq g; exact W.apply_mem_toSubmodule h hv⟩
      invFun := fun W ↦ ⟨W.toSubmodule, fun h _ hv ↦ W.apply_mem_toSubmodule (q h) hv⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    |>.mpr M.isIrreducible

private lemma exists_irrepClass_surjPullback {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (q : H →ₜ* G) (hq : Function.Surjective q)
    (i : IrrepClass ℂ G) :
    ∃ (j : IrrepClass ℂ H)
      (u : EuclideanSpace ℂ (Fin (IrrepClass.model i).dim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (IrrepClass.model j).dim)),
      ContinuousLinearEquiv.congr u.toContinuousLinearEquiv
        (surjPullbackRep q (IrrepClass.model i)) = (IrrepClass.model j).rep :=
  (isIrrepSkeleton_model ℂ H).exists_congr_eq (IrrepClass.model i).dim
    (surjPullbackRep q (IrrepClass.model i))
    ((IrrepClass.model i).continuous_rep.comp q.continuous)
    ((ContRepresentation.isUnitary_iff_norm_map _).mpr fun h v ↦
      (IrrepClass.model i).isUnitary.norm_map (q h) v)
    (isIrreducible_surjPullbackRep q hq (IrrepClass.model i))

/-- Pullback of `i : IrrepClass ℂ G` along a continuous surjective homomorphism `q : H →ₜ* G`. -/
noncomputable def quotientPullbackIrrepClass {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (q : H →ₜ* G) (hq : Function.Surjective q)
    (i : IrrepClass ℂ G) : IrrepClass ℂ H :=
  (exists_irrepClass_surjPullback q hq i).choose

private lemma model_quotientPullback_equiv {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (q : H →ₜ* G) (hq : Function.Surjective q)
    (i : IrrepClass ℂ G) :
    Nonempty ((surjPullbackRep q (IrrepClass.model i)).toRepresentation.Equiv
      (IrrepClass.model (quotientPullbackIrrepClass q hq i)).rep.toRepresentation) := by
  obtain ⟨u, hu⟩ := (exists_irrepClass_surjPullback q hq i).choose_spec
  have hc := congrToRepEquiv u.toContinuousLinearEquiv (surjPullbackRep q (IrrepClass.model i))
  rw [hu] at hc; exact ⟨hc⟩

/-- Character of `quotientPullbackIrrepClass q hq i` at `h` equals `χ_i(q h)`. -/
theorem character_quotientPullbackIrrepClass {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (q : H →ₜ* G) (hq : Function.Surjective q)
    (i : IrrepClass ℂ G) (h : H) :
    ContRepresentation.character (IrrepClass.model (quotientPullbackIrrepClass q hq i)).rep
        (IrrepClass.model (quotientPullbackIrrepClass q hq i)).continuous_rep h =
      ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep (q h) := by
  obtain ⟨φ⟩ := model_quotientPullback_equiv q hq i
  rw [ContRepresentation.coe_character, ContRepresentation.coe_character,
    ← congrFun (Representation.char_iso φ) h]; rfl

/-- Dimension of `quotientPullbackIrrepClass q hq i` equals the dimension of `i`. -/
@[simp] theorem dim_quotientPullbackIrrepClass {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (q : H →ₜ* G) (hq : Function.Surjective q)
    (i : IrrepClass ℂ G) :
    (IrrepClass.model (quotientPullbackIrrepClass q hq i)).dim = (IrrepClass.model i).dim := by
  have hc := character_irrepClass_model_one (quotientPullbackIrrepClass q hq i)
  rw [character_quotientPullbackIrrepClass, map_one, character_irrepClass_model_one] at hc
  exact_mod_cast hc.symm

/-- Injectivity of `quotientPullbackIrrepClass q hq` when `q` is surjective. -/
theorem quotientPullbackIrrepClass_injective {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (q : H →ₜ* G) (hq : Function.Surjective q) :
    Function.Injective (quotientPullbackIrrepClass q hq) := by
  intro i₁ i₂ h
  obtain ⟨φ₁⟩ := model_quotientPullback_equiv q hq i₁
  obtain ⟨φ₂⟩ := model_quotientPullback_equiv q hq i₂
  rw [h] at φ₁; have ψ := φ₁.trans φ₂.symm
  refine irrepClass_eq_of_nonempty_repEquiv ⟨Representation.Equiv.mk ψ.toLinearEquiv fun g ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hq g; exact ψ.toIntertwiningMap.isIntertwining' x

private lemma quotientPullback_rep_eq_smul_one_iff {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (q : H →ₜ* G) (hq : Function.Surjective q)
    (i : IrrepClass ℂ G) (h : H) (c : ℂ) :
    (IrrepClass.model (quotientPullbackIrrepClass q hq i)).rep h = c • 1 ↔
      (IrrepClass.model i).rep (q h) = c • 1 := by
  obtain ⟨φ⟩ := model_quotientPullback_equiv q hq i; let L := φ.toLinearEquiv
  constructor
  · intro hpb; refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : L ((IrrepClass.model i).rep (q h) v) =
        (IrrepClass.model (quotientPullbackIrrepClass q hq i)).rep h (L v) :=
      congr($(φ.toIntertwiningMap.isIntertwining' h) v)
    rw [hpb, smul_apply, one_apply_eq_self, ← map_smul L] at hv
    rw [smul_apply, one_apply_eq_self]; exact L.injective hv
  · intro hi; refine ContinuousLinearMap.ext fun w ↦ ?_
    have hw : L ((IrrepClass.model i).rep (q h) (L.symm w)) =
        (IrrepClass.model (quotientPullbackIrrepClass q hq i)).rep h (L (L.symm w)) :=
      congr($(φ.toIntertwiningMap.isIntertwining' h) (L.symm w))
    rw [hi, smul_apply, one_apply_eq_self, map_smul L, L.apply_symm_apply] at hw
    rw [smul_apply, one_apply_eq_self, ← hw]

/-- For a continuous surjection `q : H →ₜ* G` from compact `H` to Hausdorff `G`, `j` lies in
`Set.range (quotientPullbackIrrepClass q hq)` iff `ker q` acts trivially on `j.model`. -/
theorem mem_range_quotientPullbackIrrepClass_iff {H G : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [Group G] [TopologicalSpace G] [T2Space G]
    (q : H →ₜ* G) (hq : Function.Surjective q) (j : IrrepClass ℂ H) :
    j ∈ Set.range (quotientPullbackIrrepClass q hq) ↔
      ∀ n ∈ (q : H →* G).ker, (IrrepClass.model j).rep n = 1 := by
  constructor
  · rintro ⟨i, rfl⟩ n hn; have hqn : q n = 1 := hn
    simpa only [one_smul] using
      (quotientPullback_rep_eq_smul_one_iff q hq i n 1).mpr (by rw [hqn, map_one, one_smul])
  · intro hker
    let M := IrrepClass.model j; let N := (q : H →* G).ker
    let eQ : (H ⧸ N) ≃ₜ* G := ContinuousMonoidHom.quotientKerEquivOfSurjective q hq
    let ρQ := QuotientGroup.lift N M.rep.toMonoidHom hker
    have hρQ_c : Continuous ρQ :=
      QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr M.continuous_rep
    let ρG : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin M.dim)) :=
      ContRepresentation.ofMonoidHom (ρQ.comp eQ.symm.toMulEquiv.toMonoidHom)
    have hρG_app : ∀ h : H, ρG (q h) = M.rep h := fun h ↦ by
      change ρQ (eQ.symm (q h)) = M.rep h
      rw [ContinuousMonoidHom.quotientKerEquivOfSurjective_symm_apply q hq h]; rfl
    have hρG_irr : ρG.toRepresentation.IsIrreducible := OrderIso.isSimpleOrder_iff
      { toFun := fun (W : Subrepresentation M.rep.toRepresentation) ↦
          ⟨W.toSubmodule, fun g v hv ↦ by
            obtain ⟨h, rfl⟩ := hq g; change ρG (q h) v ∈ W.toSubmodule
            rw [hρG_app h]; exact W.apply_mem_toSubmodule h hv⟩
        invFun := fun W ↦ ⟨W.toSubmodule, fun h v hv ↦ by
          have hg := W.apply_mem_toSubmodule (q h) hv
          change ρG (q h) v ∈ W.toSubmodule at hg; rwa [hρG_app h] at hg⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      |>.mp M.isIrreducible
    obtain ⟨i, uG, huG⟩ := (isIrrepSkeleton_model ℂ G).exists_congr_eq M.dim ρG
      (hρQ_c.comp eQ.symm.continuous)
      ((ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ by
        obtain ⟨h, rfl⟩ := hq g; rw [hρG_app h]; exact M.isUnitary.norm_map h v)
      hρG_irr
    have hEqG : ρG.toRepresentation.Equiv (IrrepClass.model i).rep.toRepresentation := by
      have hc := congrToRepEquiv uG.toContinuousLinearEquiv ρG; rwa [huG] at hc
    refine ⟨i, irrepClass_eq_of_nonempty_repEquiv ?_⟩
    obtain ⟨φ_pb⟩ := model_quotientPullback_equiv q hq i
    have ψ : M.rep.toRepresentation.Equiv
        (surjPullbackRep q (IrrepClass.model i)).toRepresentation :=
      Representation.Equiv.mk hEqG.toLinearEquiv fun h ↦ LinearMap.ext fun v ↦ by
        have hg := congr($(hEqG.toIntertwiningMap.isIntertwining' (q h)) v)
        change hEqG.toLinearEquiv (ρG (q h) v) =
          (IrrepClass.model i).rep (q h) (hEqG.toLinearEquiv v) at hg
        rwa [hρG_app h] at hg
    exact ⟨φ_pb.symm.trans ψ.symm⟩

private def mulEquivToContHom {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (e : H ≃ₜ* G) : H →ₜ* G :=
  ⟨e.toMonoidHom, e.continuous⟩

private def swapTorusEquiv {U Δ : Type*} [Group U] [TopologicalSpace U]
    [Group Δ] [TopologicalSpace Δ] {k : ℕ} (eT : U ≃ₜ* CompactTorus k) :
    (U × Δ) ≃ₜ* (Δ × CompactTorus k) where
  toFun p := (p.2, eT p.1)
  invFun q := (eT.symm q.2, q.1)
  left_inv p := Prod.ext (eT.symm_apply_apply p.1) rfl
  right_inv q := Prod.ext rfl (eT.apply_symm_apply q.2)
  map_mul' p₁ p₂ := Prod.ext rfl (map_mul eT p₁.1 p₂.1)
  continuous_toFun := continuous_snd.prodMk (eT.continuous.comp continuous_fst)
  continuous_invFun := (eT.symm.continuous.comp continuous_snd).prodMk continuous_fst

private lemma discreteTopology_of_finite_t1 (X : Type*) [Finite X] [TopologicalSpace X]
    [T1Space X] : DiscreteTopology X :=
  discreteTopology_iff_forall_isOpen.mpr fun s ↦ compl_compl s ▸ sᶜ.toFinite.isClosed.isOpen_compl

/-- Weight-bounded irreducible ball on `U × Δ` transported from `prodTorusIrrepBall Δ k t` along
`(u, δ) ↦ (δ, eT u)`. -/
noncomputable def connectedTorusProdIrrepBall {U Δ : Type*}
    [Group U] [TopologicalSpace U] [Group Δ] [Finite Δ] [TopologicalSpace Δ] [T1Space Δ]
    {k : ℕ} (eT : U ≃ₜ* CompactTorus k) (t : ℕ) : Finset (IrrepClass ℂ (U × Δ)) :=
  let sw := mulEquivToContHom (swapTorusEquiv (Δ := Δ) eT)
  have hsw : Function.Surjective sw := (swapTorusEquiv (Δ := Δ) eT).surjective
  (prodTorusIrrepBall Δ k t).map
    ⟨quotientPullbackIrrepClass sw hsw, quotientPullbackIrrepClass_injective sw hsw⟩

/-- Cardinality of `connectedTorusProdIrrepBall eT t`. -/
@[simp] theorem card_connectedTorusProdIrrepBall {U Δ : Type*}
    [Group U] [TopologicalSpace U] [Group Δ] [Finite Δ] [TopologicalSpace Δ] [T1Space Δ]
    {k : ℕ} (eT : U ≃ₜ* CompactTorus k) (t : ℕ) :
    (connectedTorusProdIrrepBall (Δ := Δ) eT t).card =
      Nat.card (IrrepClass ℂ Δ) * (2 * t + 1) ^ k := by
  rw [connectedTorusProdIrrepBall, Finset.card_map, prodTorusIrrepBall, Finset.card_map,
    Finset.card_product, card_irrepClassFinset, card_torusWeightBox]

private lemma commutatorProb_congr {H G : Type*}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (e : H ≃ₜ* G) (h₀ : H) :
    commutatorProb H h₀ = commutatorProb G (e h₀) := by
  have hmap_1 := map_haarProb_eq_of_surjective e.toMonoidHom e.continuous e.surjective
  have hm : Measurable (⇑e) := e.continuous.measurable
  have hmap_2 : ((haarProb H).prod (haarProb H)).map (Prod.map (⇑e) (⇑e)) =
      (haarProb G).prod (haarProb G) := by
    rw [← Measure.map_prod_map (haarProb H) (haarProb H) hm hm]
    change ((haarProb H).map e.toMonoidHom).prod ((haarProb H).map e.toMonoidHom) = _; rw [hmap_1]
  have hpre : (Prod.map (⇑e) (⇑e)) ⁻¹' commutatorFiber G (e h₀) = commutatorFiber H h₀ := by
    ext ⟨x, y⟩; simp only [Set.mem_preimage, Prod.map_apply, mem_commutatorFiber_iff]
    change e x * e y * (e x)⁻¹ * (e y)⁻¹ = e h₀ ↔ ⁅x, y⁆ = h₀
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, e.injective.eq_iff]; rfl
  rw [commutatorProb_def, commutatorProb_def, ← hmap_2, measureReal_def, measureReal_def,
    Measure.map_apply (hm.prodMap hm) (measurableSet_commutatorFiber (e h₀)), hpre]

/-- On `U × Δ` with `eT : U ≃ₜ* CompactTorus k` and finite Hausdorff `Δ`, the normalized Frobenius
character sum over `connectedTorusProdIrrepBall eT n` converges to `commutatorProb (U × Δ) h₀`. -/
theorem frobenius_formula_connectedTorus_prod_finite {U Δ : Type*}
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [Group Δ] [Finite Δ] [TopologicalSpace Δ] [T2Space Δ]
    [MeasurableSpace Δ] [BorelSpace Δ]
    {k : ℕ} (eT : U ≃ₜ* CompactTorus k) (h₀ : U × Δ) :
    Tendsto (fun n ↦
        (1 / ((Nat.card Δ : ℂ) * ((torusIrrepBallOn eT n).card : ℂ))) *
          frobeniusCharSum (connectedTorusProdIrrepBall (Δ := Δ) eT n) h₀)
      atTop (𝓝 (commutatorProb (U × Δ) h₀ : ℂ)) := by
  have _ := discreteTopology_of_finite_t1 Δ
  have _ := secondCountable_compactTorus k
  have _ : SecondCountableTopology U := eT.toHomeomorph.secondCountableTopology
  have _ := secondCountable_of_finite Δ
  let swE := swapTorusEquiv (Δ := Δ) eT; let sw := mulEquivToContHom swE
  have hsw : Function.Surjective sw := swE.surjective
  rw [commutatorProb_congr swE h₀]
  refine (frobenius_formula_finite_prod_compactTorus Δ k (swE h₀)).congr fun n ↦ ?_
  rw [card_torusIrrepBallOn, card_torusIrrepBall]; congr 1
  have hball : connectedTorusProdIrrepBall (Δ := Δ) eT n =
      (prodTorusIrrepBall Δ k n).map
        ⟨quotientPullbackIrrepClass sw hsw, quotientPullbackIrrepClass_injective sw hsw⟩ := by
    ext j; rw [connectedTorusProdIrrepBall]
  rw [hball, frobeniusCharSum_def, frobeniusCharSum_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, character_quotientPullbackIrrepClass,
    dim_quotientPullbackIrrepClass]; rfl

private def quotientEquivHom {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (N : Subgroup H) [N.Normal] (e : (H ⧸ N) ≃ₜ* G) : H →ₜ* G :=
  ⟨e.toMonoidHom.comp (QuotientGroup.mk' N), e.continuous.comp QuotientGroup.continuous_mk⟩

private lemma surjective_quotientEquivHom {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (N : Subgroup H) [N.Normal]
    (e : (H ⧸ N) ≃ₜ* G) : Function.Surjective (quotientEquivHom N e) :=
  e.surjective.comp QuotientGroup.mk_surjective

private lemma ker_quotientEquivHom {H G : Type*} [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] (N : Subgroup H) [N.Normal]
    (e : (H ⧸ N) ≃ₜ* G) : (quotientEquivHom N e : H →* G).ker = N := by
  ext h; change e (QuotientGroup.mk h) = 1 ↔ h ∈ N
  rw [← map_one e, e.injective.eq_iff, QuotientGroup.eq_one_iff]

/-- Weight-bounded irreducible ball `Irr(G)_t` on a compact FC quotient
`e : ((G⁰ × Δ) ⧸ N) ≃ₜ* G`, defined as the preimage of `connectedTorusProdIrrepBall eT t` along
the surjective quotient pullback `G⁰ × Δ →ₜ* G`. -/
noncomputable def fcQuotientIrrepBall {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {Δ : Subgroup G} [Finite Δ]
    {N : Subgroup (Subgroup.connectedComponentOfOne G × Δ)} [N.Normal]
    (e : ((Subgroup.connectedComponentOfOne G × Δ) ⧸ N) ≃ₜ* G)
    {k : ℕ} (eT : Subgroup.connectedComponentOfOne G ≃ₜ* CompactTorus k) (t : ℕ) :
    Finset (IrrepClass ℂ G) :=
  let q := quotientEquivHom N e; let hq := surjective_quotientEquivHom N e
  ((connectedTorusProdIrrepBall (Δ := Δ) eT t).finite_toSet.preimage
    (quotientPullbackIrrepClass_injective q hq).injOn).toFinset

private lemma mem_fcQuotientIrrepBall_pullback_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {Δ : Subgroup G} [Finite Δ]
    {N : Subgroup (Subgroup.connectedComponentOfOne G × Δ)} [N.Normal]
    (e : ((Subgroup.connectedComponentOfOne G × Δ) ⧸ N) ≃ₜ* G)
    {k : ℕ} (eT : Subgroup.connectedComponentOfOne G ≃ₜ* CompactTorus k) (t : ℕ)
    (i : IrrepClass ℂ G) :
    i ∈ fcQuotientIrrepBall e eT t ↔
      quotientPullbackIrrepClass (quotientEquivHom N e) (surjective_quotientEquivHom N e) i ∈
        connectedTorusProdIrrepBall (Δ := Δ) eT t := by
  simp [fcQuotientIrrepBall]

/-- Intrinsic central-torus weight characterization of `fcQuotientIrrepBall e eT t`: an
irreducible class `i : IrrepClass ℂ G` lies in `fcQuotientIrrepBall e eT t` iff `G⁰` acts via
`e (QuotientGroup.mk (u, 1))` by a single torus character in `torusWeightBox k t`. -/
theorem mem_fcQuotientIrrepBall_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {Δ : Subgroup G} [Finite Δ]
    {N : Subgroup (Subgroup.connectedComponentOfOne G × Δ)} [N.Normal]
    (e : ((Subgroup.connectedComponentOfOne G × Δ) ⧸ N) ≃ₜ* G)
    {k : ℕ} (eT : Subgroup.connectedComponentOfOne G ≃ₜ* CompactTorus k) (t : ℕ)
    (i : IrrepClass ℂ G) :
    i ∈ fcQuotientIrrepBall e eT t ↔
      ∃ m ∈ torusWeightBox k t, ∀ u : Subgroup.connectedComponentOfOne G,
        (IrrepClass.model i).rep (e (QuotientGroup.mk (u, 1))) =
          (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (eT u j))) • 1 := by
  let q := quotientEquivHom N e; let hq := surjective_quotientEquivHom N e
  let swE := swapTorusEquiv (Δ := Δ) eT
  let sw := mulEquivToContHom swE; have hsw : Function.Surjective sw := swE.surjective
  let swInv := mulEquivToContHom swE.symm
  have hswInv : Function.Surjective swInv := swE.symm.surjective
  have hscalar_equiv : ∀ (j : IrrepClass ℂ (Subgroup.connectedComponentOfOne G × Δ)) η m,
      quotientPullbackIrrepClass sw hsw (prodTorusIrrepClass η m) = j →
      ∀ u, (IrrepClass.model j).rep (u, 1) = torusCharScalar k m (eT u) • 1 := by
    intro j η m hj u; subst hj; rw [quotientPullback_rep_eq_smul_one_iff sw hsw _ (u, 1)]
    obtain ⟨φ⟩ := model_prodTorusIrrepClass_equiv η m; refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := congr($(φ.toIntertwiningMap.isIntertwining' ((1 : Δ), eT u))
      (φ.toLinearEquiv.symm v))
    change φ.toLinearEquiv (torusCharScalar k m (eT u) •
      (IrrepClass.model η).rep 1 (φ.toLinearEquiv.symm v)) =
      (IrrepClass.model (prodTorusIrrepClass η m)).rep (sw (u, 1))
        (φ.toLinearEquiv (φ.toLinearEquiv.symm v)) at hv
    rw [map_one, one_apply_eq_self, map_smul, LinearEquiv.apply_symm_apply] at hv
    simpa [smul_apply, one_apply_eq_self] using hv.symm
  rw [mem_fcQuotientIrrepBall_pullback_iff]; constructor
  · intro hmem
    have hmem' : quotientPullbackIrrepClass q hq i ∈ (prodTorusIrrepBall Δ k t).map
        ⟨quotientPullbackIrrepClass sw hsw, quotientPullbackIrrepClass_injective sw hsw⟩ := by
      rw [connectedTorusProdIrrepBall] at hmem
      simpa only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_prodTorusIrrepBall_iff]
        using hmem
    obtain ⟨_, hx, hxeq⟩ := Finset.mem_map.mp hmem'
    obtain ⟨η, m, hm, rfl⟩ := mem_prodTorusIrrepBall_iff.mp hx
    exact ⟨m, hm, fun u ↦ (quotientPullback_rep_eq_smul_one_iff q hq i (u, 1) _).mp
      (hscalar_equiv _ η m hxeq u)⟩
  · rintro ⟨m, hm, hact⟩
    let j := quotientPullbackIrrepClass q hq i
    let j' := quotientPullbackIrrepClass swInv hswInv j
    obtain ⟨⟨η, m'⟩, hηm'⟩ := (prodTorusIrrepClass_bijective Δ k).2 j'
    dsimp only [Function.uncurry] at hηm'
    have hpull_eq : quotientPullbackIrrepClass sw hsw (prodTorusIrrepClass η m') = j := by
      rw [hηm']; refine irrepClass_eq_of_nonempty_repEquiv ?_
      obtain ⟨φ₁⟩ := model_quotientPullback_equiv sw hsw j'
      obtain ⟨φ₂⟩ := model_quotientPullback_equiv swInv hswInv j
      have ψ : (surjPullbackRep sw (IrrepClass.model j')).toRepresentation.Equiv
          (IrrepClass.model j).rep.toRepresentation :=
        Representation.Equiv.mk φ₂.symm.toLinearEquiv fun p ↦ LinearMap.ext fun v ↦ by
          have hv := congr($(φ₂.symm.toIntertwiningMap.isIntertwining' (swE p)) v)
          change φ₂.symm.toLinearEquiv ((IrrepClass.model j').rep (sw p) v) =
            (IrrepClass.model j).rep (swE.symm (swE p)) (φ₂.symm.toLinearEquiv v) at hv
          rwa [swE.symm_apply_apply] at hv
      exact ⟨φ₁.symm.trans ψ⟩
    have hm_eq : m' = m := torusCharScalar_injective k (funext fun s ↦ by
      have h1 := hscalar_equiv j η m' hpull_eq (eT.symm s)
      have h2 : (IrrepClass.model j).rep (eT.symm s, 1) =
          torusCharScalar k m (eT (eT.symm s)) • 1 :=
        (quotientPullback_rep_eq_smul_one_iff q hq i (eT.symm s, 1) _).mpr (hact (eT.symm s))
      rw [eT.apply_symm_apply] at h1 h2
      exact (smul_one_eq_iff (IrrepClass.model j) _ _).mp (h1.symm.trans h2))
    subst hm_eq
    have hmem_map : j ∈ (prodTorusIrrepBall Δ k t).map
        ⟨quotientPullbackIrrepClass sw hsw, quotientPullbackIrrepClass_injective sw hsw⟩ :=
      Finset.mem_map.mpr ⟨_, mem_prodTorusIrrepBall_iff.mpr ⟨η, m', hm, rfl⟩,
        hpull_eq⟩
    rw [connectedTorusProdIrrepBall]
    simpa only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_prodTorusIrrepBall_iff, j]
      using hmem_map

/-- Intrinsic characterization of `fcQuotientIrrepBall e eT t` when `e` restricts to the canonical
inclusion on `G⁰`: membership depends only on `eT : G⁰ ≃ₜ* CompactTorus k` and `t`. -/
theorem mem_fcQuotientIrrepBall_iff_of_mk_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {Δ : Subgroup G} [Finite Δ]
    {N : Subgroup (Subgroup.connectedComponentOfOne G × Δ)} [N.Normal]
    (e : ((Subgroup.connectedComponentOfOne G × Δ) ⧸ N) ≃ₜ* G)
    (he : ∀ u : Subgroup.connectedComponentOfOne G, e (QuotientGroup.mk (u, 1)) = (u : G))
    {k : ℕ} (eT : Subgroup.connectedComponentOfOne G ≃ₜ* CompactTorus k) (t : ℕ)
    (i : IrrepClass ℂ G) :
    i ∈ fcQuotientIrrepBall e eT t ↔
      ∃ m ∈ torusWeightBox k t, ∀ u : Subgroup.connectedComponentOfOne G,
        (IrrepClass.model i).rep (u : G) =
          (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (eT u j))) • 1 := by
  simpa only [he] using mem_fcQuotientIrrepBall_iff e eT t i

/-- Product Haar measure of `commutatorFiber G g₀` along a finite quotient `e : (H ⧸ N) ≃ₜ* G`
decomposes as the sum over `n : N` of the `H`-commutator fibers at `h₀ * n.1`. -/
theorem haarProb_prod_commutatorFiber_quotient {H G : Type*}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Subgroup H} [N.Normal] [Finite N] (e : (H ⧸ N) ≃ₜ* G)
    {g₀ : G} {h₀ : H} (hh₀ : e (QuotientGroup.mk h₀) = g₀) :
    ((haarProb G).prod (haarProb G)) (commutatorFiber G g₀) =
      ∑' n : N, ((haarProb H).prod (haarProb H)) (commutatorFiber H (h₀ * n.1)) := by
  let q := quotientEquivHom N e
  have hmap_1 := map_haarProb_eq_of_surjective q.toMonoidHom q.continuous
    (surjective_quotientEquivHom N e)
  have hmq : Measurable (⇑q) := q.continuous.measurable
  have hmap_2 : ((haarProb H).prod (haarProb H)).map (Prod.map (⇑q) (⇑q)) =
      (haarProb G).prod (haarProb G) := by
    rw [← Measure.map_prod_map (haarProb H) (haarProb H) hmq hmq]
    change ((haarProb H).map q.toMonoidHom).prod ((haarProb H).map q.toMonoidHom) = _; rw [hmap_1]
  have hker := ker_quotientEquivHom N e
  have hpre : (Prod.map (⇑q) (⇑q)) ⁻¹' commutatorFiber G g₀ =
      ⋃ n : N, commutatorFiber H (h₀ * n.1) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Prod.map_apply, mem_commutatorFiber_iff, Set.mem_iUnion]
    refine ⟨fun hxy ↦ ?_, ?_⟩
    · have hqh₀ : q h₀ = g₀ := hh₀
      have hq_comm : q ⁅x, y⁆ = q h₀ := by
        calc q ⁅x, y⁆ = ⁅q x, q y⁆ := by simp [commutatorElement_def, map_mul, map_inv]
          _ = q h₀ := hxy.trans hqh₀.symm
      have hmem : h₀⁻¹ * ⁅x, y⁆ ∈ N := by
        rw [← hker]; change q (h₀⁻¹ * ⁅x, y⁆) = 1; rw [map_mul, map_inv, hq_comm, inv_mul_cancel]
      exact ⟨⟨h₀⁻¹ * ⁅x, y⁆, hmem⟩, by simp⟩
    · rintro ⟨n, hn⟩
      have hqn : q n.1 = 1 := show n.1 ∈ (q : H →* G).ker from hker.symm ▸ n.2
      calc ⁅q x, q y⁆ = q ⁅x, y⁆ := by simp [commutatorElement_def, map_mul, map_inv]
        _ = q h₀ * q n.1 := by rw [hn, map_mul]
        _ = g₀ := by rw [hqn, mul_one]; exact hh₀
  have hdisj : Pairwise (Disjoint on fun n : N ↦ commutatorFiber H (h₀ * n.1)) := fun _ _ hne ↦
    pairwiseDisjoint_commutatorFiber H fun hmul ↦ hne (Subtype.ext (mul_left_cancel hmul))
  rw [← hmap_2, Measure.map_apply (hmq.prodMap hmq) (measurableSet_commutatorFiber g₀), hpre,
    measure_iUnion hdisj (fun n ↦ measurableSet_commutatorFiber (h₀ * n.1))]

private noncomputable def centralCharHom {H : Type*} [Group H] [TopologicalSpace H]
    (M : IrrepModel ℂ H) {N : Subgroup H} (hN : N ≤ Subgroup.center H) : N →* ℂ where
  toFun n := (M.dim : ℂ)⁻¹ * ContRepresentation.character M.rep M.continuous_rep n.1
  map_one' := by
    rw [Subgroup.coe_one,
      (character_eq_dim_iff_rep_eq_one M (Subgroup.one_mem _)).mpr (map_one _),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr M.dim_pos.ne')]
  map_mul' n₁ n₂ := (smul_one_eq_iff M _ _).mp <| by
    have hmul : M.rep (n₁ * n₂).1 = M.rep n₁.1 * M.rep n₂.1 := map_mul M.rep n₁.1 n₂.1
    rw [central_rep_eq_smul_one M (hN (n₁ * n₂).2), central_rep_eq_smul_one M (hN n₁.2),
      central_rep_eq_smul_one M (hN n₂.2)] at hmul
    exact ContinuousLinearMap.ext fun v ↦ by simpa [smul_smul, mul_comm] using congr($hmul v)

private lemma character_mul_central {H : Type*} [Group H] [TopologicalSpace H]
    (M : IrrepModel ℂ H) {N : Subgroup H} (hN : N ≤ Subgroup.center H) (h₀ : H) (n : N) :
    ContRepresentation.character M.rep M.continuous_rep (h₀ * n.1) =
      centralCharHom M hN n * ContRepresentation.character M.rep M.continuous_rep h₀ := by
  have hlin : (M.rep (h₀ * n.1)).toLinearMap = centralCharHom M hN n • (M.rep h₀).toLinearMap :=
    LinearMap.ext fun v ↦ by
      have hv := congr($(map_mul M.rep h₀ n.1) v)
      rw [central_rep_eq_smul_one M (hN n.2)] at hv; simpa [centralCharHom] using hv
  rw [ContRepresentation.character_apply, ContRepresentation.character_apply, hlin, map_smul,
    smul_eq_mul]

private lemma centralCharHom_eq_one_iff {H : Type*} [Group H] [TopologicalSpace H]
    (M : IrrepModel ℂ H) {N : Subgroup H} (hN : N ≤ Subgroup.center H) (n : N) :
    centralCharHom M hN n = 1 ↔ M.rep n.1 = 1 :=
  ⟨fun h1 ↦ by
    have hr := central_rep_eq_smul_one M (hN n.2)
    change M.rep n.1 = centralCharHom M hN n • 1 at hr; rwa [h1, one_smul] at hr,
   fun hrep ↦ by
    change (M.dim : ℂ)⁻¹ * ContRepresentation.character M.rep M.continuous_rep n.1 = 1
    rw [(character_eq_dim_iff_rep_eq_one M (hN n.2)).mpr hrep,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr M.dim_pos.ne')]⟩

private lemma sum_frobeniusCharSum_connectedTorusProdIrrepBall_eq {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    {Δ : Subgroup G} [Finite Δ]
    {N : Subgroup (Subgroup.connectedComponentOfOne G × Δ)} [N.Normal] [Fintype N]
    (hN_cent : N ≤ Subgroup.center (Subgroup.connectedComponentOfOne G × Δ))
    (e : ((Subgroup.connectedComponentOfOne G × Δ) ⧸ N) ≃ₜ* G)
    {k : ℕ} (eT : Subgroup.connectedComponentOfOne G ≃ₜ* CompactTorus k)
    (t : ℕ) {g₀ : G} {h₀ : Subgroup.connectedComponentOfOne G × Δ}
    (hh₀ : e (QuotientGroup.mk h₀) = g₀) :
    (∑ n : N, frobeniusCharSum (connectedTorusProdIrrepBall (Δ := Δ) eT t) (h₀ * n.1)) =
      (Nat.card N : ℂ) * frobeniusCharSum (fcQuotientIrrepBall e eT t) g₀ := by
  classical
  have _ : CompactSpace (Subgroup.connectedComponentOfOne G) :=
    compactSpace_connectedComponentOfOne
  let S_H := connectedTorusProdIrrepBall (Δ := Δ) eT t
  let q := quotientEquivHom N e; let hq := surjective_quotientEquivHom N e
  have hker := ker_quotientEquivHom N e
  simp only [frobeniusCharSum_def]; rw [Finset.sum_comm]
  have hstep : (∑ j ∈ S_H, ∑ n : N, ContRepresentation.character (IrrepClass.model j).rep
        (IrrepClass.model j).continuous_rep (h₀ * n.1) / ((IrrepClass.model j).dim : ℂ)) =
      ∑ j ∈ S_H, (if ∀ n : N, centralCharHom (IrrepClass.model j) hN_cent n = 1
        then (Nat.card N : ℂ) else 0) * (ContRepresentation.character (IrrepClass.model j).rep
          (IrrepClass.model j).continuous_rep h₀ / ((IrrepClass.model j).dim : ℂ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← sum_central_char_eq (centralCharHom (IrrepClass.model j) hN_cent), Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [character_mul_central (IrrepClass.model j) hN_cent h₀ n, mul_div_assoc]
  rw [hstep]; simp only [ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : S_H.filter (fun j ↦ ∀ n : N, centralCharHom (IrrepClass.model j) hN_cent n = 1) =
      (fcQuotientIrrepBall e eT t).map
        ⟨quotientPullbackIrrepClass q hq, quotientPullbackIrrepClass_injective q hq⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hjS, htriv⟩ ↦ ?_, ?_⟩
    · obtain ⟨i, rfl⟩ : j ∈ Set.range (quotientPullbackIrrepClass q hq) := by
        rw [mem_range_quotientPullbackIrrepClass_iff q hq j, hker]
        exact fun x hx ↦ (centralCharHom_eq_one_iff _ hN_cent ⟨x, hx⟩).mp (htriv ⟨x, hx⟩)
      exact ⟨i, (mem_fcQuotientIrrepBall_pullback_iff e eT t i).mpr hjS, rfl⟩
    · rintro ⟨i, hiS, rfl⟩
      refine ⟨(mem_fcQuotientIrrepBall_pullback_iff e eT t i).mp hiS,
        fun n ↦ (centralCharHom_eq_one_iff _ hN_cent n).mpr ?_⟩
      have hr : quotientPullbackIrrepClass q hq i ∈ Set.range (quotientPullbackIrrepClass q hq) :=
        ⟨i, rfl⟩
      rw [mem_range_quotientPullbackIrrepClass_iff q hq, hker] at hr; exact hr n.1 n.2
  rw [hfilt, Finset.sum_map, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, character_quotientPullbackIrrepClass,
    dim_quotientPullbackIrrepClass]
  have hqh₀ : q h₀ = g₀ := hh₀; rw [hqh₀]

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (g : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Frobenius-type commutator probability formula for a compact Hausdorff FC group quotient
`e : ((G⁰ × Δ) ⧸ N) ≃ₜ* G` with connected torus identity component `eT : G⁰ ≃ₜ* CompactTorus k`,
finite subgroup `Δ`, and finite central subgroup `N ≤ center (G⁰ × Δ)`, valid for all `g₀ : G`. -/
theorem frobenius_formula_fc_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {Δ : Subgroup G} [Finite Δ]
    {N : Subgroup (Subgroup.connectedComponentOfOne G × Δ)} [N.Normal] [Finite N]
    (hN_cent : N ≤ Subgroup.center (Subgroup.connectedComponentOfOne G × Δ))
    (e : ((Subgroup.connectedComponentOfOne G × Δ) ⧸ N) ≃ₜ* G)
    {k : ℕ} (eT : Subgroup.connectedComponentOfOne G ≃ₜ* CompactTorus k) (g₀ : G) :
    Tendsto (fun t ↦
        ((Nat.card N : ℂ) / (Nat.card Δ : ℂ)) *
          ((1 / ((torusIrrepBallOn eT t).card : ℂ)) *
            frobeniusCharSum (fcQuotientIrrepBall e eT t) g₀))
      atTop (𝓝 (commutatorProb G g₀ : ℂ)) := by
  let G0 := Subgroup.connectedComponentOfOne G; let H := G0 × Δ
  have _ : CompactSpace G0 := compactSpace_connectedComponentOfOne
  have _ := discreteTopology_of_finite_t1 Δ; have _ := secondCountable_compactTorus k
  have _ : SecondCountableTopology G0 := eT.toHomeomorph.secondCountableTopology
  have _ := secondCountable_of_finite Δ
  have _ : SecondCountableTopology (H ⧸ N) :=
    QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology
  have _ : SecondCountableTopology G := e.symm.toHomeomorph.secondCountableTopology
  have _ := Fintype.ofFinite N
  obtain ⟨h₀, hh₀⟩ := surjective_quotientEquivHom N e g₀
  have hreal : commutatorProb G g₀ = ∑ n : N, commutatorProb H (h₀ * n.1) := by
    rw [commutatorProb_def, measureReal_def, haarProb_prod_commutatorFiber_quotient e hh₀,
      tsum_fintype, ENNReal.toReal_sum fun n _ ↦ measure_ne_top _ _]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [commutatorProb_def, measureReal_def]
  rw [hreal, Complex.ofReal_sum]
  refine (tendsto_sum_atTop Finset.univ _ _ fun n _ ↦
      frobenius_formula_connectedTorus_prod_finite (Δ := Δ) eT (h₀ * n.1)).congr fun t ↦ ?_
  rw [← Finset.mul_sum, sum_frobeniusCharSum_connectedTorusProdIrrepBall_eq hN_cent e eT t hh₀,
    one_div, mul_inv, one_div]; ring

/-- Existential structure-and-Frobenius theorem for any compact finite-dimensional smooth real Lie
FC group `G`: there exist finite `Δ ≤ G`, finite central `N ≤ G⁰ × Δ`, a canonical quotient
isomorphism `e : ((G⁰ × Δ) ⧸ N) ≃ₜ* G`, and `eT : G⁰ ≃ₜ* CompactTorus k` for which the normalized
Frobenius character sum over `fcQuotientIrrepBall e eT t` converges to `commutatorProb G g₀` at
every `g₀ : G`. -/
theorem exists_fc_structure_frobenius_formula {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G) [CompactSpace G]
    [Group.IsFCGroup G] [MeasurableSpace G] [BorelSpace G] :
    let _ : T2Space G := hG.t2Space
    ∃ (Δ : Subgroup G) (_ : Finite Δ)
      (N : Subgroup (Subgroup.connectedComponentOfOne G × Δ)) (_ : N.Normal) (_ : Finite N)
      (e : ((Subgroup.connectedComponentOfOne G × Δ) ⧸ N) ≃ₜ* G)
      (k : ℕ) (eT : Subgroup.connectedComponentOfOne G ≃ₜ* CompactTorus k),
      N ≤ Subgroup.center (Subgroup.connectedComponentOfOne G × Δ) ∧
      (∀ u : Subgroup.connectedComponentOfOne G, ∀ δ : Δ,
        e (QuotientGroup.mk (u, δ)) = (u : G) * (δ : G)) ∧
      (∀ (t : ℕ) (i : IrrepClass ℂ G),
        i ∈ fcQuotientIrrepBall e eT t ↔
          ∃ m ∈ torusWeightBox k t, ∀ u : Subgroup.connectedComponentOfOne G,
            (IrrepClass.model i).rep (u : G) =
              (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (eT u j))) • 1) ∧
      ∀ g₀ : G,
        Tendsto (fun t ↦
            ((Nat.card N : ℂ) / (Nat.card Δ : ℂ)) *
              ((1 / ((torusIrrepBallOn eT t).card : ℂ)) *
                frobeniusCharSum (fcQuotientIrrepBall e eT t) g₀))
          atTop (𝓝 (commutatorProb G g₀ : ℂ)) := by
  let _ : T2Space G := hG.t2Space; dsimp only
  obtain ⟨Δ, -, N, hN_norm, e, hΔ_fin, -, hN_fin, -, -, -, -, hN_cent, -, -, he⟩ :=
    exists_compact_lie_fc_structure hG
  obtain ⟨k, ⟨eT⟩⟩ := nonempty_continuousMulEquiv_compactTorus_of_isFCGroup hG
  have he_one : ∀ u, e (QuotientGroup.mk (u, 1)) = (u : G) := fun u ↦ by
    rw [he u 1, Subgroup.coe_one, mul_one]
  exact ⟨Δ, hΔ_fin, N, hN_norm, hN_fin, e, k, eT, hN_cent, he,
    fun t i ↦ mem_fcQuotientIrrepBall_iff_of_mk_one e he_one eT t i,
    fun g₀ ↦ frobenius_formula_fc_quotient hN_cent e eT g₀⟩

end QuotientPullbackAndFCFormula

section IntendedDomainWitnesses

private lemma isFCGroup_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Group.IsFCGroup G₁] [Group.IsFCGroup G₂] : Group.IsFCGroup (G₁ × G₂) := by
  rw [Group.isFCGroup_iff]; rintro ⟨g₁, g₂⟩
  refine ((Group.isFCGroup_iff.mp ‹_› g₁).prod (Group.isFCGroup_iff.mp ‹_› g₂)).subset ?_
  rintro ⟨x₁, x₂⟩ hx
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx
  obtain ⟨⟨c₁, c₂⟩, hc⟩ := isConj_iff.mp hx
  refine ⟨?_, ?_⟩
  · rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_iff.mpr ⟨c₁, congrArg Prod.fst hc⟩
  · rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_iff.mpr ⟨c₂, congrArg Prod.snd hc⟩

/-- Non-degenerate non-abelian, disconnected, positive-dimensional witness: the compact Lie FC
group `Circle × Equiv.Perm (Fin 3)` satisfies the structure and Frobenius-type limit formula of
`exists_fc_structure_frobenius_formula` at every element. -/
theorem exists_fc_structure_frobenius_formula_circle_prod_perm_three :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    let _ : MeasurableSpace (Circle × Equiv.Perm (Fin 3)) :=
      borel (Circle × Equiv.Perm (Fin 3))
    let _ : BorelSpace (Circle × Equiv.Perm (Fin 3)) := ⟨rfl⟩
    ∃ (Δ : Subgroup (Circle × Equiv.Perm (Fin 3))) (_ : Finite Δ)
      (N : Subgroup (Subgroup.connectedComponentOfOne (Circle × Equiv.Perm (Fin 3)) × Δ))
      (_ : N.Normal) (_ : Finite N)
      (e : ((Subgroup.connectedComponentOfOne (Circle × Equiv.Perm (Fin 3)) × Δ) ⧸ N) ≃ₜ*
        (Circle × Equiv.Perm (Fin 3)))
      (k : ℕ)
      (eT : Subgroup.connectedComponentOfOne (Circle × Equiv.Perm (Fin 3)) ≃ₜ* CompactTorus k),
      ∀ g₀ : Circle × Equiv.Perm (Fin 3),
        Tendsto (fun t ↦
            ((Nat.card N : ℂ) / (Nat.card Δ : ℂ)) *
              ((1 / ((torusIrrepBallOn eT t).card : ℂ)) *
                frobeniusCharSum (fcQuotientIrrepBall e eT t) g₀))
          atTop (𝓝 (commutatorProb (Circle × Equiv.Perm (Fin 3)) g₀ : ℂ)) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let _ : MeasurableSpace (Circle × Equiv.Perm (Fin 3)) := borel (Circle × Equiv.Perm (Fin 3))
  have _ : BorelSpace (Circle × Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have hLie : IsFiniteDimRealLieGroup (Circle × Equiv.Perm (Fin 3)) :=
    isFiniteDimRealLieGroup_circle.prod (isFiniteDimRealLieGroup_of_discreteTopology _)
  have _ := hLie.isTopologicalGroup
  have _ : Group.IsFCGroup (Circle × Equiv.Perm (Fin 3)) := isFCGroup_prod
  have hex := exists_fc_structure_frobenius_formula (G := Circle × Equiv.Perm (Fin 3)) hLie
  dsimp only at hex; obtain ⟨Δ, hΔ, N, hNn, hNf, e, k, eT, -, -, -, hlim⟩ := hex
  exact ⟨Δ, hΔ, N, hNn, hNf, e, k, eT, hlim⟩

end IntendedDomainWitnesses

end Papers.arxiv_2410_12282
