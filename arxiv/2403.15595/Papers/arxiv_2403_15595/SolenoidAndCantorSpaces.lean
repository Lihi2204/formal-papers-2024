module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.ExampleSpaces
public import PaperLib.Dynamics.Ergodic.DyadicSolenoid
public import Mathlib.Topology.Instances.CantorSet
public import PaperLib.AlgebraicTopology.SingularHomology.Suspension
public import PaperLib.Topology.Connected.ArcCharacterization
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Dyadic Solenoid, Cantor Spaces, and Knaster Buckethandle for `arXiv:2403.15595v1`

Constructs the solenoid, Cantor-type, and inverse-limit example continua and topological APIs for
`arXiv:2403.15595v1` under standard Lean axioms: the dyadic solenoid and indecomposable composants
(Example 3.21, Examples 5.19 and 5.25, `main.tex` L996, L1060), Kelley's
property, the Cantor suspension, and the Cantor circle bouquet (`main.tex` L92, L858), and the
Knaster buckethandle continuum with its endpoint composant parameterization (`main.tex` L765–767).
-/

public section
namespace Papers.arxiv_2403_15595
open Set Function TopologicalSpace Topology

/-! ### Section 1: Dyadic Solenoid (`Dynamics.dyadicSolenoid`) and Indecomposable Composants -/
section DyadicSolenoidAndComposants
open Dynamics QuotientAddGroup
/-- The composant of `p` in `X`: the union of all proper subcontinua containing `p`. -/
def composant (X : Type*) [TopologicalSpace X] (p : X) : Set X :=
  {q | ∃ K : Set X, IsContinuum K ∧ K ≠ univ ∧ p ∈ K ∧ q ∈ K}
lemma composant_def (X : Type*) [TopologicalSpace X] (p : X) :
    composant X p = {q : X | ∃ K : Set X, IsContinuum K ∧ K ≠ univ ∧ p ∈ K ∧ q ∈ K} := by rfl
@[simp, grind =] lemma mem_composant_iff {X : Type*} [TopologicalSpace X] {p q : X} :
    q ∈ composant X p ↔ ∃ K : Set X, IsContinuum K ∧ K ≠ univ ∧ p ∈ K ∧ q ∈ K := by
  rw [composant_def]; rfl
theorem notMem_composant_of_isIrreducibleBetween {X : Type*} [TopologicalSpace X] {p q : X}
    (h : IsIrreducibleBetween X p q) : q ∉ composant X p :=
  fun ⟨K, hK, hK_ne, hpK, hqK⟩ ↦ hK_ne (isIrreducibleBetween_iff.mp h K hK hpK hqK)
section ComposantBaire
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
theorem isMeagre_composant_of_isIndecomposableSpace (hX : IsIndecomposableSpace X) (p : X) :
    IsMeagre (composant X p) := by
  obtain ⟨hcomp, _, hind⟩ := isIndecomposableSpace_iff.mp hX
  let S : Set (Set X) := {B ∈ countableBasis X | p ∈ Bᶜ}
  have hsub : composant X p ⊆ ⋃ B : S, connectedComponentIn (B.1ᶜ) p := fun q hq ↦ by
    obtain ⟨K, hK, hK_ne, hpK, hqK⟩ := mem_composant_iff.mp hq
    obtain ⟨z, hz⟩ := nonempty_compl.mpr hK_ne
    obtain ⟨B, hB_basis, _, hBKc⟩ :=
      (isBasis_countableBasis X).mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hz)
    have hKBc : K ⊆ Bᶜ := fun _ hwK hwB ↦ hBKc hwB hwK
    exact mem_iUnion.mpr
      ⟨⟨B, hB_basis, hKBc hpK⟩, hK.isPreconnected.subset_connectedComponentIn hpK hKBc hqK⟩
  have : Countable S := ((countable_countableBasis X).mono (sep_subset _ _)).to_subtype
  refine (isMeagre_iUnion fun B : S ↦ ?_).mono hsub
  have hBc_cl : IsClosed (B.1ᶜ) := ((isBasis_countableBasis X).isOpen B.2.1).isClosed_compl
  have hC_cl : IsClosed (connectedComponentIn (B.1ᶜ) p) := connectedComponentIn_eq_image B.2.2 ▸
    hBc_cl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hC_cont : IsContinuum (connectedComponentIn (B.1ᶜ) p) :=
    ⟨⟨p, mem_connectedComponentIn B.2.2⟩, hcomp.isCompact_univ.of_isClosed_subset hC_cl
      (subset_univ _), isConnected_connectedComponentIn_iff.mpr B.2.2⟩
  have hC_ne : connectedComponentIn (B.1ᶜ) p ≠ univ := fun hEq ↦
    let ⟨w, hwB⟩ := nonempty_iff_ne_empty.mpr fun h0 ↦ empty_notMem_countableBasis X (h0 ▸ B.2.1)
    (connectedComponentIn_subset (B.1ᶜ) p (hEq.symm ▸ mem_univ w)) hwB
  exact (hC_cl.isNowhereDense_iff.mpr (hind _ hC_cont hC_ne)).isMeagre
theorem exists_mem_isIrreducibleBetween_of_isIndecomposableSpace (hX : IsIndecomposableSpace X)
    (p : X) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ q ∈ U, IsIrreducibleBetween X p q := by
  have : CompactSpace X := (isIndecomposableSpace_iff.mp hX).1
  obtain ⟨q, hqU, hq_not⟩ := not_subset.mp fun hsub : U ⊆ composant X p ↦
    not_isMeagre_of_isOpen hUo hUne ((isMeagre_composant_of_isIndecomposableSpace hX p).mono hsub)
  exact ⟨q, hqU, isIrreducibleBetween_iff.mpr fun K hK hpK hqK ↦ by_contra fun hK_ne ↦
    hq_not (mem_composant_iff.mpr ⟨K, hK, hK_ne, hpK, hqK⟩)⟩
theorem exists_isIrreducibleBetween_of_isIndecomposableSpace (hX : IsIndecomposableSpace X)
    (p : X) : ∃ q : X, IsIrreducibleBetween X p q :=
  let ⟨q, _, h⟩ := exists_mem_isIrreducibleBetween_of_isIndecomposableSpace hX p isOpen_univ
    ⟨p, mem_univ p⟩; ⟨q, h⟩
theorem exists_notMem_composant_of_isIndecomposableSpace (hX : IsIndecomposableSpace X) (p : X) :
    ∃ q : X, q ∉ composant X p :=
  (exists_isIrreducibleBetween_of_isIndecomposableSpace hX p).imp
    fun _ ↦ notMem_composant_of_isIrreducibleBetween
theorem IsIndecomposableSpace.isIrreducibleContinuum (hX : IsIndecomposableSpace X) :
    IsIrreducibleContinuum X := by
  have : ConnectedSpace X := (isIndecomposableSpace_iff.mp hX).2.1
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  exact isIrreducibleContinuum_iff.mpr
    ⟨p, exists_isIrreducibleBetween_of_isIndecomposableSpace hX p⟩
end ComposantBaire
/-- Canonical injective continuous one-parameter subgroup `ℝ →+ dyadicSolenoid`. -/
noncomputable def solenoidRealHom : ℝ →+ dyadicSolenoid :=
  dyadicSolenoidEquivAdelicInt.symm.toAddMonoidHom.comp
    ((mk' intDyadicDiagHom.range).comp (AddMonoidHom.inl ℝ ℤ_[2]))
lemma solenoidRealHom_def (s : ℝ) :
    solenoidRealHom s = dyadicSolenoidEquivAdelicInt.symm (mk (s, (0 : ℤ_[2]))) := by rfl
@[simp, grind =] lemma solenoidRealHom_apply (s : ℝ) :
    solenoidRealHom s = dyadicSolenoidEquivAdelicInt.symm (mk (s, (0 : ℤ_[2]))) := by rfl
theorem continuous_solenoidRealHom : Continuous solenoidRealHom :=
  dyadicSolenoidEquivAdelicInt.symm.continuous.comp
    (continuous_mk.comp (continuous_id.prodMk continuous_const))
theorem injective_solenoidRealHom : Function.Injective solenoidRealHom := by
  rw [injective_iff_map_eq_zero]; intro s hs
  have hmk : (mk (s, (0 : ℤ_[2])) : (ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) = 0 := by
    simpa [solenoidRealHom_apply] using congrArg dyadicSolenoidEquivAdelicInt hs
  rw [QuotientAddGroup.eq_zero_iff] at hmk; obtain ⟨m, hm⟩ := hmk
  rw [intDyadicDiagHom_apply, Prod.mk.injEq] at hm
  simpa [Int.cast_eq_zero.mp hm.2] using hm.1.symm
private lemma exists_solenoidRealHom_shift {U : Set dyadicSolenoid} (hUo : IsOpen U)
    {x : dyadicSolenoid} (hxU : x ∈ U) : ∃ (s : ℝ) (m₀ : ℤ) (n : ℕ), ∀ k : ℤ,
      solenoidRealHom (s - ((m₀ + k * (2 : ℤ) ^ n : ℤ) : ℝ)) ∈ U := by
  let eAd := dyadicSolenoidEquivAdelicInt; obtain ⟨⟨s, z⟩, hsz⟩ := mk_surjective (eAd x)
  have hx_eq : x = eAd.symm (mk (s, z)) := by simpa [eAd] using congrArg eAd.symm hsz.symm
  let W : Set (ℝ × ℤ_[2]) := (fun p ↦ eAd.symm (mk ((s, z) - p))) ⁻¹' U
  have hW_open : IsOpen W := hUo.preimage <| eAd.symm.continuous.comp <|
    continuous_mk.comp (continuous_const.sub continuous_id)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hW_open (0, 0)
    (by change eAd.symm (mk ((s, z) - 0)) ∈ U; simpa [hx_eq] using hxU)
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 hε_pos; refine ⟨s, z.appr n, n, fun k ↦ ?_⟩
  let m : ℤ := z.appr n + k * (2 : ℤ) ^ n
  have hspan : z - (m : ℤ_[2]) ∈ Ideal.span {(2 : ℤ_[2]) ^ n} := by
    rw [show z - (m : ℤ_[2]) = (z - ((z.appr n : ℤ) : ℤ_[2])) - (k : ℤ_[2]) * (2 : ℤ_[2]) ^ n by
      dsimp [m]; push_cast; ring]
    exact Ideal.sub_mem _ (PadicInt.appr_spec n z)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have hnorm := (PadicInt.norm_le_pow_iff_mem_span_pow (z - (m : ℤ_[2])) n).mpr hspan
  have hmemU := hball (show dist ((0 : ℝ), z - (m : ℤ_[2])) (0, 0) < ε by
    rw [Prod.dist_eq, dist_self, dist_zero_right]; exact max_lt hε_pos (hnorm.trans_lt hn))
  have hmk_eq : (mk ((s, z) - (0, z - (m : ℤ_[2]))) : (ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) =
      mk (s - m, 0) := by
    rw [QuotientAddGroup.eq]; refine ⟨-m, ?_⟩; ext <;> simp [intDyadicDiagHom_apply]; ring
  rw [solenoidRealHom_apply, ← hmk_eq]; exact hmemU
theorem dense_solenoidRealHom_Ici_of (a : ℝ) : Dense (solenoidRealHom '' Ici a) := by
  intro x; rw [mem_closure_iff]; intro U hUo hxU
  obtain ⟨s, m₀, n, hmem⟩ := exists_solenoidRealHom_shift hUo hxU
  obtain ⟨K, hK⟩ := exists_nat_gt (a - (s - m₀))
  have hK_le : (K : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ n :=
    le_mul_of_one_le_right (Nat.cast_nonneg K) (one_le_pow₀ (by norm_num))
  exact ⟨_, hmem (-(K : ℤ)), _, mem_Ici.mpr (by push_cast; linarith), rfl⟩
theorem dense_solenoidRealHom_Iic_of (a : ℝ) : Dense (solenoidRealHom '' Iic a) := by
  intro x; rw [mem_closure_iff]; intro U hUo hxU
  obtain ⟨s, m₀, n, hmem⟩ := exists_solenoidRealHom_shift hUo hxU
  obtain ⟨K, hK⟩ := exists_nat_gt ((s - m₀) - a)
  have hK_le : (K : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ n :=
    le_mul_of_one_le_right (Nat.cast_nonneg K) (one_le_pow₀ (by norm_num))
  exact ⟨_, hmem (K : ℤ), _, mem_Iic.mpr (by push_cast; linarith), rfl⟩
theorem dense_solenoidRealHom_Ici : Dense (solenoidRealHom '' Ici (0 : ℝ)) :=
  dense_solenoidRealHom_Ici_of 0
theorem dense_solenoidRealHom_Iic : Dense (solenoidRealHom '' Iic (0 : ℝ)) :=
  dense_solenoidRealHom_Iic_of 0
theorem denseRange_solenoidRealHom : DenseRange solenoidRealHom :=
  dense_solenoidRealHom_Ici.mono (image_subset_range _ _)
theorem connectedSpace_dyadicSolenoid : ConnectedSpace dyadicSolenoid :=
  connectedSpace_iff_univ.mpr <|
    denseRange_solenoidRealHom.closure_eq ▸ (isConnected_range continuous_solenoidRealHom).closure
scoped instance instConnectedSpaceDyadicSolenoid : ConnectedSpace dyadicSolenoid :=
  connectedSpace_dyadicSolenoid
/-- Standard arc `solenoidRealHom '' [0, 1]` inside `dyadicSolenoid`. -/
noncomputable def solenoidArcSet : Set dyadicSolenoid := solenoidRealHom '' Icc (0 : ℝ) 1
lemma solenoidArcSet_def : solenoidArcSet = solenoidRealHom '' Icc (0 : ℝ) 1 := by rfl
/-- Homeomorphism `unitInterval ≃ₜ solenoidArcSet` witnessing that `solenoidArcSet` is an arc. -/
noncomputable def solenoidArcHomeomorph : unitInterval ≃ₜ solenoidArcSet :=
  (Continuous.subtype_mk (continuous_solenoidRealHom.comp continuous_subtype_val)
    fun t : unitInterval ↦ ⟨t.1, t.2, rfl⟩).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun t : unitInterval ↦ (⟨solenoidRealHom t.1, ⟨t.1, t.2, rfl⟩⟩ :
      solenoidArcSet)) ⟨fun _ _ h ↦
        Subtype.ext (injective_solenoidRealHom (congrArg Subtype.val h)),
        by rintro ⟨_, t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩⟩)
@[simp, grind =] lemma solenoidArcHomeomorph_coe (t : unitInterval) :
    (solenoidArcHomeomorph t : dyadicSolenoid) = solenoidRealHom t.1 := by rfl
theorem isArcSubset_solenoidArcSet : IsArcSubset solenoidArcSet := ⟨solenoidArcHomeomorph.symm⟩
private lemma exists_neg_coord_sub {V : Set dyadicSolenoid} (hVo : IsOpen V) {z : dyadicSolenoid}
    (hz : z ∈ V) :
    ∃ N : ℕ, ∀ L ≥ N, {x : dyadicSolenoid | x.1 (-(L : ℤ)) = z.1 (-(L : ℤ))} ⊆ V := by
  have heq_le : ∀ {x y : dyadicSolenoid} {a b : ℤ}, a ≤ b → x.1 a = y.1 a → x.1 b = y.1 b := by
    intro x y a b hab h; obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
    induction k with
    | zero => simpa using h
    | succ k ih => rw [show a + ↑(k + 1) = (a + ↑k) + 1 by omega,
        (mem_dyadicSolenoid_iff.mp x.2) _, (mem_dyadicSolenoid_iff.mp y.2) _, ih (by omega)]
  obtain ⟨O, hO_op, rfl⟩ := isOpen_induced_iff.mp hVo
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hO_op z.1 hz
  refine ⟨I.sup fun i ↦ (-i).toNat, fun L hL x hx ↦ hpi fun i hi ↦ ?_⟩
  have hsup : (-i).toNat ≤ L := (Finset.le_sup (f := fun j : ℤ ↦ (-j).toNat) hi).trans hL
  exact heq_le (b := i) (by omega) hx ▸ (hu i hi).2
private lemma shift_iter_coe (n : ℕ) (x : dyadicSolenoid) (k : ℤ) :
    (dyadicSolenoidShift^[n] x).1 k = x.1 (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, dyadicSolenoidShift_apply_coe, ih]
    exact congrArg x.1 (by omega)
theorem isIndecomposableSpace_dyadicSolenoid : IsIndecomposableSpace dyadicSolenoid := by
  rw [isIndecomposableSpace_iff]; refine ⟨inferInstance, connectedSpace_dyadicSolenoid, ?_⟩
  intro K hK hK_ne; by_contra hint_ne; obtain ⟨y, hy_int⟩ := nonempty_iff_ne_empty.mpr hint_ne
  obtain ⟨U, hUK, hUo, hyU⟩ := mem_interior.mp hy_int
  obtain ⟨M, hM⟩ := exists_neg_coord_sub hUo hyU
  have hproj_univ : ∀ L ≥ M, (fun x : dyadicSolenoid ↦ x.1 (-(L : ℤ))) '' K = univ := by
    intro L hML; by_contra hne_univ; obtain ⟨w, hw⟩ := nonempty_compl.mpr hne_univ
    obtain ⟨c, rfl⟩ := mk_surjective w; obtain ⟨s₀, hs₀⟩ := mk_surjective (y.1 (-(L : ℤ)))
    let mL : ℤ := -((L + 1 : ℕ) : ℤ); have hmL : mL + 1 = -(L : ℤ) := by dsimp [mL]; omega
    have hlift : ∀ a : ℝ, (((2 : ℕ) : ℝ) * a : UnitAddCircle) = y.1 (-(L : ℤ)) →
        ∃ x ∈ K, x.1 mL = (a : UnitAddCircle) := fun a ha ↦ by
      obtain ⟨z, hz⟩ := surjective_dyadicSolenoidProj (a : UnitAddCircle)
      let x := dyadicSolenoidShift^[L + 1] z
      have hx_mL : x.1 mL = (a : UnitAddCircle) := by simpa [x, mL, shift_iter_coe] using hz
      refine ⟨x, hUK (hM L hML ?_), hx_mL⟩; have hrel := (mem_dyadicSolenoid_iff.mp x.2) mL
      rwa [hmL, hx_mL, ← mk_nsmul, nsmul_eq_mul, ha] at hrel
    obtain ⟨x₁, hx₁_K, hx₁_p⟩ := hlift (s₀ / 2)
      (by rw [show ((2 : ℕ) : ℝ) * (s₀ / 2) = s₀ by push_cast; ring, hs₀])
    obtain ⟨x₂, hx₂_K, hx₂_p⟩ := hlift (s₀ / 2 + 1 / 2)
      (by rw [show ((2 : ℕ) : ℝ) * (s₀ / 2 + 1 / 2) = s₀ + 1 by push_cast; ring,
        mk_add, AddCircle.coe_period, add_zero, hs₀])
    let ψ : UnitAddCircle → ℝ :=
      fun q ↦ (AddCircle.toCircle (q - ((c / 2 : ℝ) : UnitAddCircle)) : ℂ).im
    have hψ_mk : ∀ r : ℝ, ψ (r : UnitAddCircle) = Real.sin (Real.pi * (2 * r - c)) := fun r ↦ by
      dsimp [ψ]; rw [← mk_sub, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im]; exact congrArg Real.sin (by ring)
    have hψ_cont : Continuous (fun x : dyadicSolenoid ↦ ψ (x.1 mL)) :=
      (Complex.continuous_im.comp continuous_subtype_val).comp <|
        AddCircle.continuous_toCircle.comp <|
          ((continuous_apply mL).comp continuous_subtype_val).sub continuous_const
    have hψ_ne : ∀ x ∈ K, ψ (x.1 mL) ≠ 0 := fun x hxK h0 ↦ by
      obtain ⟨r, hr⟩ := mk_surjective (x.1 mL)
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp (by rwa [← hr, hψ_mk] at h0)
      have h2r : ((2 : ℕ) : ℝ) * r = c + m • (1 : ℝ) := by
        rw [zsmul_eq_mul, mul_one]; push_cast
        exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      have hrel := (mem_dyadicSolenoid_iff.mp x.2) mL
      rw [hmL, ← hr, ← mk_nsmul, nsmul_eq_mul, h2r, mk_add, mk_zsmul, AddCircle.coe_period,
        zsmul_zero, add_zero] at hrel; exact hw ⟨x, hxK, hrel⟩
    have hψ2 : ψ (x₂.1 mL) = -ψ (x₁.1 mL) := by
      rw [hx₁_p, hx₂_p, hψ_mk, hψ_mk, ← Real.sin_add_pi]; exact congrArg Real.sin (by ring)
    have hconn := hK.isPreconnected.image _ hψ_cont.continuousOn
    obtain ⟨x₀, hx₀K, hx₀0⟩ : (0 : ℝ) ∈ (fun x : dyadicSolenoid ↦ ψ (x.1 mL)) '' K := by
      rcases lt_or_gt_of_ne (hψ_ne x₁ hx₁_K) with hneg | hpos
      · exact hconn.ordConnected.out ⟨x₁, hx₁_K, rfl⟩ ⟨x₂, hx₂_K, rfl⟩ ⟨hneg.le, by linarith⟩
      · exact hconn.ordConnected.out ⟨x₂, hx₂_K, rfl⟩ ⟨x₁, hx₁_K, rfl⟩ ⟨by linarith, hpos.le⟩
    exact hψ_ne x₀ hx₀K hx₀0
  refine hK_ne (eq_univ_of_forall fun z ↦ hK.isClosed.closure_eq ▸ mem_closure_iff.mpr ?_)
  intro V hVo hzV; obtain ⟨N, hN⟩ := exists_neg_coord_sub hVo hzV; let K₀ : ℕ := max M N
  obtain ⟨x, hxK, hxL⟩ : z.1 (-(K₀ : ℤ)) ∈ (fun x : dyadicSolenoid ↦ x.1 (-(K₀ : ℤ))) '' K := by
    rw [hproj_univ K₀ (le_max_left _ _)]; exact mem_univ _
  exact ⟨x, hN K₀ (le_max_right _ _) hxL, hxK⟩
theorem exists_isIrreducibleBetween_dyadicSolenoid (p : dyadicSolenoid) :
    ∃ q : dyadicSolenoid, IsIrreducibleBetween dyadicSolenoid p q :=
  exists_isIrreducibleBetween_of_isIndecomposableSpace isIndecomposableSpace_dyadicSolenoid p
theorem isIrreducibleContinuum_dyadicSolenoid : IsIrreducibleContinuum dyadicSolenoid :=
  isIndecomposableSpace_dyadicSolenoid.isIrreducibleContinuum
end DyadicSolenoidAndComposants

/-! ### Section 2: Cantor Suspension, Kelley's Property, and Cantor Circle Bouquet -/
section CantorSpaces
open TauCeti TauCeti.TopologicalSuspension
/-- Kelley's property on a pseudometric space: nearby points lie in Hausdorff-close continua. -/
def IsKelleySpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ⦃p q : X⦄, dist p q < δ → ∀ ⦃A : Set X⦄,
    IsContinuum A → p ∈ A → ∃ B : Set X, IsContinuum B ∧ q ∈ B ∧ Metric.hausdorffDist A B < ε
lemma isKelleySpace_def (X : Type*) [PseudoMetricSpace X] : IsKelleySpace X =
    (∀ ε > 0, ∃ δ > 0, ∀ ⦃p q : X⦄, dist p q < δ → ∀ ⦃A : Set X⦄, IsContinuum A → p ∈ A →
      ∃ B : Set X, IsContinuum B ∧ q ∈ B ∧ Metric.hausdorffDist A B < ε) := by rfl
@[simp, grind =] lemma isKelleySpace_iff {X : Type*} [PseudoMetricSpace X] : IsKelleySpace X ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃p q : X⦄, dist p q < δ → ∀ ⦃A : Set X⦄, IsContinuum A → p ∈ A →
      ∃ B : Set X, IsContinuum B ∧ q ∈ B ∧ Metric.hausdorffDist A B < ε := by
  rw [isKelleySpace_def]
theorem compactSpace_topologicalSuspension (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    CompactSpace (TopologicalSuspension X) :=
  isCompact_univ_iff.mp <| (isQuotientMap_sumElim (X := X)).surjective.range_eq ▸
    isCompact_range (isQuotientMap_sumElim (X := X)).continuous
scoped instance instCompactSpaceCantorSet : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet
scoped instance instNonemptyCantorSet : Nonempty cantorSet := ⟨⟨0, zero_mem_cantorSet⟩⟩
scoped instance instCompactSpaceTopologicalSuspension {X : Type*} [TopologicalSpace X]
    [CompactSpace X] : CompactSpace (TopologicalSuspension X) :=
  compactSpace_topologicalSuspension X
/-- Planar closed embedding `(t * (1 - t) * c, t)` of `TopologicalSuspension cantorSet`. -/
noncomputable def cantorSuspensionEmbed : C(TopologicalSuspension cantorSet, ℝ × ℝ) :=
  TopologicalSuspension.lift (0, 0) (0, 1)
    ⟨fun p : unitInterval × cantorSet ↦ ((p.1 : ℝ) * (1 - (p.1 : ℝ)) * (p.2 : ℝ), (p.1 : ℝ)),
      by fun_prop⟩ (fun _ ↦ by simp) (fun _ ↦ by simp)
@[simp, grind =] lemma cantorSuspensionEmbed_north :
    cantorSuspensionEmbed (north cantorSet) = (0, 0) := lift_north _ _
@[simp, grind =] lemma cantorSuspensionEmbed_south :
    cantorSuspensionEmbed (south cantorSet) = (0, 1) := lift_south _ _
@[simp, grind =] lemma cantorSuspensionEmbed_mkSusp (p : unitInterval × cantorSet) :
    cantorSuspensionEmbed (mkSusp cantorSet p) =
      ((p.1 : ℝ) * (1 - (p.1 : ℝ)) * (p.2 : ℝ), (p.1 : ℝ)) := lift_mkSusp _ _ p
theorem surjective_mkSusp_cantorSet : Function.Surjective (mkSusp cantorSet) := fun z ↦ by
  induction z using TopologicalSuspension.ind with
  | hnorth => exact ⟨(0, ⟨0, zero_mem_cantorSet⟩), mkSusp_eq_north_iff.mpr rfl⟩
  | hsouth => exact ⟨(1, ⟨0, zero_mem_cantorSet⟩), mkSusp_eq_south_iff.mpr rfl⟩
  | hmerid p => exact ⟨p, rfl⟩
theorem injective_cantorSuspensionEmbed : Function.Injective cantorSuspensionEmbed := by
  intro z₁ z₂ hEq; obtain ⟨⟨t₁, c₁⟩, rfl⟩ := surjective_mkSusp_cantorSet z₁
  obtain ⟨⟨t₂, c₂⟩, rfl⟩ := surjective_mkSusp_cantorSet z₂
  rw [cantorSuspensionEmbed_mkSusp, cantorSuspensionEmbed_mkSusp, Prod.mk.injEq] at hEq
  obtain ⟨hfst, ht⟩ := hEq; obtain rfl : t₁ = t₂ := Subtype.ext ht
  by_cases ht0 : t₁ = 0; · subst ht0; simp
  by_cases ht1 : t₁ = 1; · subst ht1; simp
  have hprod : (t₁ : ℝ) * (1 - (t₁ : ℝ)) ≠ 0 := mul_ne_zero (Subtype.coe_ne_coe.mpr ht0)
    (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr ht1).symm)
  exact congrArg (fun c ↦ mkSusp cantorSet (t₁, c)) (Subtype.ext (mul_left_cancel₀ hprod hfst))
theorem isClosedEmbedding_cantorSuspensionEmbed : IsClosedEmbedding cantorSuspensionEmbed :=
  cantorSuspensionEmbed.continuous.isClosedEmbedding injective_cantorSuspensionEmbed
theorem isClosedEmbedding_cantorSuspension :
    ∃ f : TopologicalSuspension cantorSet → ℝ × ℝ, IsClosedEmbedding f :=
  ⟨cantorSuspensionEmbed, isClosedEmbedding_cantorSuspensionEmbed⟩
scoped instance instT2SpaceTopologicalSuspensionCantorSet :
    T2Space (TopologicalSuspension cantorSet) :=
  isClosedEmbedding_cantorSuspensionEmbed.isEmbedding.t2Space
scoped instance instSecondCountableTopologicalSuspensionCantorSet :
    SecondCountableTopology (TopologicalSuspension cantorSet) :=
  isClosedEmbedding_cantorSuspensionEmbed.isEmbedding.isInducing.secondCountableTopology
/-- Metric subspace of `ℝ × ℝ` realizing the suspension over `cantorSet`. -/
abbrev CantorSuspension : Type := ↥(range cantorSuspensionEmbed)
/-- Canonical homeomorphism `TopologicalSuspension cantorSet ≃ₜ CantorSuspension`. -/
noncomputable def cantorSuspensionHomeomorph :
    TopologicalSuspension cantorSet ≃ₜ CantorSuspension :=
  isClosedEmbedding_cantorSuspensionEmbed.isEmbedding.toHomeomorph
@[simp, grind =] lemma cantorSuspensionHomeomorph_coe (z : TopologicalSuspension cantorSet) :
    (cantorSuspensionHomeomorph z : ℝ × ℝ) = cantorSuspensionEmbed z := by rfl
/-- North vertex `(0, 0)` of `CantorSuspension`. -/
noncomputable def cantorSuspensionNorth : CantorSuspension :=
  cantorSuspensionHomeomorph (north cantorSet)
/-- South vertex `(0, 1)` of `CantorSuspension`. -/
noncomputable def cantorSuspensionSouth : CantorSuspension :=
  cantorSuspensionHomeomorph (south cantorSet)
/-- Meridian quotient map `unitInterval × cantorSet → CantorSuspension`. -/
noncomputable def cantorSuspensionMerid : C(unitInterval × cantorSet, CantorSuspension) :=
  ⟨cantorSuspensionHomeomorph ∘ mkSusp cantorSet,
    cantorSuspensionHomeomorph.continuous.comp (mkSusp cantorSet).continuous⟩
@[simp, grind =] lemma cantorSuspensionNorth_coe : (cantorSuspensionNorth : ℝ × ℝ) = (0, 0) :=
  cantorSuspensionEmbed_north
@[simp, grind =] lemma cantorSuspensionSouth_coe : (cantorSuspensionSouth : ℝ × ℝ) = (0, 1) :=
  cantorSuspensionEmbed_south
@[simp, grind =] lemma cantorSuspensionMerid_coe (p : unitInterval × cantorSet) :
    (cantorSuspensionMerid p : ℝ × ℝ) = ((p.1 : ℝ) * (1 - (p.1 : ℝ)) * (p.2 : ℝ), (p.1 : ℝ)) :=
  cantorSuspensionEmbed_mkSusp p
@[simp] lemma cantorSuspensionMerid_zero (c : cantorSet) :
    cantorSuspensionMerid (0, c) = cantorSuspensionNorth :=
  congrArg cantorSuspensionHomeomorph (mkSusp_zero c)
@[simp] lemma cantorSuspensionMerid_one (c : cantorSet) :
    cantorSuspensionMerid (1, c) = cantorSuspensionSouth :=
  congrArg cantorSuspensionHomeomorph (mkSusp_one c)
@[simp] lemma cantorSuspensionMerid_eq_north_iff {p : unitInterval × cantorSet} :
    cantorSuspensionMerid p = cantorSuspensionNorth ↔ p.1 = 0 :=
  cantorSuspensionHomeomorph.injective.eq_iff.trans mkSusp_eq_north_iff
@[simp] lemma cantorSuspensionMerid_eq_south_iff {p : unitInterval × cantorSet} :
    cantorSuspensionMerid p = cantorSuspensionSouth ↔ p.1 = 1 :=
  cantorSuspensionHomeomorph.injective.eq_iff.trans mkSusp_eq_south_iff
theorem surjective_cantorSuspensionMerid : Function.Surjective cantorSuspensionMerid :=
  cantorSuspensionHomeomorph.surjective.comp surjective_mkSusp_cantorSet
instance instCompactSpaceCantorSuspension : CompactSpace CantorSuspension :=
  cantorSuspensionHomeomorph.compactSpace
instance instConnectedSpaceCantorSuspension : ConnectedSpace CantorSuspension :=
  connectedSpace_iff_univ.mpr <| cantorSuspensionHomeomorph.surjective.range_eq ▸
    isConnected_range cantorSuspensionHomeomorph.continuous
instance instNontrivialCantorSuspension : Nontrivial CantorSuspension :=
  ⟨⟨cantorSuspensionNorth, cantorSuspensionSouth, fun h ↦ by
    have := congrArg (fun z : CantorSuspension ↦ z.1.2) h; norm_num at this⟩⟩
/-- Setoid on `cantorSet × Circle` collapsing `cantorSet × {1}` to a single basepoint. -/
def cantorCircleSetoid : Setoid (cantorSet × Circle) where
  r p q := (p.2 = 1 ∧ q.2 = 1) ∨ p = q
  iseqv := {
    refl _ := Or.inr rfl
    symm h := h.elim (fun ⟨hp, hq⟩ ↦ Or.inl ⟨hq, hp⟩) (Or.inr ∘ Eq.symm)
    trans h1 h2 := by
      rcases h1 with ⟨hp, _⟩ | rfl
      · rcases h2 with ⟨-, hr⟩ | rfl <;> exact Or.inl ⟨hp, by assumption⟩
      · exact h2 }
/-- Bouquet of a Cantor set of circles obtained by collapsing `cantorSet × {1}`. -/
def CantorCircleBouquet : Type := Quotient cantorCircleSetoid
instance instTopologicalSpaceCantorCircleBouquet : TopologicalSpace CantorCircleBouquet :=
  inferInstanceAs (TopologicalSpace (Quotient cantorCircleSetoid))
/-- Quotient map `cantorSet × Circle → CantorCircleBouquet`. -/
def cantorCircleMk : C(cantorSet × Circle, CantorCircleBouquet) :=
  ⟨Quotient.mk cantorCircleSetoid, continuous_quot_mk⟩
/-- Distinguished basepoint `[cantorSet × {1}]` of `CantorCircleBouquet`. -/
noncomputable def cantorCircleBase : CantorCircleBouquet :=
  cantorCircleMk (⟨0, zero_mem_cantorSet⟩, 1)
@[simp, grind =] lemma cantorCircleMk_one (c : cantorSet) :
    cantorCircleMk (c, 1) = cantorCircleBase := Quotient.sound (Or.inl ⟨rfl, rfl⟩)
@[simp, grind =] lemma cantorCircleMk_eq_iff {p q : cantorSet × Circle} :
    cantorCircleMk p = cantorCircleMk q ↔ (p.2 = 1 ∧ q.2 = 1) ∨ p = q :=
  Quotient.eq (r := cantorCircleSetoid)
@[simp, grind =] lemma cantorCircleMk_eq_base_iff {p : cantorSet × Circle} :
    cantorCircleMk p = cantorCircleBase ↔ p.2 = 1 :=
  (cantorCircleMk_eq_iff (q := (⟨0, zero_mem_cantorSet⟩, 1))).trans
    ⟨fun h ↦ h.elim And.left (congrArg Prod.snd), fun hp ↦ Or.inl ⟨hp, rfl⟩⟩
theorem isQuotientMap_cantorCircleMk : IsQuotientMap cantorCircleMk := isQuotientMap_quot_mk
instance instCompactSpaceCantorCircleBouquet : CompactSpace CantorCircleBouquet :=
  isCompact_univ_iff.mp <| isQuotientMap_cantorCircleMk.surjective.range_eq ▸
    isCompact_range cantorCircleMk.continuous
private noncomputable def ccToProd : CantorCircleBouquet → ℝ × Circle :=
  Quotient.lift (fun p : cantorSet × Circle ↦ (‖(p.2 : ℂ) - 1‖ * (p.1 : ℝ), p.2))
    fun _ _ hpq ↦ hpq.elim (fun ⟨hp, hq⟩ ↦ by simp [hp, hq]) fun hEq ↦ by rw [hEq]
private lemma ccToProd_mk (p : cantorSet × Circle) :
    ccToProd (cantorCircleMk p) = (‖(p.2 : ℂ) - 1‖ * (p.1 : ℝ), p.2) := rfl
private lemma cont_ccToProd : Continuous ccToProd := Continuous.quotient_lift (by fun_prop) _
private lemma inj_ccToProd : Function.Injective ccToProd := by
  intro a b hab; obtain ⟨p, rfl⟩ := isQuotientMap_cantorCircleMk.surjective a
  obtain ⟨q, rfl⟩ := isQuotientMap_cantorCircleMk.surjective b
  rw [ccToProd_mk, ccToProd_mk] at hab; rw [cantorCircleMk_eq_iff]
  obtain ⟨hfst, hz⟩ := Prod.mk.inj hab; by_cases hp1 : p.2 = 1; · exact Or.inl ⟨hp1, hz ▸ hp1⟩
  have hnorm : ‖(p.2 : ℂ) - 1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hp1))
  rw [← hz] at hfst; exact Or.inr (Prod.ext (Subtype.ext (mul_left_cancel₀ hnorm hfst)) hz)
instance instT2SpaceCantorCircleBouquet : T2Space CantorCircleBouquet :=
  (cont_ccToProd.isClosedEmbedding inj_ccToProd).isEmbedding.t2Space
instance instSecondCountableCantorCircleBouquet : SecondCountableTopology CantorCircleBouquet :=
  (cont_ccToProd.isClosedEmbedding inj_ccToProd).isEmbedding.isInducing.secondCountableTopology
instance instConnectedSpaceCantorCircleBouquet : ConnectedSpace CantorCircleBouquet :=
  connectedSpace_iff_univ.mpr <| by
    have hcov : (univ : Set CantorCircleBouquet) =
        ⋃ c : cantorSet, range (fun w : Circle ↦ cantorCircleMk (c, w)) :=
      (eq_univ_of_forall fun x ↦ let ⟨⟨c, z⟩, hx⟩ := isQuotientMap_cantorCircleMk.surjective x
        mem_iUnion.mpr ⟨c, mem_range.mpr ⟨z, hx⟩⟩).symm
    rw [hcov]
    exact ⟨⟨cantorCircleBase, mem_iUnion.mpr ⟨⟨0, zero_mem_cantorSet⟩, 1, cantorCircleMk_one _⟩⟩,
      isPreconnected_iUnion ⟨cantorCircleBase, mem_iInter.mpr fun c ↦ ⟨1, cantorCircleMk_one c⟩⟩
        fun _ ↦ (isConnected_range (cantorCircleMk.continuous.comp
          (continuous_const.prodMk continuous_id))).isPreconnected⟩
instance instNontrivialCantorCircleBouquet : Nontrivial CantorCircleBouquet :=
  ⟨⟨cantorCircleBase, cantorCircleMk (⟨0, zero_mem_cantorSet⟩, -1), fun h ↦ by
    have := congrArg (Subtype.val : Circle → ℂ) (cantorCircleMk_eq_base_iff.mp h.symm)
    norm_num at this⟩⟩
theorem exists_mk_of_ne_cantorCircleBase {x : CantorCircleBouquet} (hx : x ≠ cantorCircleBase) :
    ∃ p : cantorSet × Circle, cantorCircleMk p = x ∧ p.2 ≠ 1 ∧ ‖(p.2 : ℂ) - 1‖ ≠ 0 := by
  obtain ⟨p, rfl⟩ := isQuotientMap_cantorCircleMk.surjective x
  have hp1 : p.2 ≠ 1 := fun h ↦ hx (cantorCircleMk_eq_base_iff.mpr h)
  exact ⟨p, rfl, hp1, norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hp1))⟩
/-- Homeomorphism `CantorCircleBouquet \ {cantorCircleBase} ≃ₜ cantorSet × (Circle \ {1})`. -/
noncomputable def cantorCircleComplBaseHomeomorph :
    ↥({cantorCircleBase}ᶜ : Set CantorCircleBouquet) ≃ₜ
      cantorSet × ↥({(1 : Circle)}ᶜ : Set Circle) := by
  let U := ↥({cantorCircleBase}ᶜ : Set CantorCircleBouquet)
  have hrep : ∀ x : U, (ccToProd x.1).2 ≠ 1 ∧ ‖((ccToProd x.1).2 : ℂ) - 1‖ ≠ 0 ∧
      (ccToProd x.1).1 / ‖((ccToProd x.1).2 : ℂ) - 1‖ ∈ cantorSet := fun x ↦ by
    obtain ⟨p, hp, hp1, hnz⟩ := exists_mk_of_ne_cantorCircleBase x.2
    rw [← hp, ccToProd_mk]; exact ⟨hp1, hnz, by simp [mul_div_cancel_left₀ _ hnz]⟩
  let g : cantorSet × ↥({(1 : Circle)}ᶜ : Set Circle) → U := fun p ↦ ⟨cantorCircleMk (p.1, p.2.1),
    fun h ↦ p.2.2 (cantorCircleMk_eq_base_iff.mp (mem_singleton_iff.mp h))⟩
  let inv : U → cantorSet × ↥({(1 : Circle)}ᶜ : Set Circle) := fun x ↦
    (⟨(ccToProd x.1).1 / ‖((ccToProd x.1).2 : ℂ) - 1‖, (hrep x).2.2⟩,
      ⟨(ccToProd x.1).2, (hrep x).1⟩)
  have hw : Continuous (fun x : U ↦ ccToProd x.1) := cont_ccToProd.comp continuous_subtype_val
  have hinv_c : Continuous inv := (Continuous.subtype_mk (Continuous.div (continuous_fst.comp hw)
    (continuous_norm.comp ((continuous_subtype_val.comp (continuous_snd.comp hw)).sub
      continuous_const)) fun x ↦ (hrep x).2.1) _).prodMk
        (Continuous.subtype_mk (continuous_snd.comp hw) _)
  have hg_c : Continuous g := (cantorCircleMk.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  refine ⟨⟨inv, g, fun x ↦ ?_, fun ⟨c, z, hz⟩ ↦ ?_⟩, hinv_c, hg_c⟩
  · obtain ⟨p, hp, -, hnz⟩ := exists_mk_of_ne_cantorCircleBase x.2
    apply Subtype.ext; change cantorCircleMk _ = x.1; rw [← hp]
    refine cantorCircleMk_eq_iff.mpr (Or.inr (Prod.ext (Subtype.ext ?_) ?_)) <;>
      dsimp [inv] <;> rw [← hp, ccToProd_mk]
    exact mul_div_cancel_left₀ _ hnz
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> dsimp [inv, g] <;> rw [ccToProd_mk]
    exact mul_div_cancel_left₀ _
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hz)))
@[simp, grind =] lemma cantorCircleComplBaseHomeomorph_symm_coe
    (p : cantorSet × ↥({(1 : Circle)}ᶜ : Set Circle)) :
    (cantorCircleComplBaseHomeomorph.symm p : CantorCircleBouquet) =
      cantorCircleMk (p.1, p.2.1) := by rfl
theorem interior_singleton_cantorSet (c : cantorSet) : interior ({c} : Set cantorSet) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx; let e := cantorSetHomeomorphNatToBool
  obtain rfl : x = c := mem_singleton_iff.mp (interior_subset hx)
  have himg : e '' interior ({x} : Set cantorSet) = {e x} :=
    Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact congrArg e (interior_subset hy))
      (by rintro _ rfl; exact ⟨x, hx, rfl⟩)
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp (himg ▸ e.isOpenMap _ isOpen_interior) (e x) rfl
  let N : ℕ := I.sup id + 1; let g : ℕ → Bool := fun n ↦ if n = N then !(e x N) else e x n
  have hgI : g ∈ (I : Set ℕ).pi u := fun i hi ↦ by
    simpa [g, show i ≠ N from Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))] using
      (hu i hi).2
  have hN := congr_fun (mem_singleton_iff.mp (hpi hgI)) N; simp [g] at hN
theorem not_isAposyndeticWith_cantorCircleBase :
    ¬ IsAposyndeticWith CantorCircleBouquet {cantorCircleBase} := by
  rw [isAposyndeticWith_iff]; intro hapos; let eCC := cantorCircleComplBaseHomeomorph
  have hm1 : (-1 : Circle) ∈ ({(1 : Circle)}ᶜ : Set Circle) := fun h ↦ by
    have := congrArg (Subtype.val : Circle → ℂ) (mem_singleton_iff.mp h); norm_num at this
  let ι : cantorSet → ↥({cantorCircleBase}ᶜ : Set CantorCircleBouquet) :=
    fun c ↦ eCC.symm (c, ⟨-1, hm1⟩)
  have hι : Continuous ι := eCC.symm.continuous.comp (continuous_id.prodMk continuous_const)
  let c₀ : cantorSet := ⟨0, zero_mem_cantorSet⟩
  obtain ⟨B, hB, hB_sub, hp₀_int⟩ := isAposyndeticAtWith_iff.mp (hapos (ι c₀).1 (ι c₀).2)
  let B' : Set ↥({cantorCircleBase}ᶜ : Set CantorCircleBouquet) := Subtype.val ⁻¹' B
  have hB' : IsContinuum B' := (isContinuum_preimage_val_iff hB_sub).mpr hB
  have h0_int : ι c₀ ∈ interior B' :=
    (mem_interior_preimage_val_iff isClosed_singleton.isOpen_compl hB_sub).mpr hp₀_int
  let π := Prod.fst ∘ eCC
  have hsub : (π '' B').Subsingleton :=
    cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace.isTotallyDisconnected_univ _
      (subset_univ _)
      (hB'.isConnected.image π (continuous_fst.comp eCC.continuous).continuousOn).isPreconnected
  have hsing : ι ⁻¹' interior B' ⊆ {c₀} := fun c hc ↦ mem_singleton_iff.mpr <| by
    have hπι : ∀ d, π (ι d) = d := fun d ↦ congrArg Prod.fst (eCC.right_inv (d, ⟨-1, hm1⟩))
    rw [← hπι c, ← hπι c₀]
    exact hsub ⟨_, interior_subset hc, rfl⟩ ⟨_, interior_subset h0_int, rfl⟩
  have hint : c₀ ∈ interior ({c₀} : Set cantorSet) :=
    mem_interior.mpr ⟨ι ⁻¹' interior B', hsing, isOpen_interior.preimage hι, h0_int⟩
  rw [interior_singleton_cantorSet] at hint; exact hint
theorem not_isAposyndetic_cantorCircleBouquet : ¬ IsAposyndetic CantorCircleBouquet :=
  fun hapos ↦ not_isAposyndeticWith_cantorCircleBase <| isAposyndeticWith_iff.mpr fun p hp ↦
    isAposyndeticAt_iff.mp (isAposyndetic_iff.mp hapos p) cantorCircleBase (Ne.symm hp)
end CantorSpaces

/-! ### Section 3: Knaster Buckethandle Continuum (`main.tex` L765–767) -/
section KnasterBuckethandle
/-- The standard tent map `x ↦ 1 - |2x - 1|` on `unitInterval`. -/
def tentMap (x : unitInterval) : unitInterval :=
  ⟨1 - |2 * (x : ℝ) - 1|, sub_nonneg.mpr (abs_le.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩),
    sub_le_self 1 (abs_nonneg _)⟩
@[simp, grind =] lemma tentMap_coe (x : unitInterval) :
    (tentMap x : ℝ) = 1 - |2 * (x : ℝ) - 1| := by rfl
theorem continuous_tentMap : Continuous tentMap := Continuous.subtype_mk (by fun_prop) _
lemma tentMap_coe_of_le_half {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) :
    (tentMap x : ℝ) = 2 * (x : ℝ) := by rw [tentMap_coe, abs_of_nonpos (by linarith)]; ring
@[simp] lemma tentMap_zero : tentMap 0 = 0 := Subtype.ext (by simp)
/-- Inverse-limit subset `{x : ℕ → unitInterval | ∀ n, tentMap (x (n + 1)) = x n}`. -/
def knasterBuckethandleSet : Set (ℕ → unitInterval) := {x | ∀ n, tentMap (x (n + 1)) = x n}
lemma knasterBuckethandleSet_def :
    knasterBuckethandleSet = {x : ℕ → unitInterval | ∀ n, tentMap (x (n + 1)) = x n} := by rfl
@[simp, grind =] lemma mem_knasterBuckethandleSet_iff {x : ℕ → unitInterval} :
    x ∈ knasterBuckethandleSet ↔ ∀ n, tentMap (x (n + 1)) = x n := by
  rw [knasterBuckethandleSet_def]; rfl
/-- The Knaster buckethandle continuum realized as the inverse limit of `tentMap`. -/
abbrev KnasterBuckethandle : Type := ↥knasterBuckethandleSet
/-- Endpoint `(0, 0, 0, …)` of `KnasterBuckethandle`. -/
def knasterEndpoint : KnasterBuckethandle := ⟨fun _ ↦ 0, fun _ ↦ tentMap_zero⟩
@[simp, grind =] lemma knasterEndpoint_coe_apply (n : ℕ) :
    (knasterEndpoint : ℕ → unitInterval) n = 0 := by rfl
theorem isClosed_knasterBuckethandleSet : IsClosed knasterBuckethandleSet := by
  rw [show knasterBuckethandleSet = ⋂ n, {x | tentMap (x (n + 1)) = x n} by
    ext; simp [knasterBuckethandleSet_def]]
  exact isClosed_iInter fun n ↦
    isClosed_eq (continuous_tentMap.comp (continuous_apply (n + 1))) (continuous_apply n)
theorem isCompact_knasterBuckethandleSet : IsCompact knasterBuckethandleSet :=
  isCompact_univ.of_isClosed_subset isClosed_knasterBuckethandleSet (subset_univ _)
instance instCompactSpaceKnasterBuckethandle : CompactSpace KnasterBuckethandle :=
  isCompact_iff_compactSpace.mp isCompact_knasterBuckethandleSet
/-- Continuous period-`2` triangle wave `s ↦ arccos (cos (π s)) / π` into `unitInterval`. -/
noncomputable def triangleWave (s : ℝ) : unitInterval :=
  ⟨Real.arccos (Real.cos (Real.pi * s)) / Real.pi,
    div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    div_le_one_of_le₀ (Real.arccos_le_pi _) Real.pi_pos.le⟩
@[simp, grind =] lemma triangleWave_coe (s : ℝ) :
    (triangleWave s : ℝ) = Real.arccos (Real.cos (Real.pi * s)) / Real.pi := by rfl
theorem continuous_triangleWave : Continuous triangleWave := Continuous.subtype_mk (by fun_prop) _
lemma triangleWave_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (triangleWave s : ℝ) = s := by
  rw [triangleWave_coe, Real.arccos_cos (mul_nonneg Real.pi_pos.le hs.1)
    (mul_le_of_le_one_right Real.pi_pos.le hs.2), mul_div_cancel_left₀ s Real.pi_ne_zero]
private lemma triangleWave_add_two (s : ℝ) : triangleWave (s + 2) = triangleWave s :=
  Subtype.ext <| by rw [triangleWave_coe, triangleWave_coe,
    show Real.pi * (s + 2) = Real.pi * s + 2 * Real.pi by ring, Real.cos_add_two_pi]
theorem tentMap_triangleWave (s : ℝ) : tentMap (triangleWave s) = triangleWave (2 * s) := by
  let u : ℝ := (triangleWave s : ℝ); have hu : u ∈ Icc (0 : ℝ) 1 := (triangleWave s).2
  have h2 : triangleWave (2 * s) = triangleWave (2 * u) := Subtype.ext <| by
    rw [triangleWave_coe, triangleWave_coe, show Real.pi * (2 * s) = 2 * (Real.pi * s) by ring,
      show Real.pi * (2 * u) = 2 * (Real.pi * u) by ring, Real.cos_two_mul, Real.cos_two_mul]
    dsimp [u]; rw [triangleWave_coe, mul_div_cancel₀ _ Real.pi_ne_zero,
      Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]
  rw [h2]; apply Subtype.ext; rcases le_total u (1 / 2) with hle | hge
  · rw [tentMap_coe_of_le_half hle]; dsimp [u]
    exact (triangleWave_of_mem_Icc ⟨by linarith [hu.1], by linarith⟩).symm
  · have hsym : Real.cos (Real.pi * (2 * u)) = Real.cos (Real.pi * (2 - 2 * u)) := by
      rw [show Real.pi * (2 * u) = -(Real.pi * (2 - 2 * u)) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
    rw [triangleWave_coe, hsym, ← triangleWave_coe,
      triangleWave_of_mem_Icc ⟨by linarith [hu.2], by linarith⟩, tentMap_coe]
    change 1 - |2 * u - 1| = 2 - 2 * u; rw [abs_of_nonneg (by linarith)]; ring
theorem tentMap_triangleWave_div_two (s : ℝ) :
    tentMap (triangleWave (s / 2)) = triangleWave s := by
  rw [tentMap_triangleWave, mul_div_cancel₀ s two_ne_zero]
/-- Injective continuous ray `[0, ∞) → KnasterBuckethandle` parameterizing `[0]`'s composant. -/
noncomputable def knasterRay (s : Ici (0 : ℝ)) : KnasterBuckethandle :=
  ⟨fun n ↦ triangleWave (s.1 / (2 : ℝ) ^ n), fun n ↦ by
    dsimp; rw [pow_succ, ← div_div, tentMap_triangleWave_div_two]⟩
@[simp, grind =] lemma knasterRay_coe_apply (s : Ici (0 : ℝ)) (n : ℕ) :
    (knasterRay s : ℕ → unitInterval) n = triangleWave (s.1 / (2 : ℝ) ^ n) := by rfl
theorem continuous_knasterRay : Continuous knasterRay := Continuous.subtype_mk
  (continuous_pi fun _ ↦ continuous_triangleWave.comp (continuous_subtype_val.div_const _)) _
@[simp] theorem knasterRay_zero : knasterRay ⟨0, le_rfl⟩ = knasterEndpoint :=
  Subtype.ext <| funext fun _ ↦ Subtype.ext <| by
    rw [knasterRay_coe_apply, knasterEndpoint_coe_apply, zero_div,
      triangleWave_of_mem_Icc ⟨le_rfl, zero_le_one⟩]; rfl
theorem injective_knasterRay : Function.Injective knasterRay := fun s₁ s₂ hEq ↦ by
  obtain ⟨N, hN⟩ := exists_nat_gt (max s₁.1 s₂.1)
  have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hmem : ∀ {r : ℝ}, 0 ≤ r → r ≤ max s₁.1 s₂.1 → r / (2 : ℝ) ^ N ∈ Icc (0 : ℝ) 1 :=
    fun hr0 hle ↦ ⟨div_nonneg hr0 hpos.le,
      div_le_one_of_le₀ (hle.trans (hN.trans h2N).le) hpos.le⟩
  have hcoord := congrArg (fun x : KnasterBuckethandle ↦ ((x : ℕ → unitInterval) N : ℝ)) hEq
  change ((knasterRay s₁ : ℕ → unitInterval) N : ℝ) =
    ((knasterRay s₂ : ℕ → unitInterval) N : ℝ) at hcoord
  rw [knasterRay_coe_apply, knasterRay_coe_apply,
    triangleWave_of_mem_Icc (hmem s₁.2 (le_max_left _ _)),
    triangleWave_of_mem_Icc (hmem s₂.2 (le_max_right _ _))] at hcoord
  exact Subtype.ext ((div_left_inj₀ hpos.ne').mp hcoord)
private lemma eq_of_le_knaster {x y : KnasterBuckethandle} {i N : ℕ} (hiN : i ≤ N)
    (h : x.1 N = y.1 N) : x.1 i = y.1 i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hiN; induction d with
  | zero => simpa using h
  | succ d ih =>
    exact ih (by omega) <| by
      rw [← x.2 (i + d), ← y.2 (i + d), show i + d + 1 = i + (d + 1) by omega, h]
private lemma exists_coord_sub_knaster {V : Set KnasterBuckethandle} (hVo : IsOpen V)
    {z : KnasterBuckethandle} (hz : z ∈ V) :
    ∃ N : ℕ, ∀ L ≥ N, {x : KnasterBuckethandle | x.1 L = z.1 L} ⊆ V := by
  obtain ⟨O, hO_op, rfl⟩ := isOpen_induced_iff.mp hVo
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hO_op z.1 hz
  exact ⟨I.sup id, fun L hL x hx ↦ hpi fun i hi ↦
    eq_of_le_knaster ((Finset.le_sup (f := id) hi).trans hL) hx ▸ (hu i hi).2⟩
theorem denseRange_knasterRay : DenseRange knasterRay :=
  fun z ↦ mem_closure_iff.mpr fun _ hVo hzV ↦
    let ⟨N, hN⟩ := exists_coord_sub_knaster hVo hzV
    let s : Ici (0 : ℝ) := ⟨(2 : ℝ) ^ N * (z.1 N : ℝ), mul_nonneg (by positivity) (z.1 N).2.1⟩
    ⟨knasterRay s, hN N le_rfl <| Subtype.ext <| by
      rw [knasterRay_coe_apply, mul_div_cancel_left₀ _ (by positivity),
        triangleWave_of_mem_Icc (z.1 N).2], mem_range_self s⟩
instance instConnectedSpaceKnasterBuckethandle : ConnectedSpace KnasterBuckethandle := by
  have : ConnectedSpace (Ici (0 : ℝ)) := isConnected_iff_connectedSpace.mp isConnected_Ici
  exact connectedSpace_iff_univ.mpr <|
    denseRange_knasterRay.closure_eq ▸ (isConnected_range continuous_knasterRay).closure
instance instNontrivialKnasterBuckethandle : Nontrivial KnasterBuckethandle :=
  ⟨⟨knasterEndpoint, knasterRay ⟨1, zero_le_one⟩, fun h ↦ by
    have h0 := congrArg (fun x : KnasterBuckethandle ↦ ((x : ℕ → unitInterval) 0 : ℝ)) h
    change ((knasterEndpoint : ℕ → unitInterval) 0 : ℝ) =
      ((knasterRay ⟨1, zero_le_one⟩ : ℕ → unitInterval) 0 : ℝ) at h0
    rw [knasterEndpoint_coe_apply, knasterRay_coe_apply, pow_zero, div_one,
      triangleWave_of_mem_Icc ⟨zero_le_one, le_rfl⟩] at h0; norm_num at h0⟩⟩
theorem isIndecomposableSpace_knasterBuckethandle :
    IsIndecomposableSpace KnasterBuckethandle := by
  rw [isIndecomposableSpace_iff]; refine ⟨inferInstance, inferInstance, fun K hK hK_ne ↦ ?_⟩
  by_contra hint_ne; obtain ⟨y, hy_int⟩ := nonempty_iff_ne_empty.mpr hint_ne
  obtain ⟨U, hUK, hUo, hyU⟩ := mem_interior.mp hy_int
  obtain ⟨M, hM⟩ := exists_coord_sub_knaster hUo hyU
  have hproj_univ : ∀ L ≥ M, (fun x : KnasterBuckethandle ↦ x.1 L) '' K = univ := fun L hML ↦ by
    let r₀ : ℝ := (y.1 L : ℝ); have hr₀ : r₀ ∈ Icc (0 : ℝ) 1 := (y.1 L).2
    let x₁ := knasterRay ⟨(2 : ℝ) ^ (L + 2) * (r₀ / 4),
      mul_nonneg (by positivity) (by linarith [hr₀.1])⟩
    let x₂ := knasterRay ⟨(2 : ℝ) ^ (L + 2) * ((2 + r₀) / 4),
      mul_nonneg (by positivity) (by linarith [hr₀.1])⟩
    have hx₁_K : x₁ ∈ K := hUK <| hM L hML <| Subtype.ext <| by
      rw [knasterRay_coe_apply, show (2 : ℝ) ^ (L + 2) * (r₀ / 4) / (2 : ℝ) ^ L = r₀ by
        rw [pow_add]; field_simp; ring, triangleWave_of_mem_Icc hr₀]
    have hx₂_K : x₂ ∈ K := hUK <| hM L hML <| Subtype.ext <| by
      rw [knasterRay_coe_apply,
        show (2 : ℝ) ^ (L + 2) * ((2 + r₀) / 4) / (2 : ℝ) ^ L = r₀ + 2 by
          rw [pow_add]; field_simp; ring, triangleWave_add_two, triangleWave_of_mem_Icc hr₀]
    have hx₁_c : (x₁.1 (L + 2) : ℝ) = r₀ / 4 := by
      rw [knasterRay_coe_apply, mul_div_cancel_left₀ _ (by positivity),
        triangleWave_of_mem_Icc ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩]
    have hx₂_c : (x₂.1 (L + 2) : ℝ) = (2 + r₀) / 4 := by
      rw [knasterRay_coe_apply, mul_div_cancel_left₀ _ (by positivity),
        triangleWave_of_mem_Icc ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩]
    have hconn2 := hK.isPreconnected.image (fun x : KnasterBuckethandle ↦ x.1 (L + 2))
      ((continuous_apply (L + 2)).comp continuous_subtype_val).continuousOn
    have hit : ∀ q : unitInterval, (q : ℝ) ∈ Icc (r₀ / 4) ((2 + r₀) / 4) →
        ∃ w ∈ K, w.1 (L + 1 + 1) = q := fun q hq ↦
      hconn2.ordConnected.out ⟨x₁, hx₁_K, rfl⟩ ⟨x₂, hx₂_K, rfl⟩
        ⟨show (x₁.1 (L + 2) : ℝ) ≤ q by linarith [hq.1],
          show (q : ℝ) ≤ x₂.1 (L + 2) by linarith [hq.2]⟩
    obtain ⟨w₁, hw₁K, hw₁⟩ :=
      hit ⟨1 / 4, by norm_num, by norm_num⟩ ⟨by linarith [hr₀.2], by linarith [hr₀.1]⟩
    obtain ⟨w₂, hw₂K, hw₂⟩ :=
      hit ⟨1 / 2, by norm_num, by norm_num⟩ ⟨by linarith [hr₀.2], by linarith [hr₀.1]⟩
    have hw₁L : w₁.1 L = 1 := by
      rw [← w₁.2 L, ← w₁.2 (L + 1), hw₁]; apply Subtype.ext; norm_num [tentMap]
    have hw₂L : w₂.1 L = 0 := by
      rw [← w₂.2 L, ← w₂.2 (L + 1), hw₂]; apply Subtype.ext; norm_num [tentMap]
    have hconnL := hK.isPreconnected.image (fun x : KnasterBuckethandle ↦ x.1 L)
      ((continuous_apply L).comp continuous_subtype_val).continuousOn
    exact eq_univ_of_forall fun u ↦ hconnL.ordConnected.out
      ⟨w₂, hw₂K, hw₂L⟩ ⟨w₁, hw₁K, hw₁L⟩ ⟨u.2.1, u.2.2⟩
  refine hK_ne (eq_univ_of_forall fun z ↦ hK.isClosed.closure_eq ▸ mem_closure_iff.mpr ?_)
  intro V hVo hzV; obtain ⟨N, hN⟩ := exists_coord_sub_knaster hVo hzV; let K₀ : ℕ := max M N
  obtain ⟨x, hxK, hxL⟩ : z.1 K₀ ∈ (fun x : KnasterBuckethandle ↦ x.1 K₀) '' K := by
    rw [hproj_univ K₀ (le_max_left _ _)]; exact mem_univ _
  exact ⟨x, hN K₀ (le_max_right _ _) hxL, hxK⟩
theorem isIrreducibleContinuum_knasterBuckethandle : IsIrreducibleContinuum KnasterBuckethandle :=
  isIndecomposableSpace_knasterBuckethandle.isIrreducibleContinuum
theorem range_knasterRay_eq_composant :
    range knasterRay = composant KnasterBuckethandle knasterEndpoint := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, rfl⟩
    let g : ℝ → KnasterBuckethandle := fun t ↦ knasterRay ⟨max 0 t, le_max_left _ _⟩
    have hg : Continuous g := continuous_knasterRay.comp
      (Continuous.subtype_mk (continuous_const.max continuous_id) _)
    have hK : IsContinuum (g '' Icc 0 s.1) := ⟨⟨g 0, mem_image_of_mem g ⟨le_rfl, s.2⟩⟩,
      isCompact_Icc.image hg, (isConnected_Icc s.2).image g hg.continuousOn⟩
    obtain ⟨N, hN⟩ := exists_nat_gt s.1
    have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hne : g '' Icc 0 s.1 ≠ univ := fun hEq ↦ by
      obtain ⟨t, ht, hqt⟩ : knasterRay ⟨(2 : ℝ) ^ N, hpos.le⟩ ∈ g '' Icc 0 s.1 :=
        hEq.symm ▸ mem_univ _
      have ht_lt : t / (2 : ℝ) ^ N < 1 := (div_lt_one hpos).mpr (ht.2.trans_lt (hN.trans h2N))
      have hc := congrArg (fun w : KnasterBuckethandle ↦ ((w : ℕ → unitInterval) N : ℝ)) hqt
      change ((knasterRay ⟨max 0 t, _⟩ : ℕ → unitInterval) N : ℝ) =
        ((knasterRay ⟨(2 : ℝ) ^ N, hpos.le⟩ : ℕ → unitInterval) N : ℝ) at hc
      rw [knasterRay_coe_apply, knasterRay_coe_apply] at hc; dsimp at hc
      rw [max_eq_right ht.1, triangleWave_of_mem_Icc ⟨div_nonneg ht.1 hpos.le, ht_lt.le⟩,
        div_self hpos.ne', triangleWave_of_mem_Icc ⟨zero_le_one, le_rfl⟩] at hc
      exact ht_lt.ne hc
    exact mem_composant_iff.mpr ⟨g '' Icc 0 s.1, hK, hne, ⟨0, ⟨le_rfl, s.2⟩, by
      dsimp [g]; rw [show (⟨max (0 : ℝ) 0, le_max_left 0 0⟩ : Ici (0 : ℝ)) = ⟨0, le_rfl⟩ from
        Subtype.ext (max_self 0), knasterRay_zero]⟩,
      ⟨s.1, ⟨s.2, le_rfl⟩, congrArg knasterRay (Subtype.ext (max_eq_right s.2))⟩⟩
  · intro x hx; obtain ⟨K, hK, hK_ne, h0K, hxK⟩ := mem_composant_iff.mp hx
    obtain ⟨z, hz⟩ := nonempty_compl.mpr hK_ne
    obtain ⟨N, hN⟩ := exists_coord_sub_knaster hK.isClosed.isOpen_compl hz
    have hstep : ∀ {m : ℕ}, (∀ w ∈ K, (w.1 m : ℝ) ≠ 1) →
        ∀ w ∈ K, (w.1 (m + 1) : ℝ) < 1 / 2 := fun {m} hm w hwK ↦ by
      by_contra hge; push Not at hge
      have hconn := hK.isPreconnected.image (fun u : KnasterBuckethandle ↦ (u.1 (m + 1) : ℝ))
        (continuous_subtype_val.comp
          ((continuous_apply (m + 1)).comp continuous_subtype_val)).continuousOn
      obtain ⟨u, huK, hu_eq⟩ := hconn.ordConnected.out ⟨knasterEndpoint, h0K, rfl⟩
        ⟨w, hwK, rfl⟩ ⟨by norm_num, hge⟩
      dsimp at hu_eq; exact hm u huK <| by
        rw [← u.2 m, tentMap_coe_of_le_half hu_eq.le, hu_eq]; norm_num
    have hno1 : ∀ k : ℕ, ∀ w ∈ K, (w.1 (N + k) : ℝ) ≠ 1 := fun k ↦ by
      induction k with
      | zero =>
        intro w hwK h1; rw [Nat.add_zero] at h1
        have hconn := hK.isPreconnected.image (fun u : KnasterBuckethandle ↦ (u.1 N : ℝ))
          (continuous_subtype_val.comp
            ((continuous_apply N).comp continuous_subtype_val)).continuousOn
        obtain ⟨u, huK, huz⟩ := hconn.ordConnected.out ⟨knasterEndpoint, h0K, rfl⟩
          ⟨w, hwK, h1⟩ ⟨(z.1 N).2.1, (z.1 N).2.2⟩
        exact hN N le_rfl (Subtype.ext huz) huK
      | succ k ih =>
        intro w hwK; rw [← Nat.add_assoc]; linarith [hstep ih w hwK]
    have hx_div : ∀ k : ℕ, (x.1 (N + k) : ℝ) = (x.1 N : ℝ) / (2 : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have h2 : (x.1 (N + k) : ℝ) = 2 * (x.1 (N + k + 1) : ℝ) := by
          rw [← x.2 (N + k), tentMap_coe_of_le_half (hstep (hno1 k) x hxK).le]
        rw [ih] at h2; change (x.1 (N + k + 1) : ℝ) = (x.1 N : ℝ) / (2 : ℝ) ^ (k + 1)
        rw [pow_succ, ← div_div]; linarith
    let s : Ici (0 : ℝ) := ⟨(2 : ℝ) ^ N * (x.1 N : ℝ), mul_nonneg (by positivity) (x.1 N).2.1⟩
    have hge : ∀ k : ℕ, (knasterRay s).1 (N + k) = x.1 (N + k) := fun k ↦ Subtype.ext <| by
      have harg : s.1 / (2 : ℝ) ^ (N + k) = (x.1 N : ℝ) / (2 : ℝ) ^ k := by
        dsimp [s]; rw [pow_add]; field_simp
      rw [knasterRay_coe_apply, hx_div k, harg,
        triangleWave_of_mem_Icc ⟨div_nonneg (x.1 N).2.1 (by positivity),
          div_le_one_of_le₀ ((x.1 N).2.2.trans (one_le_pow₀ (by norm_num))) (by positivity)⟩]
    refine ⟨s, Subtype.ext (funext fun n ↦ ?_)⟩; rcases le_or_gt N n with hn | hn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact hge k
    · exact eq_of_le_knaster hn.le (by simpa using hge 0)
/-- Continuous bijection `[0, 1) → composant KnasterBuckethandle knasterEndpoint` (`0 ↦ 0`). -/
noncomputable def knasterEndpointComposantMap (t : Ico (0 : ℝ) 1) : KnasterBuckethandle :=
  knasterRay ⟨t.1 / (1 - t.1), div_nonneg t.2.1 (sub_nonneg.mpr t.2.2.le)⟩
lemma knasterEndpointComposantMap_def : knasterEndpointComposantMap = fun t : Ico (0 : ℝ) 1 ↦
    knasterRay ⟨t.1 / (1 - t.1), div_nonneg t.2.1 (sub_nonneg.mpr t.2.2.le)⟩ := by rfl
@[simp, grind =] lemma knasterEndpointComposantMap_apply (t : Ico (0 : ℝ) 1) :
    knasterEndpointComposantMap t =
      knasterRay ⟨t.1 / (1 - t.1), div_nonneg t.2.1 (sub_nonneg.mpr t.2.2.le)⟩ := by rfl
theorem continuous_knasterEndpointComposantMap : Continuous knasterEndpointComposantMap :=
  continuous_knasterRay.comp <| Continuous.subtype_mk
    (Continuous.div continuous_subtype_val (continuous_const.sub continuous_subtype_val)
      fun t ↦ sub_ne_zero.mpr t.2.2.ne') _
theorem injective_knasterEndpointComposantMap :
    Function.Injective knasterEndpointComposantMap := fun t₁ t₂ hEq ↦ by
  have hfrac := congrArg Subtype.val (injective_knasterRay hEq)
  rw [div_eq_div_iff (sub_ne_zero.mpr t₁.2.2.ne') (sub_ne_zero.mpr t₂.2.2.ne')] at hfrac
  exact Subtype.ext (by linarith)
theorem knasterEndpointComposantMap_zero :
    knasterEndpointComposantMap ⟨0, le_rfl, zero_lt_one⟩ = knasterEndpoint := by simp
theorem range_knasterEndpointComposantMap :
    range knasterEndpointComposantMap = composant KnasterBuckethandle knasterEndpoint := by
  rw [← range_knasterRay_eq_composant]; ext x
  simp only [mem_range, knasterEndpointComposantMap_apply]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨_, ht⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  have hpos : 0 < 1 + s.1 := by linarith [show (0 : ℝ) ≤ s.1 from s.2]
  let t : Ico (0 : ℝ) 1 := ⟨s.1 / (1 + s.1), div_nonneg s.2 hpos.le,
    (div_lt_one hpos).mpr (by linarith)⟩
  exact ⟨t, hs ▸ congrArg knasterRay
    (Subtype.ext <| by dsimp [t]; have := hpos.ne'; field_simp; ring)⟩
end KnasterBuckethandle
end Papers.arxiv_2403_15595
