module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumajit Dey, Sudip Kumar Acharyya,
   Dhananjoy Mandal, "Structure spaces and allied problems on a class of rings of measurable
   functions", arXiv:2408.00505 (v1), https://arxiv.org/abs/2408.00505v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_00505/README.md.
-/

public import Papers.arxiv_2408_00505.ChiRings

import Mathlib.RingTheory.Ideal.Int
import Mathlib.Tactic.IntervalCases

/-!
# Gelfand Characterizations and Structure Spaces of $\chi$-Rings

This module formalizes the Gelfand-ring characterizations, intermediate-ring corollaries,
non-Gelfand $\chi$-ring examples, hull-kernel and characteristic topologies, quotient structure
space homeomorphisms, and the counterexample and repaired equivalences for abstract structure-space
homeomorphisms from Sections 2 and 3 of Soumajit Dey, Sudip Kumar Acharyya, and Dhananjoy Mandal,
*Structure spaces and allied problems on a class of rings of measurable functions*
(`arXiv:2408.00505v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_00505.zMap_injective_iff_isGelfandRing`,
  `Papers.arxiv_2408_00505.zMap_bijective_iff_isGelfandRing`: $\mathcal{Z}_S : \mathcal{M}_S \to
  \mathcal{U}_X$ is injective (equivalently bijective) if and only if $S$ is a Gelfand ring.
- `Papers.arxiv_2408_00505.instIsGelfandRingOfIsIntermediateMeasurableRing`,
  `Papers.arxiv_2408_00505.zMap_injective_of_isIntermediateMeasurableRing`,
  `Papers.arxiv_2408_00505.zMap_bijective_of_isIntermediateMeasurableRing`: every intermediate
  ring of measurable functions is a Gelfand ring, so $\mathcal{Z}_S$ is bijective on it.
- `Papers.arxiv_2408_00505.evalIntHom`,
  `Papers.arxiv_2408_00505.not_isGelfandRing_finiteIntRangeSubring`,
  `Papers.arxiv_2408_00505.not_injective_zMap_finiteIntRangeSubring`,
  `Papers.arxiv_2408_00505.discreteRealZeroAtTwoIdeal`,
  `Papers.arxiv_2408_00505.isPrime_discreteRealZeroAtTwoIdeal`,
  `Papers.arxiv_2408_00505.isMaximal_discreteRealZeroAtTwoIdeal_sup_span_two`,
  `Papers.arxiv_2408_00505.isMaximal_discreteRealZeroAtTwoIdeal_sup_span_three`,
  `Papers.arxiv_2408_00505.discreteRealZeroAtTwoIdeal_sup_span_two_ne_three`: integer-evaluation
  pullbacks showing $\mathcal{M}_F(X, \mathcal{A})$ is non-Gelfand over any nonempty $X$, together
  with the explicit prime ideal $P = \{f \in \mathcal{M}_F(\mathbb{R}, \mathcal{P}(\mathbb{R}))
  \mid f(2) = 0\}$ and distinct maximal ideals $\langle P, 2 \rangle \neq \langle P, 3 \rangle$.
- `Papers.arxiv_2408_00505.t1Space_maximalSpectrum`,
  `Papers.arxiv_2408_00505.chiClosed`, `Papers.arxiv_2408_00505.chiOpen`,
  `Papers.arxiv_2408_00505.chiTopology`, `Papers.arxiv_2408_00505.ChiMaximalSpectrum`,
  `Papers.arxiv_2408_00505.zMapChi`, `Papers.arxiv_2408_00505.preimage_zMap_stoneSet`,
  `Papers.arxiv_2408_00505.continuous_zMapChi`, `Papers.arxiv_2408_00505.continuous_zMap`:
  $T_1$ separation of $\mathcal{M}_S$, characteristic topology $\tau_\chi \subseteq \tau_S$, and
  continuity of $\mathcal{Z}_S^\chi$ and $\mathcal{Z}_S$.
- `Papers.arxiv_2408_00505.zRelSetoid`, `Papers.arxiv_2408_00505.MaximalSpectrumQuot`,
  `Papers.arxiv_2408_00505.zQuotMk`, `Papers.arxiv_2408_00505.zMapQuot`,
  `Papers.arxiv_2408_00505.zMapQuotHomeomorph`, `Papers.arxiv_2408_00505.isHomeomorph_zMapQuot`:
  quotient structure space $(\mathcal{M}_S / {\sim}, \tau_q)$, commutative factorization
  $\mathcal{Z}_S^0 \circ \Pi = \mathcal{Z}_S$, and the Stone homeomorphism
  $(\mathcal{M}_S / {\sim}, \tau_q) \cong (\mathcal{U}_X, \tau)$.
- `Papers.arxiv_2408_00505.isGelfandRing_iff_isHomeomorph_zMap`,
  `Papers.arxiv_2408_00505.zMapHomeomorph`,
  `Papers.arxiv_2408_00505.isGelfandRing_of_maximalSpectrum_homeomorph_of_finite`,
  `Papers.arxiv_2408_00505.subringZ23`,
  `Papers.arxiv_2408_00505.nonGelfandHomeomorphSubring`,
  `Papers.arxiv_2408_00505.not_isGelfandRing_nonGelfandHomeomorphSubring`,
  `Papers.arxiv_2408_00505.nonempty_maximalSpectrum_homeomorph_nonGelfandHomeomorphSubring`,
  `Papers.arxiv_2408_00505.exists_chiRing_maximalSpectrum_homeomorph_not_isGelfandRing`:
  equivalence of Gelfandness with $\mathcal{Z}_S$ being a homeomorphism, finite-ultrafilter
  recovery of $(3) \Rightarrow (1)$, and the explicit $\chi$-ring counterexample on
  $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ whose maximal spectrum is homeomorphic to
  $(\mathcal{U}_{\mathbb{N}}, \tau)$ despite not being Gelfand.
- `Papers.arxiv_2408_00505.maximalSpectrumHomeomorphOfIntermediate`,
  `Papers.arxiv_2408_00505.isGelfandRing_iff_isHomeomorph_zMapChi`,
  `Papers.arxiv_2408_00505.chiTopology_eq_zariski_of_isGelfandRing`,
  `Papers.arxiv_2408_00505.chiMaximalSpectrumHomeomorph`: intermediate-ring structure space
  homeomorphism, Gelfand characterization of $\mathcal{Z}_S^\chi$, and pairwise homeomorphism of
  $(\mathcal{M}_S, \tau_S)$, $(\mathcal{M}_S, \tau_\chi)$, $(\mathcal{M}_S / {\sim}, \tau_q)$, and
  $(\mathcal{U}_X, \tau)$ when $S$ is Gelfand.

## Source correspondence

- Theorem 2.9 (`\label{bijection}`, lines 152–161): `zMap_injective_iff_isGelfandRing`,
  `zMap_bijective_iff_isGelfandRing`.
- Corollary 2.10 (`\label{intermediate corollary}`, lines 162–167):
  `instIsGelfandRingOfIsIntermediateMeasurableRing`,
  `zMap_injective_of_isIntermediateMeasurableRing`,
  `zMap_bijective_of_isIntermediateMeasurableRing`.
- Example 2.11 (`\label{counter example}`, lines 168–176): `evalIntHom`,
  `not_isGelfandRing_finiteIntRangeSubring`, `not_injective_zMap_finiteIntRangeSubring`,
  `discreteRealZeroAtTwoIdeal`, `isPrime_discreteRealZeroAtTwoIdeal`,
  `isMaximal_discreteRealZeroAtTwoIdeal_sup_span_two`,
  `isMaximal_discreteRealZeroAtTwoIdeal_sup_span_three`,
  `discreteRealZeroAtTwoIdeal_sup_span_two_ne_three`.
- Section 3 preliminaries (lines 180–182): `t1Space_maximalSpectrum`, `chiClosed`,
  `chiClosed_univ`, `chiClosed_union`, `chiOpen`, `chiTopology`, `isTopologicalBasis_chiOpen`,
  `isOpen_of_isOpen_chiTopology`, `ChiMaximalSpectrum`, `zMapChi`.
- Theorem 3.1 (`\label{Z chi continous}`, lines 183–190): `preimage_zMap_stoneSet`,
  `preimage_zMapChi_stoneSet`, `chiTopology_eq_induced_zMap`, `continuous_zMapChi`.
- Corollary 3.2 (`\label{Z continuous}`, lines 191–194): `continuous_zMap`.
- Quotient space & commutative diagram (lines 195–213) and Theorem 3.3 (`\label{Z homeomorphism}`,
  lines 214–221): `zRelSetoid`, `MaximalSpectrumQuot`, `zQuotMk`, `zMapQuot`, `zMapQuot_mk`,
  `zMapQuot_comp_zQuotMk`, `zMapQuotHomeomorph`, `isHomeomorph_zMapQuot`.
- Theorem 3.4 (`\label{Gelfand to homeomorphism}`, lines 223–234):
  `isGelfandRing_iff_isHomeomorph_zMap`, `zMapHomeomorph`,
  `nonempty_maximalSpectrum_homeomorph_of_isGelfandRing`,
  `isGelfandRing_of_maximalSpectrum_homeomorph_of_finite`,
  `exists_chiRing_maximalSpectrum_homeomorph_not_isGelfandRing`.
- Corollary 3.5 (lines 236–238): `maximalSpectrumHomeomorphOfIntermediate`.
- Corollary 3.6 (lines 238–240): `isGelfandRing_iff_isHomeomorph_zMapChi`, `zMapChiHomeomorph`.
- Remark 3.7 (lines 241–243): `chiTopology_eq_zariski_of_isGelfandRing`,
  `chiMaximalSpectrumHomeomorph`, `maximalSpectrumHomeomorphQuot`.

## Formalization Notes

- Section 3, Theorem 3.4 (`\label{Gelfand to homeomorphism}`, lines 223–234 of
  `arXiv:2408.00505v1`): Conditions (1) ($S(X, \mathcal{A})$ is Gelfand) and (2) (the canonical map
  $\mathcal{Z}_S : (\mathcal{M}_S, \tau_S) \to (\mathcal{U}_X, \tau)$ is a homeomorphism) are
  equivalent (`isGelfandRing_iff_isHomeomorph_zMap`), and both imply (3) ($(\mathcal{M}_S, \tau_S)$
  is abstractly homeomorphic to $(\mathcal{U}_X, \tau)$). In the proof of $(3) \Rightarrow (1)$
  (line 233), the preprint appeals to `1.3` of De Marco and Orsatti (1971) as stating that the
  maximal spectrum of a commutative ring with identity is Hausdorff if and only if the ring is a
  Gelfand ring. While Gelfandness implies Hausdorffness of $\mathrm{Max}(A)$, the converse does not
  hold in general (for instance, the semilocal subring $\mathbb{Z}_{(2)} \cap \mathbb{Z}_{(3)}
  \subseteq \mathbb{R}$ has a discrete two-point maximal spectrum, yet $(0)$ is contained in two
  maximal ideals). On the discrete measurable space $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$, the
  $\chi$-ring `nonGelfandHomeomorphSubring` $= \{f \in \mathcal{M}(\mathbb{N},
  \mathcal{P}(\mathbb{N})) \mid f(0) \in \mathbb{Z}_{(2)} \cap \mathbb{Z}_{(3)}\}$ has maximal
  spectrum homeomorphic to $\mathcal{U}_{\mathbb{N}}$
  (`nonempty_maximalSpectrum_homeomorph_nonGelfandHomeomorphSubring`) because adding two isolated
  points to $\mathcal{U}_{\mathbb{N}}$ leaves it homeomorphic to $\mathcal{U}_{\mathbb{N}}$, while
  `nonGelfandHomeomorphSubring` is not a Gelfand ring
  (`not_isGelfandRing_nonGelfandHomeomorphSubring`). The implication $(3) \Rightarrow (1)$ does
  hold whenever $\mathcal{U}_X$ is finite (`isGelfandRing_of_maximalSpectrum_homeomorph_of_finite`).
-/

@[expose] public section

namespace Papers.arxiv_2408_00505

/-! ### 1. Gelfand Bijection, Intermediate Rings, and Non-Gelfand $\chi$-Rings -/

section GelfandBijection

variable {X : Type*} [MeasurableSpace X]

private lemma zPreimageIdeal_comap_le_of_subset_zIdealSet {S : Subring (MeasurableFun X)}
    {I : Ideal S} {U : MeasurableUltrafilter X} (hsub : U.sets ⊆ zIdealSet S I) :
    (zPreimageIdeal U.toFilter).comap S.subtype ≤ I := by
  intro f hf
  rw [Ideal.mem_comap, Subring.coe_subtype, mem_zPreimageIdeal_iff,
    MeasurableUltrafilter.mem_toFilter_iff] at hf
  obtain ⟨g, hgI, hzf_mem⟩ := mem_zIdealSet_iff.mp (hsub hf)
  obtain ⟨_, h, hh⟩ := mem_zSet_iff.mp hzf_mem
  have hfeq : f = g * (h * f) := by
    refine Subtype.ext <| DFunLike.ext _ _ fun x ↦ ?_
    simp only [subring_mul_apply]
    by_cases hx : f.1 x = 0
    · simp [hx]
    · have hx_compl : x ∈ (zeroSet f.1)ᶜ := fun h0 ↦ hx (mem_zeroSet_iff.mp h0)
      calc f.1 x = 1 * f.1 x := (one_mul _).symm
        _ = (g.1 x * h.1 x) * f.1 x := by rw [hh x hx_compl]
        _ = g.1 x * (h.1 x * f.1 x) := mul_assoc _ _ _
  rw [hfeq]; exact I.mul_mem_right (h * f) hgI

/-- For any $\chi$-ring `S`, the map `zMap S : MaximalSpectrum S → MeasurableUltrafilter X` is
injective if and only if `S` is a Gelfand ring. -/
theorem zMap_injective_iff_isGelfandRing (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Function.Injective (zMap S) ↔ Ring.IsGelfandRing S := by
  rw [Ring.isGelfandRing_iff]
  refine ⟨fun hinj P M₁ M₂ hP hM₁ hM₂ h₁ h₂ ↦ ?_, fun hG M N hMN ↦ ?_⟩
  · have hset₁ : zIdealSet S P = zIdealSet S M₁ :=
      zIdealSet_eq_of_isPseudoPrimeIdeal_le_isMaximal
        (Ideal.IsPrime.isPseudoPrimeIdeal hP) hM₁ h₁
    have hset₂ : zIdealSet S P = zIdealSet S M₂ :=
      zIdealSet_eq_of_isPseudoPrimeIdeal_le_isMaximal
        (Ideal.IsPrime.isPseudoPrimeIdeal hP) hM₂ h₂
    have hz : zMap S ⟨M₁, hM₁⟩ = zMap S ⟨M₂, hM₂⟩ :=
      MeasurableUltrafilter.sets_injective <| by rw [zMap_sets, zMap_sets, ← hset₁, ← hset₂]
    exact congrArg MaximalSpectrum.asIdeal (hinj hz)
  · let U : MeasurableUltrafilter X := zMap S M
    let P : Ideal S := (zPreimageIdeal U.toFilter).comap S.subtype
    have hP : P.IsPrime := isPrime_zPreimageIdeal_comap S U
    have hPM : P ≤ M.asIdeal := zPreimageIdeal_comap_le_of_subset_zIdealSet (by rw [zMap_sets])
    have hPN : P ≤ N.asIdeal := zPreimageIdeal_comap_le_of_subset_zIdealSet
      (by change (zMap S M).sets ⊆ _; rw [hMN, zMap_sets])
    exact MaximalSpectrum.ext (hG hP M.isMaximal N.isMaximal hPM hPN)

/-- For any $\chi$-ring `S`, the map `zMap S : MaximalSpectrum S → MeasurableUltrafilter X` is
bijective if and only if `S` is a Gelfand ring. -/
theorem zMap_bijective_iff_isGelfandRing (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Function.Bijective (zMap S) ↔ Ring.IsGelfandRing S :=
  ⟨fun h ↦ (zMap_injective_iff_isGelfandRing S).mp h.1,
    fun h ↦ ⟨(zMap_injective_iff_isGelfandRing S).mpr h, zMap_surjective S⟩⟩

/-- Every intermediate ring of measurable functions between $\mathcal{M}^*(X, \mathcal{A})$ and
$\mathcal{M}(X, \mathcal{A})$ is a Gelfand ring. -/
instance instIsGelfandRingOfIsIntermediateMeasurableRing (S : Subring (MeasurableFun X))
    [IsIntermediateMeasurableRing S] : Ring.IsGelfandRing S where
  unique_maximal_of_isPrime {P M₁ M₂} hP hM₁ hM₂ h₁ h₂ := by
    by_contra hne
    have htop : M₁ ⊔ M₂ = ⊤ := by
      by_contra hntop
      exact hne ((hM₁.eq_of_le hntop le_sup_left).trans (hM₂.eq_of_le hntop le_sup_right).symm)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : S) ∈ _)
    let E : Set X := {x : X | (1 / 2 : ℝ) ≤ |a.1 x|}
    have hE : MeasurableSet E :=
      measurableSet_Ici.preimage (continuous_abs.measurable.comp a.1.measurable)
    let ga : MeasurableFun X := ⟨E.indicator fun x ↦ (a.1 x)⁻¹, a.1.measurable.inv.indicator hE⟩
    let gb : MeasurableFun X :=
      ⟨Eᶜ.indicator fun x ↦ (b.1 x)⁻¹, b.1.measurable.inv.indicator hE.compl⟩
    have hbx_ge : ∀ x ∈ Eᶜ, (1 / 2 : ℝ) ≤ |b.1 x| := fun x hx ↦ by
      have hlt : |a.1 x| < 1 / 2 := not_le.mp hx
      have habx : a.1 x + b.1 x = 1 := by
        simpa using DFunLike.congr_fun (congrArg Subtype.val hab) x
      have hsum : (1 : ℝ) ≤ |a.1 x| + |b.1 x| := by
        calc (1 : ℝ) = |a.1 x + b.1 x| := by rw [habx, abs_one]
          _ ≤ |a.1 x| + |b.1 x| := abs_add_le _ _
      linarith
    have hgaB : ga ∈ boundedSubring X := by
      refine mem_boundedSubring_iff.mpr ⟨2, fun x ↦ ?_⟩
      change |E.indicator (fun y ↦ (a.1 y)⁻¹) x| ≤ 2
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
        have hax : (1 / 2 : ℝ) ≤ |a.1 x| := hx
        have hne0 : a.1 x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hax; norm_num at hax
        have hprod : |a.1 x| * |(a.1 x)⁻¹| = 1 := by rw [← abs_mul, mul_inv_cancel₀ hne0, abs_one]
        nlinarith [abs_nonneg (a.1 x)⁻¹]
      · rw [Set.indicator_of_notMem hx, abs_zero]; norm_num
    have hgbB : gb ∈ boundedSubring X := by
      refine mem_boundedSubring_iff.mpr ⟨2, fun x ↦ ?_⟩
      change |Eᶜ.indicator (fun y ↦ (b.1 y)⁻¹) x| ≤ 2
      by_cases hx : x ∈ Eᶜ
      · rw [Set.indicator_of_mem hx]
        have hbx : (1 / 2 : ℝ) ≤ |b.1 x| := hbx_ge x hx
        have hne0 : b.1 x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hbx; norm_num at hbx
        have hprod : |b.1 x| * |(b.1 x)⁻¹| = 1 := by rw [← abs_mul, mul_inv_cancel₀ hne0, abs_one]
        nlinarith [abs_nonneg (b.1 x)⁻¹]
      · rw [Set.indicator_of_notMem hx, abs_zero]; norm_num
    let gaS : S := ⟨ga, IsIntermediateMeasurableRing.bounded_le hgaB⟩
    let gbS : S := ⟨gb, IsIntermediateMeasurableRing.bounded_le hgbB⟩
    have hchiE : a * gaS = chiSubring S E hE := by
      refine Subtype.ext <| DFunLike.ext _ _ fun x ↦ ?_
      change a.1 x * E.indicator (fun y ↦ (a.1 y)⁻¹) x = chi E hE x
      by_cases hx : x ∈ E
      · have hax : (1 / 2 : ℝ) ≤ |a.1 x| := hx
        have hne0 : a.1 x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hax; norm_num at hax
        rw [Set.indicator_of_mem hx, chi_apply_of_mem hE hx, mul_inv_cancel₀ hne0]
      · rw [Set.indicator_of_notMem hx, chi_apply_of_notMem hE hx, mul_zero]
    have hchiEc : b * gbS = chiSubring S Eᶜ hE.compl := by
      refine Subtype.ext <| DFunLike.ext _ _ fun x ↦ ?_
      change b.1 x * Eᶜ.indicator (fun y ↦ (b.1 y)⁻¹) x = chi Eᶜ hE.compl x
      by_cases hx : x ∈ Eᶜ
      · have hbx : (1 / 2 : ℝ) ≤ |b.1 x| := hbx_ge x hx
        have hne0 : b.1 x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hbx; norm_num at hbx
        rw [Set.indicator_of_mem hx, chi_apply_of_mem hE.compl hx, mul_inv_cancel₀ hne0]
      · rw [Set.indicator_of_notMem hx, chi_apply_of_notMem hE.compl hx, mul_zero]
    have hmem₁ : chiSubring S E hE ∈ M₁ := hchiE ▸ M₁.mul_mem_right gaS ha
    have hmem₂ : chiSubring S Eᶜ hE.compl ∈ M₂ := hchiEc ▸ M₂.mul_mem_right gbS hb
    have hsum1 : chiSubring S E hE + chiSubring S Eᶜ hE.compl = 1 := by
      rw [chiSubring_compl S hE]; ring
    have hprod0 : chiSubring S E hE * chiSubring S Eᶜ hE.compl ∈ P := by
      rw [chiSubring_mul_compl S hE]; exact P.zero_mem
    rcases hP.mem_or_mem hprod0 with hEP | hEcP
    · exact hM₂.ne_top (M₂.eq_top_of_isUnit_mem (hsum1 ▸ M₂.add_mem (h₂ hEP) hmem₂) isUnit_one)
    · exact hM₁.ne_top (M₁.eq_top_of_isUnit_mem (hsum1 ▸ M₁.add_mem hmem₁ (h₁ hEcP)) isUnit_one)

/-- For every intermediate ring `S` of measurable functions, `zMap S` is injective. -/
theorem zMap_injective_of_isIntermediateMeasurableRing (S : Subring (MeasurableFun X))
    [IsIntermediateMeasurableRing S] : Function.Injective (zMap S) :=
  (zMap_injective_iff_isGelfandRing S).mpr inferInstance

/-- For every intermediate ring `S` of measurable functions, `zMap S` is bijective. -/
theorem zMap_bijective_of_isIntermediateMeasurableRing (S : Subring (MeasurableFun X))
    [IsIntermediateMeasurableRing S] : Function.Bijective (zMap S) :=
  (zMap_bijective_iff_isGelfandRing S).mpr inferInstance

private lemma exists_intCast_eq_apply (x₀ : X) (f : finiteIntRangeSubring X) :
    ∃ z : ℤ, (z : ℝ) = f.1 x₀ := by
  obtain ⟨F, hF⟩ := mem_finiteIntRangeSubring_iff.mp f.2
  obtain ⟨z, _, hfx⟩ := hF x₀
  exact ⟨z, hfx.symm⟩

/-- Integer evaluation ring homomorphism `finiteIntRangeSubring X →+* ℤ` at a point `x₀ : X`. -/
noncomputable def evalIntHom (x₀ : X) : finiteIntRangeSubring X →+* ℤ :=
  have hex : ∀ f : finiteIntRangeSubring X, ∃ z : ℤ, (z : ℝ) = f.1 x₀ := fun f ↦ by
    obtain ⟨F, hF⟩ := mem_finiteIntRangeSubring_iff.mp f.2
    obtain ⟨z, _, hfx⟩ := hF x₀
    exact ⟨z, hfx.symm⟩
  { toFun := fun f ↦ (hex f).choose
    map_one' := Int.cast_injective (α := ℝ) <| by
      rw [(hex 1).choose_spec, subring_one_apply, Int.cast_one]
    map_mul' := fun f g ↦ Int.cast_injective (α := ℝ) <| by
      rw [(hex (f * g)).choose_spec, Int.cast_mul, (hex f).choose_spec, (hex g).choose_spec,
        subring_mul_apply]
    map_zero' := Int.cast_injective (α := ℝ) <| by
      rw [(hex 0).choose_spec, subring_zero_apply, Int.cast_zero]
    map_add' := fun f g ↦ Int.cast_injective (α := ℝ) <| by
      rw [(hex (f + g)).choose_spec, Int.cast_add, (hex f).choose_spec, (hex g).choose_spec,
        subring_add_apply] }

/-- Definitional characterization of `evalIntHom` via real coercion at `x₀`. -/
theorem evalIntHom_def (x₀ : X) (f : finiteIntRangeSubring X) :
    ((evalIntHom x₀ f : ℤ) : ℝ) = f.1 x₀ :=
  (exists_intCast_eq_apply x₀ f).choose_spec

@[simp, grind =] theorem cast_evalIntHom (x₀ : X) (f : finiteIntRangeSubring X) :
    ((evalIntHom x₀ f : ℤ) : ℝ) = f.1 x₀ :=
  (exists_intCast_eq_apply x₀ f).choose_spec

theorem evalIntHom_intCast (x₀ : X) (z : ℤ) :
    evalIntHom x₀ (z : finiteIntRangeSubring X) = z :=
  Int.cast_injective (α := ℝ) <| by rw [cast_evalIntHom]; rfl

/-- Point evaluation `evalIntHom x₀ : finiteIntRangeSubring X →+* ℤ` is surjective. -/
theorem evalIntHom_surjective (x₀ : X) : Function.Surjective (evalIntHom x₀) :=
  fun z ↦ ⟨z, evalIntHom_intCast x₀ z⟩

/-- For any `x₀ : X` and `n : ℤ`, pulling back `Ideal.span {n}` along `evalIntHom x₀` equals
`RingHom.ker (evalIntHom x₀) ⊔ Ideal.span {(n : finiteIntRangeSubring X)}`. -/
theorem ker_evalIntHom_sup_span_intCast (x₀ : X) (n : ℤ) :
    RingHom.ker (evalIntHom x₀) ⊔ Ideal.span {(n : finiteIntRangeSubring X)} =
      (Ideal.span {n}).comap (evalIntHom x₀) := by
  refine le_antisymm (sup_le ?_ ?_) fun f hf ↦ ?_
  · intro f hf; rw [Ideal.mem_comap, RingHom.mem_ker.mp hf]; exact Ideal.zero_mem _
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      evalIntHom_intCast]
    exact Ideal.subset_span rfl
  · rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hf
    obtain ⟨k, hk⟩ := hf
    have hker : f - (n : finiteIntRangeSubring X) * (k : finiteIntRangeSubring X) ∈
        RingHom.ker (evalIntHom x₀) := by
      rw [RingHom.mem_ker, map_sub, map_mul, evalIntHom_intCast, evalIntHom_intCast, hk, sub_self]
    have hspan : (n : finiteIntRangeSubring X) * (k : finiteIntRangeSubring X) ∈
        Ideal.span {(n : finiteIntRangeSubring X)} :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    simpa using Submodule.add_mem_sup hker hspan

private lemma isPrime_bot_of_isDomain {R : Type*} [CommRing R] [IsDomain R] :
    (⊥ : Ideal R).IsPrime :=
  ⟨bot_ne_top, fun h ↦
    (mul_eq_zero.mp (Ideal.mem_bot.mp h)).imp Ideal.mem_bot.mpr Ideal.mem_bot.mpr⟩

private lemma isMaximal_int_span_two : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (by decide : Irreducible (2 : ℤ))

private lemma isMaximal_int_span_three : (Ideal.span {(3 : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (by decide : Irreducible (3 : ℤ))

private lemma int_span_two_ne_span_three : Ideal.span {(2 : ℤ)} ≠ Ideal.span {(3 : ℤ)} := by
  intro h
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span rfl : (2 : ℤ) ∈ _)
  omega

/-- Over any nonempty measurable space `X`, the smallest $\chi$-ring `finiteIntRangeSubring X` is
not a Gelfand ring. -/
theorem not_isGelfandRing_finiteIntRangeSubring [Nonempty X] :
    ¬ Ring.IsGelfandRing (finiteIntRangeSubring X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro hG
  let φ := evalIntHom x₀
  have hsurj := evalIntHom_surjective x₀
  let P : Ideal (finiteIntRangeSubring X) := (⊥ : Ideal ℤ).comap φ
  let M₂ : Ideal (finiteIntRangeSubring X) := (Ideal.span {(2 : ℤ)}).comap φ
  let M₃ : Ideal (finiteIntRangeSubring X) := (Ideal.span {(3 : ℤ)}).comap φ
  have hP : P.IsPrime := Ideal.IsPrime.comap φ (hK := isPrime_bot_of_isDomain)
  have _ : (Ideal.span {(2 : ℤ)}).IsMaximal := isMaximal_int_span_two
  have _ : (Ideal.span {(3 : ℤ)}).IsMaximal := isMaximal_int_span_three
  have hM₂ : M₂.IsMaximal := Ideal.comap_isMaximal_of_surjective φ hsurj
  have hM₃ : M₃.IsMaximal := Ideal.comap_isMaximal_of_surjective φ hsurj
  have heq : M₂ = M₃ :=
    hG.unique_maximal_of_isPrime hP hM₂ hM₃ (Ideal.comap_mono bot_le) (Ideal.comap_mono bot_le)
  exact int_span_two_ne_span_three (Ideal.comap_injective_of_surjective φ hsurj heq)

/-- Over any nonempty measurable space `X`, `zMap (finiteIntRangeSubring X)` is not injective. -/
theorem not_injective_zMap_finiteIntRangeSubring [Nonempty X] :
    ¬ Function.Injective (zMap (finiteIntRangeSubring X)) :=
  fun hinj ↦ not_isGelfandRing_finiteIntRangeSubring
    ((zMap_injective_iff_isGelfandRing (finiteIntRangeSubring X)).mp hinj)

/-- The prime ideal $P = \{f \in \mathcal{M}_F(\mathbb{R}, \mathcal{P}(\mathbb{R})) \mid f(2) = 0\}$
on $(\mathbb{R}, \mathcal{P}(\mathbb{R}))$. -/
noncomputable def discreteRealZeroAtTwoIdeal : Ideal (@finiteIntRangeSubring ℝ ⊤) :=
  RingHom.ker (@evalIntHom ℝ ⊤ (2 : ℝ))

/-- Definitional characterization of `discreteRealZeroAtTwoIdeal`. -/
theorem discreteRealZeroAtTwoIdeal_def :
    discreteRealZeroAtTwoIdeal = RingHom.ker (@evalIntHom ℝ ⊤ (2 : ℝ)) := by rfl

@[simp, grind =] theorem mem_discreteRealZeroAtTwoIdeal_iff
    {f : @finiteIntRangeSubring ℝ ⊤} :
    f ∈ discreteRealZeroAtTwoIdeal ↔ f.1 2 = 0 := by
  rw [discreteRealZeroAtTwoIdeal_def, RingHom.mem_ker, ← Int.cast_eq_zero (α := ℝ),
    @cast_evalIntHom ℝ ⊤ (2 : ℝ) f]

/-- The ideal $P = \{f \in \mathcal{M}_F(\mathbb{R}, \mathcal{P}(\mathbb{R})) \mid f(2) = 0\}$ is
prime. -/
theorem isPrime_discreteRealZeroAtTwoIdeal : discreteRealZeroAtTwoIdeal.IsPrime := by
  rw [discreteRealZeroAtTwoIdeal_def, RingHom.ker_eq_comap_bot]
  exact Ideal.IsPrime.comap (@evalIntHom ℝ ⊤ (2 : ℝ)) (hK := isPrime_bot_of_isDomain)

/-- In $\mathcal{M}_F(\mathbb{R}, \mathcal{P}(\mathbb{R}))$, the ideal $\langle P, 2 \rangle$ is
maximal. -/
theorem isMaximal_discreteRealZeroAtTwoIdeal_sup_span_two :
    (discreteRealZeroAtTwoIdeal ⊔ Ideal.span {(2 : @finiteIntRangeSubring ℝ ⊤)}).IsMaximal := by
  rw [discreteRealZeroAtTwoIdeal_def]
  have heq := @ker_evalIntHom_sup_span_intCast ℝ ⊤ (2 : ℝ) (2 : ℤ)
  change (RingHom.ker (@evalIntHom ℝ ⊤ 2) ⊔
    Ideal.span {((2 : ℤ) : @finiteIntRangeSubring ℝ ⊤)}).IsMaximal
  rw [heq]
  have _ : (Ideal.span {(2 : ℤ)}).IsMaximal := isMaximal_int_span_two
  exact Ideal.comap_isMaximal_of_surjective _ (@evalIntHom_surjective ℝ ⊤ (2 : ℝ))

/-- In $\mathcal{M}_F(\mathbb{R}, \mathcal{P}(\mathbb{R}))$, the ideal $\langle P, 3 \rangle$ is
maximal. -/
theorem isMaximal_discreteRealZeroAtTwoIdeal_sup_span_three :
    (discreteRealZeroAtTwoIdeal ⊔ Ideal.span {(3 : @finiteIntRangeSubring ℝ ⊤)}).IsMaximal := by
  rw [discreteRealZeroAtTwoIdeal_def]
  have heq := @ker_evalIntHom_sup_span_intCast ℝ ⊤ (2 : ℝ) (3 : ℤ)
  change (RingHom.ker (@evalIntHom ℝ ⊤ 2) ⊔
    Ideal.span {((3 : ℤ) : @finiteIntRangeSubring ℝ ⊤)}).IsMaximal
  rw [heq]
  have _ : (Ideal.span {(3 : ℤ)}).IsMaximal := isMaximal_int_span_three
  exact Ideal.comap_isMaximal_of_surjective _ (@evalIntHom_surjective ℝ ⊤ (2 : ℝ))

/-- In $\mathcal{M}_F(\mathbb{R}, \mathcal{P}(\mathbb{R}))$, the maximal extensions
$\langle P, 2 \rangle$ and $\langle P, 3 \rangle$ of $P$ are distinct. -/
theorem discreteRealZeroAtTwoIdeal_sup_span_two_ne_three :
    discreteRealZeroAtTwoIdeal ⊔ Ideal.span {(2 : @finiteIntRangeSubring ℝ ⊤)} ≠
      discreteRealZeroAtTwoIdeal ⊔ Ideal.span {(3 : @finiteIntRangeSubring ℝ ⊤)} := by
  rw [discreteRealZeroAtTwoIdeal_def]
  have heq₂ := @ker_evalIntHom_sup_span_intCast ℝ ⊤ (2 : ℝ) (2 : ℤ)
  have heq₃ := @ker_evalIntHom_sup_span_intCast ℝ ⊤ (2 : ℝ) (3 : ℤ)
  change RingHom.ker (@evalIntHom ℝ ⊤ 2) ⊔
      Ideal.span {((2 : ℤ) : @finiteIntRangeSubring ℝ ⊤)} ≠
    RingHom.ker (@evalIntHom ℝ ⊤ 2) ⊔
      Ideal.span {((3 : ℤ) : @finiteIntRangeSubring ℝ ⊤)}
  rw [heq₂, heq₃]
  intro h
  exact int_span_two_ne_span_three
    (Ideal.comap_injective_of_surjective _ (@evalIntHom_surjective ℝ ⊤ (2 : ℝ)) h)

end GelfandBijection

/-! ### 2. Hull-Kernel Topology $\tau_S$, Characteristic Topology $\tau_\chi$, and Continuity -/

section CharacteristicTopology

/-- The hull-kernel structure space `MaximalSpectrum R` of any commutative ring `R` is a $T_1$
topological space. -/
theorem t1Space_maximalSpectrum (R : Type*) [CommRing R] : T1Space (MaximalSpectrum R) where
  t1 x := by
    have heq : ({x} : Set (MaximalSpectrum R)) = MaximalSpectrum.zeroLocus x.asIdeal := by
      ext m
      simp only [Set.mem_singleton_iff, MaximalSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      exact ⟨fun h ↦ h ▸ le_rfl,
        fun hle ↦ MaximalSpectrum.ext (x.isMaximal.eq_of_le m.isMaximal.ne_top hle).symm⟩
    rw [heq]
    exact MaximalSpectrum.isClosed_zeroLocus (x.asIdeal : Set R)

variable {X : Type*} [MeasurableSpace X]

/-- Characteristic closed set $\mathcal{M}_{\chi_E} = \{M \in \mathcal{M}_S \mid \chi_E \in M\}$ in
`MaximalSpectrum S`. -/
noncomputable def chiClosed (S : Subring (MeasurableFun X)) [IsChiRing S]
    (E : Set X) (hE : MeasurableSet E) : Set (MaximalSpectrum S) :=
  MaximalSpectrum.zeroLocus {chiSubring S E hE}

/-- Definitional unfolding of `chiClosed`. -/
theorem chiClosed_def (S : Subring (MeasurableFun X)) [IsChiRing S]
    (E : Set X) (hE : MeasurableSet E) :
    chiClosed S E hE = MaximalSpectrum.zeroLocus {chiSubring S E hE} := rfl

@[simp, grind =] theorem mem_chiClosed_iff {S : Subring (MeasurableFun X)} [IsChiRing S]
    {E : Set X} {hE : MeasurableSet E} {M : MaximalSpectrum S} :
    M ∈ chiClosed S E hE ↔ chiSubring S E hE ∈ M.asIdeal := by
  rw [chiClosed_def, MaximalSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]

@[simp, grind =] theorem chiClosed_empty (S : Subring (MeasurableFun X)) [IsChiRing S] :
    chiClosed S ∅ MeasurableSet.empty = Set.univ := by ext M; simp [mem_chiClosed_iff]

@[simp, grind =] theorem chiClosed_univ (S : Subring (MeasurableFun X)) [IsChiRing S] :
    chiClosed S Set.univ MeasurableSet.univ = ∅ := by
  ext M
  simp only [mem_chiClosed_iff, chiSubring_univ, Set.mem_empty_iff_false, iff_false]
  exact M.asIdeal.ne_top_iff_one.mp M.isMaximal.ne_top

/-- Binary union identity $\mathcal{M}_{\chi_E} \cup \mathcal{M}_{\chi_F} =
\mathcal{M}_{\chi_{E \cap F}}$. -/
theorem chiClosed_union (S : Subring (MeasurableFun X)) [IsChiRing S]
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    chiClosed S E hE ∪ chiClosed S F hF = chiClosed S (E ∩ F) (hE.inter hF) := by
  ext M
  simp only [Set.mem_union, mem_chiClosed_iff, chiSubring_inter S hE hF]
  exact (M.isMaximal.isPrime.mul_mem_iff_mem_or_mem).symm

/-- Every characteristic closed set `chiClosed S E hE` is closed in the hull-kernel topology. -/
theorem isClosed_chiClosed (S : Subring (MeasurableFun X)) [IsChiRing S]
    (E : Set X) (hE : MeasurableSet E) : IsClosed (chiClosed S E hE) :=
  MaximalSpectrum.isClosed_zeroLocus _

/-- Characteristic open set $(\mathcal{M}_{\chi_E})^c = \{M \in \mathcal{M}_S \mid \chi_E \notin
M\}$ in `MaximalSpectrum S`. -/
noncomputable def chiOpen (S : Subring (MeasurableFun X)) [IsChiRing S]
    (E : Set X) (hE : MeasurableSet E) : Set (MaximalSpectrum S) :=
  (chiClosed S E hE)ᶜ

/-- Definitional unfolding of `chiOpen`. -/
theorem chiOpen_def (S : Subring (MeasurableFun X)) [IsChiRing S]
    (E : Set X) (hE : MeasurableSet E) :
    chiOpen S E hE = (chiClosed S E hE)ᶜ := rfl

@[simp, grind =] theorem mem_chiOpen_iff {S : Subring (MeasurableFun X)} [IsChiRing S]
    {E : Set X} {hE : MeasurableSet E} {M : MaximalSpectrum S} :
    M ∈ chiOpen S E hE ↔ chiSubring S E hE ∉ M.asIdeal := by
  rw [chiOpen_def, Set.mem_compl_iff, mem_chiClosed_iff]

@[simp, grind =] theorem chiOpen_univ (S : Subring (MeasurableFun X)) [IsChiRing S] :
    chiOpen S Set.univ MeasurableSet.univ = Set.univ := by
  rw [chiOpen_def, chiClosed_univ, Set.compl_empty]

@[simp, grind =] theorem chiOpen_empty (S : Subring (MeasurableFun X)) [IsChiRing S] :
    chiOpen S ∅ MeasurableSet.empty = ∅ := by
  rw [chiOpen_def, chiClosed_empty, Set.compl_univ]

/-- Binary intersection identity `chiOpen S E hE ∩ chiOpen S F hF = chiOpen S (E ∩ F) _`. -/
theorem chiOpen_inter (S : Subring (MeasurableFun X)) [IsChiRing S]
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    chiOpen S E hE ∩ chiOpen S F hF = chiOpen S (E ∩ F) (hE.inter hF) := by
  rw [chiOpen_def, chiOpen_def, chiOpen_def, ← Set.compl_union, chiClosed_union]

/-- Duality between characteristic opens and complements: `chiOpen S E hE = chiClosed S Eᶜ _`. -/
theorem chiOpen_eq_chiClosed_compl (S : Subring (MeasurableFun X)) [IsChiRing S]
    {E : Set X} (hE : MeasurableSet E) :
    chiOpen S E hE = chiClosed S Eᶜ hE.compl := by
  ext M
  rw [mem_chiOpen_iff, mem_chiClosed_iff]
  have hsum : chiSubring S E hE + chiSubring S Eᶜ hE.compl = 1 := by
    rw [chiSubring_compl S hE]; ring
  refine ⟨fun hnot ↦ ?_, fun hmem hE_mem ↦ ?_⟩
  · have hprod : chiSubring S E hE * chiSubring S Eᶜ hE.compl ∈ M.asIdeal := by
      rw [chiSubring_mul_compl S hE]; exact M.asIdeal.zero_mem
    exact (M.isMaximal.isPrime.mem_or_mem hprod).resolve_left hnot
  · have h1 : (1 : S) ∈ M.asIdeal := hsum ▸ M.asIdeal.add_mem hE_mem hmem
    exact M.isMaximal.ne_top (M.asIdeal.eq_top_of_isUnit_mem h1 isUnit_one)

/-- Every characteristic open set `chiOpen S E hE` is open in the hull-kernel topology. -/
theorem isOpen_chiOpen (S : Subring (MeasurableFun X)) [IsChiRing S]
    (E : Set X) (hE : MeasurableSet E) : IsOpen (chiOpen S E hE) :=
  (isClosed_chiClosed S E hE).isOpen_compl

/-- Characteristic topology $\tau_\chi$ on `MaximalSpectrum S`, generated by the open basis
`{chiOpen S E hE | E ∈ \mathcal{A}}`. -/
@[instance_reducible]
def chiTopology (S : Subring (MeasurableFun X)) [IsChiRing S] :
    TopologicalSpace (MaximalSpectrum S) :=
  TopologicalSpace.generateFrom
    {U : Set (MaximalSpectrum S) | ∃ (E : Set X) (hE : MeasurableSet E), U = chiOpen S E hE}

/-- Definitional unfolding of `chiTopology`. -/
theorem chiTopology_def (S : Subring (MeasurableFun X)) [IsChiRing S] :
    chiTopology S = TopologicalSpace.generateFrom
      {U : Set (MaximalSpectrum S) |
        ∃ (E : Set X) (hE : MeasurableSet E), U = chiOpen S E hE} := rfl

/-- The family `{chiOpen S E hE | E ∈ \mathcal{A}}` forms a topological basis for
`chiTopology S`. -/
theorem isTopologicalBasis_chiOpen (S : Subring (MeasurableFun X)) [IsChiRing S] :
    @TopologicalSpace.IsTopologicalBasis (MaximalSpectrum S) (chiTopology S)
      {U : Set (MaximalSpectrum S) |
        ∃ (E : Set X) (hE : MeasurableSet E), U = chiOpen S E hE} :=
  @TopologicalSpace.IsTopologicalBasis.mk (MaximalSpectrum S) (chiTopology S) _
    (by
      rintro _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩ M hM
      exact ⟨chiOpen S (E ∩ F) (hE.inter hF), ⟨E ∩ F, hE.inter hF, rfl⟩,
        chiOpen_inter S hE hF ▸ hM, (chiOpen_inter S hE hF).symm.subset⟩)
    (Set.eq_univ_of_forall fun M ↦
      ⟨Set.univ, ⟨Set.univ, MeasurableSet.univ, (chiOpen_univ S).symm⟩, Set.mem_univ M⟩)
    rfl

/-- The hull-kernel topology $\tau_S$ on `MaximalSpectrum S` refines `chiTopology S`
($\tau_\chi \subseteq \tau_S$ as families of open sets). -/
theorem zariskiTopology_le_chiTopology (S : Subring (MeasurableFun X)) [IsChiRing S] :
    (inferInstance : TopologicalSpace (MaximalSpectrum S)) ≤ chiTopology S := by
  rw [chiTopology_def, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨E, hE, rfl⟩
  exact isOpen_chiOpen S E hE

/-- Every set open in `chiTopology S` is open in the hull-kernel topology on `MaximalSpectrum S`. -/
theorem isOpen_of_isOpen_chiTopology (S : Subring (MeasurableFun X)) [IsChiRing S]
    {U : Set (MaximalSpectrum S)} (hU : (chiTopology S).IsOpen U) : IsOpen U :=
  zariskiTopology_le_chiTopology S U hU

/-- Bundled copy of `MaximalSpectrum S` equipped with the characteristic topology $\tau_\chi$. -/
@[ext]
structure ChiMaximalSpectrum (S : Subring (MeasurableFun X)) where
  /-- Underlying point of `MaximalSpectrum S`. -/
  toMaximalSpectrum : MaximalSpectrum S

instance instTopologicalSpaceChiMaximalSpectrum (S : Subring (MeasurableFun X)) [IsChiRing S] :
    TopologicalSpace (ChiMaximalSpectrum S) :=
  TopologicalSpace.induced ChiMaximalSpectrum.toMaximalSpectrum (chiTopology S)

/-- Canonical identity map `MaximalSpectrum S → ChiMaximalSpectrum S` from $\tau_S$ to
$\tau_\chi$. -/
def toChiMaximalSpectrum (S : Subring (MeasurableFun X)) (M : MaximalSpectrum S) :
    ChiMaximalSpectrum S := ⟨M⟩

/-- Definitional unfolding of `toChiMaximalSpectrum`. -/
theorem toChiMaximalSpectrum_def (S : Subring (MeasurableFun X)) (M : MaximalSpectrum S) :
    toChiMaximalSpectrum S M = ⟨M⟩ := rfl

@[simp, grind =] theorem toMaximalSpectrum_toChiMaximalSpectrum
    (S : Subring (MeasurableFun X)) (M : MaximalSpectrum S) :
    (toChiMaximalSpectrum S M).toMaximalSpectrum = M := rfl

@[simp, grind =] theorem toChiMaximalSpectrum_toMaximalSpectrum
    (S : Subring (MeasurableFun X)) (M : ChiMaximalSpectrum S) :
    toChiMaximalSpectrum S M.toMaximalSpectrum = M := rfl

theorem bijective_toChiMaximalSpectrum (S : Subring (MeasurableFun X)) :
    Function.Bijective (toChiMaximalSpectrum S) :=
  ⟨fun _ _ h ↦ congrArg ChiMaximalSpectrum.toMaximalSpectrum h, fun M ↦ ⟨M.toMaximalSpectrum, rfl⟩⟩

/-- Continuity of the canonical map `MaximalSpectrum S → ChiMaximalSpectrum S` ($\tau_\chi
\subseteq \tau_S$). -/
theorem continuous_toChiMaximalSpectrum (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Continuous (toChiMaximalSpectrum S) := by
  rw [continuous_iff_le_induced]
  change (inferInstance : TopologicalSpace (MaximalSpectrum S)) ≤
    TopologicalSpace.induced (toChiMaximalSpectrum S)
      (TopologicalSpace.induced ChiMaximalSpectrum.toMaximalSpectrum (chiTopology S))
  rw [induced_compose,
    show ChiMaximalSpectrum.toMaximalSpectrum ∘ toChiMaximalSpectrum S = id from rfl,
    induced_id (t := chiTopology S)]
  exact zariskiTopology_le_chiTopology S

instance instCompactSpaceChiMaximalSpectrum (S : Subring (MeasurableFun X)) [IsChiRing S] :
    CompactSpace (ChiMaximalSpectrum S) := by
  rw [← isCompact_univ_iff]
  have huniv : (Set.univ : Set (ChiMaximalSpectrum S)) =
      toChiMaximalSpectrum S '' Set.univ := by
    rw [Set.image_univ, (bijective_toChiMaximalSpectrum S).surjective.range_eq]
  rw [huniv]
  exact isCompact_univ.image (continuous_toChiMaximalSpectrum S)

/-- The map $\mathcal{Z}_S^\chi : (\mathcal{M}_S, \tau_\chi) \to (\mathcal{U}_X, \tau)$ on
`ChiMaximalSpectrum S`. -/
def zMapChi (S : Subring (MeasurableFun X)) [IsChiRing S] (M : ChiMaximalSpectrum S) :
    MeasurableUltrafilter X :=
  zMap S M.toMaximalSpectrum

/-- Definitional unfolding of `zMapChi`. -/
theorem zMapChi_def (S : Subring (MeasurableFun X)) [IsChiRing S] (M : ChiMaximalSpectrum S) :
    zMapChi S M = zMap S M.toMaximalSpectrum := rfl

@[simp, grind =] theorem zMapChi_apply (S : Subring (MeasurableFun X)) [IsChiRing S]
    (M : MaximalSpectrum S) :
    zMapChi S (toChiMaximalSpectrum S M) = zMap S M := rfl

@[simp] theorem zMapChi_comp_toChiMaximalSpectrum (S : Subring (MeasurableFun X)) [IsChiRing S] :
    zMapChi S ∘ toChiMaximalSpectrum S = zMap S := rfl

theorem zMapChi_surjective (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Function.Surjective (zMapChi S) :=
  fun U ↦ let ⟨M, hM⟩ := zMap_surjective S U; ⟨toChiMaximalSpectrum S M, hM⟩

/-- Preimage identity $\mathcal{Z}_S^{-1}[S_E] = \mathcal{M}_{\chi_{X \setminus E}}$ for every
measurable set `E`. -/
theorem preimage_zMap_stoneSet (S : Subring (MeasurableFun X)) [IsChiRing S]
    {E : Set X} (hE : MeasurableSet E) :
    zMap S ⁻¹' stoneSet E hE = chiClosed S Eᶜ hE.compl := by
  ext M; rw [mem_chiClosed_iff]; exact (chiSubring_compl_mem_asIdeal_iff S M hE).symm

/-- Open-form preimage identity `zMap S ⁻¹' stoneSet E hE = chiOpen S E hE`. -/
theorem preimage_zMap_stoneSet_eq_chiOpen (S : Subring (MeasurableFun X)) [IsChiRing S]
    {E : Set X} (hE : MeasurableSet E) :
    zMap S ⁻¹' stoneSet E hE = chiOpen S E hE := by
  rw [preimage_zMap_stoneSet S hE, chiOpen_eq_chiClosed_compl S hE]

/-- Preimage identity $(\mathcal{Z}_S^\chi)^{-1}[S_E] = \mathcal{M}_{\chi_{X \setminus E}}$ on
`ChiMaximalSpectrum S`. -/
theorem preimage_zMapChi_stoneSet (S : Subring (MeasurableFun X)) [IsChiRing S]
    {E : Set X} (hE : MeasurableSet E) :
    zMapChi S ⁻¹' stoneSet E hE =
      ChiMaximalSpectrum.toMaximalSpectrum ⁻¹' chiClosed S Eᶜ hE.compl := by
  rw [← preimage_zMap_stoneSet S hE]; rfl

/-- `chiTopology S` coincides with the topology induced from the Stone topology on
`MeasurableUltrafilter X` along `zMap S`. -/
theorem chiTopology_eq_induced_zMap (S : Subring (MeasurableFun X)) [IsChiRing S] :
    chiTopology S = TopologicalSpace.induced (zMap S) inferInstance := by
  rw [isTopologicalBasis_stoneSet.eq_generateFrom, induced_generateFrom_eq, chiTopology_def]
  congr 1; ext U; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨E, hE, rfl⟩
    exact ⟨stoneSet E hE, ⟨E, hE, rfl⟩, preimage_zMap_stoneSet_eq_chiOpen S hE⟩
  · rintro ⟨_, ⟨E, hE, rfl⟩, rfl⟩
    exact ⟨E, hE, preimage_zMap_stoneSet_eq_chiOpen S hE⟩

/-- `zMapChi S : ChiMaximalSpectrum S → MeasurableUltrafilter X` is a topological inducing map. -/
theorem isInducing_zMapChi (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Topology.IsInducing (zMapChi S) := by
  refine ⟨?_⟩
  change TopologicalSpace.induced ChiMaximalSpectrum.toMaximalSpectrum (chiTopology S) =
    TopologicalSpace.induced (zMap S ∘ ChiMaximalSpectrum.toMaximalSpectrum) inferInstance
  rw [chiTopology_eq_induced_zMap S, induced_compose]

/-- Continuity of $\mathcal{Z}_S^\chi : (\mathcal{M}_S, \tau_\chi) \to (\mathcal{U}_X, \tau)$. -/
theorem continuous_zMapChi (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Continuous (zMapChi S) :=
  (isInducing_zMapChi S).continuous

/-- Continuity of $\mathcal{Z}_S : (\mathcal{M}_S, \tau_S) \to (\mathcal{U}_X, \tau)$. -/
theorem continuous_zMap (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Continuous (zMap S) :=
  (continuous_zMapChi S).comp (continuous_toChiMaximalSpectrum S)

end CharacteristicTopology

/-! ### 3. Quotient Space $(\mathcal{M}_S / {\sim}, \tau_q)$ and Stone Homeomorphism -/

section QuotientStructureSpace

variable {X : Type*} [MeasurableSpace X]

/-- Equivalence relation $M \sim N \iff \mathcal{Z}_S[M] = \mathcal{Z}_S[N]$ on
`MaximalSpectrum S`. -/
def zRelSetoid (S : Subring (MeasurableFun X)) [IsChiRing S] : Setoid (MaximalSpectrum S) :=
  Setoid.ker (zMap S)

/-- Definitional unfolding of `zRelSetoid`. -/
theorem zRelSetoid_def (S : Subring (MeasurableFun X)) [IsChiRing S] :
    zRelSetoid S = Setoid.ker (zMap S) := rfl

@[simp, grind =] theorem zRelSetoid_rel_iff {S : Subring (MeasurableFun X)} [IsChiRing S]
    {M N : MaximalSpectrum S} :
    (zRelSetoid S).r M N ↔ zMap S M = zMap S N := Iff.rfl

/-- Quotient space $\mathcal{M}_S / {\sim}$ equipped with the quotient topology $\tau_q$. -/
abbrev MaximalSpectrumQuot (S : Subring (MeasurableFun X)) [IsChiRing S] : Type _ :=
  Quotient (zRelSetoid S)

/-- Canonical quotient map $\Pi : \mathcal{M}_S \to \mathcal{M}_S / {\sim}$. -/
def zQuotMk (S : Subring (MeasurableFun X)) [IsChiRing S] :
    MaximalSpectrum S → MaximalSpectrumQuot S :=
  Quotient.mk (zRelSetoid S)

/-- Definitional unfolding of `zQuotMk`. -/
theorem zQuotMk_def (S : Subring (MeasurableFun X)) [IsChiRing S] :
    zQuotMk S = Quotient.mk (zRelSetoid S) := rfl

theorem continuous_zQuotMk (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Continuous (zQuotMk S) :=
  continuous_quotient_mk'

theorem surjective_zQuotMk (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Function.Surjective (zQuotMk S) :=
  Quotient.mk_surjective

/-- Induced map $\mathcal{Z}_S^0 : \mathcal{M}_S / {\sim} \to \mathcal{U}_X$ factoring
$\mathcal{Z}_S$ through $\Pi$. -/
def zMapQuot (S : Subring (MeasurableFun X)) [IsChiRing S] :
    MaximalSpectrumQuot S → MeasurableUltrafilter X :=
  Quotient.lift (zMap S) fun _ _ h ↦ h

/-- Definitional unfolding of `zMapQuot`. -/
theorem zMapQuot_def (S : Subring (MeasurableFun X)) [IsChiRing S] :
    zMapQuot S = Quotient.lift (zMap S) (fun _ _ h ↦ h) := rfl

@[simp, grind =] theorem zMapQuot_mk (S : Subring (MeasurableFun X)) [IsChiRing S]
    (M : MaximalSpectrum S) :
    zMapQuot S (zQuotMk S M) = zMap S M := rfl

/-- Commutative diagram identity $\mathcal{Z}_S^0 \circ \Pi = \mathcal{Z}_S$. -/
theorem zMapQuot_comp_zQuotMk (S : Subring (MeasurableFun X)) [IsChiRing S] :
    zMapQuot S ∘ zQuotMk S = zMap S := rfl

theorem continuous_zMapQuot (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Continuous (zMapQuot S) :=
  (continuous_zMap S).quotient_lift _

theorem bijective_zMapQuot (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Function.Bijective (zMapQuot S) := by
  refine ⟨?_, fun U ↦ ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | h M₁ =>
    induction q₂ using Quotient.inductionOn with | h M₂ =>
    exact Quotient.sound h
  · obtain ⟨M, hM⟩ := zMap_surjective S U
    exact ⟨zQuotMk S M, hM⟩

/-- Homeomorphism $\mathcal{Z}_S^0 : (\mathcal{M}_S / {\sim}, \tau_q) \simeq_{\mathrm{top}}
(\mathcal{U}_X, \tau)$ between the quotient structure space and the Stone space of
$\mathcal{A}$-ultrafilters. -/
noncomputable def zMapQuotHomeomorph (S : Subring (MeasurableFun X)) [IsChiRing S] :
    MaximalSpectrumQuot S ≃ₜ MeasurableUltrafilter X :=
  (continuous_zMapQuot S).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_zMapQuot S))

@[simp, grind =] theorem zMapQuotHomeomorph_apply (S : Subring (MeasurableFun X)) [IsChiRing S]
    (q : MaximalSpectrumQuot S) :
    zMapQuotHomeomorph S q = zMapQuot S q := rfl

/-- The quotient map $\mathcal{Z}_S^0 : (\mathcal{M}_S / {\sim}, \tau_q) \to (\mathcal{U}_X, \tau)$
is a homeomorphism. -/
theorem isHomeomorph_zMapQuot (S : Subring (MeasurableFun X)) [IsChiRing S] :
    IsHomeomorph (zMapQuot S) :=
  (zMapQuotHomeomorph S).isHomeomorph

end QuotientStructureSpace

/-! ### 4. Gelfand Homeomorphism Equivalences and Finite-Ultrafilter Recovery -/

section GelfandHomeomorphisms

variable {X : Type*} [MeasurableSpace X]

/-- A $\chi$-ring `S` is a Gelfand ring if and only if $\mathcal{Z}_S : (\mathcal{M}_S, \tau_S) \to
(\mathcal{U}_X, \tau)$ is a homeomorphism. -/
theorem isGelfandRing_iff_isHomeomorph_zMap (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Ring.IsGelfandRing S ↔ IsHomeomorph (zMap S) := by
  refine ⟨fun hG ↦ ?_, fun hh ↦ (zMap_injective_iff_isGelfandRing S).mp hh.bijective.1⟩
  let e : MaximalSpectrum S ≃ MeasurableUltrafilter X :=
    Equiv.ofBijective (zMap S) ((zMap_bijective_iff_isGelfandRing S).mpr hG)
  exact ((continuous_zMap S).homeoOfEquivCompactToT2 (f := e)).isHomeomorph

/-- Canonical Stone homeomorphism $(\mathcal{M}_S, \tau_S) \simeq_{\mathrm{top}} (\mathcal{U}_X,
\tau)$ for a Gelfand $\chi$-ring `S`. -/
noncomputable def zMapHomeomorph (S : Subring (MeasurableFun X)) [IsChiRing S]
    [Ring.IsGelfandRing S] : MaximalSpectrum S ≃ₜ MeasurableUltrafilter X :=
  (continuous_zMap S).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (zMap S) ((zMap_bijective_iff_isGelfandRing S).mpr inferInstance))

@[simp, grind =] theorem zMapHomeomorph_apply (S : Subring (MeasurableFun X)) [IsChiRing S]
    [Ring.IsGelfandRing S] (M : MaximalSpectrum S) :
    zMapHomeomorph S M = zMap S M := rfl

/-- When `S` is a Gelfand $\chi$-ring, `MaximalSpectrum S` is homeomorphic to
`MeasurableUltrafilter X`. -/
theorem nonempty_maximalSpectrum_homeomorph_of_isGelfandRing
    (S : Subring (MeasurableFun X)) [IsChiRing S] [Ring.IsGelfandRing S] :
    Nonempty (MaximalSpectrum S ≃ₜ MeasurableUltrafilter X) :=
  ⟨zMapHomeomorph S⟩

/-- When `MeasurableUltrafilter X` is finite, any abstract homeomorphism
`MaximalSpectrum S ≃ₜ MeasurableUltrafilter X` implies that the $\chi$-ring `S` is Gelfand. -/
theorem isGelfandRing_of_maximalSpectrum_homeomorph_of_finite
    (S : Subring (MeasurableFun X)) [IsChiRing S] [Finite (MeasurableUltrafilter X)]
    (h : Nonempty (MaximalSpectrum S ≃ₜ MeasurableUltrafilter X)) :
    Ring.IsGelfandRing S := by
  obtain ⟨e⟩ := h
  have hsurj : Function.Surjective (zMap S ∘ e.symm) :=
    (zMap_surjective S).comp e.symm.surjective
  have hinj_comp : Function.Injective (zMap S ∘ e.symm) :=
    (Finite.surjective_iff_bijective.mp hsurj).1
  refine (zMap_injective_iff_isGelfandRing S).mp fun M N hMN ↦ ?_
  have heq : (zMap S ∘ e.symm) (e M) = (zMap S ∘ e.symm) (e N) := by
    simpa [Function.comp_apply] using hMN
  exact e.injective (hinj_comp heq)

end GelfandHomeomorphisms

/-! ### 5. Counterexample to $(3) \Rightarrow (1)$ on $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ -/

section CounterexampleHomeomorphNotGelfand

private lemma coprime_six_pos {b : ℕ} (hb : Nat.Coprime b 6) : 0 < b := by
  rcases eq_or_ne b 0 with rfl | hne
  · simp [Nat.Coprime] at hb
  · exact Nat.pos_of_ne_zero hne

private lemma coprime_six_cast_ne_zero {b : ℕ} (hb : Nat.Coprime b 6) : (b : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (coprime_six_pos hb).ne'

/-- The semilocal subring $\mathbb{Z}_{(2)} \cap \mathbb{Z}_{(3)} = \{a / b \in \mathbb{R} \mid
a \in \mathbb{Z},\, b \in \mathbb{N},\, \gcd(b, 6) = 1\}$ of $\mathbb{R}$. -/
def subringZ23 : Subring ℝ where
  carrier := {r : ℝ | ∃ (a : ℤ) (b : ℕ), Nat.Coprime b 6 ∧ r = (a : ℝ) / (b : ℝ)}
  mul_mem' {r₁ r₂} := by
    rintro ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
    refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
    push_cast
    ring
  one_mem' := ⟨1, 1, by decide, by simp⟩
  add_mem' {r₁ r₂} := by
    rintro ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
    have hb₁0 : (b₁ : ℝ) ≠ 0 := coprime_six_cast_ne_zero hb₁
    have hb₂0 : (b₂ : ℝ) ≠ 0 := coprime_six_cast_ne_zero hb₂
    rw [div_add_div _ _ hb₁0 hb₂0]
    push_cast
    ring
  zero_mem' := ⟨0, 1, by decide, by simp⟩
  neg_mem' {r} := by
    rintro ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by push_cast; ring⟩

/-- Definitional characterization of `subringZ23`. -/
theorem subringZ23_def :
    (subringZ23 : Set ℝ) =
      {r : ℝ | ∃ (a : ℤ) (b : ℕ), Nat.Coprime b 6 ∧ r = (a : ℝ) / (b : ℝ)} := rfl

@[simp, grind =] theorem mem_subringZ23_iff {r : ℝ} :
    r ∈ subringZ23 ↔ ∃ (a : ℤ) (b : ℕ), Nat.Coprime b 6 ∧ r = (a : ℝ) / (b : ℝ) := Iff.rfl

private lemma isUnit_natCast_subringZ23 {b : ℕ} (hb : Nat.Coprime b 6) :
    IsUnit (b : subringZ23) := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨(1 : ℝ) / (b : ℝ), ⟨1, b, hb, by simp⟩⟩, ?_⟩
  ext
  change (b : ℝ) * (1 / (b : ℝ)) = 1
  exact mul_one_div_cancel (coprime_six_cast_ne_zero hb)

private lemma exists_mul_natCast_eq_intCast (x : subringZ23) :
    ∃ (a : ℤ) (b : ℕ), Nat.Coprime b 6 ∧ x * (b : subringZ23) = (a : subringZ23) := by
  obtain ⟨a, b, hb, hx⟩ := x.2
  refine ⟨a, b, hb, Subtype.ext ?_⟩
  change x.1 * (b : ℝ) = (a : ℝ)
  rw [hx, div_mul_cancel₀ _ (coprime_six_cast_ne_zero hb)]

private lemma mem_span_prime_subringZ23_iff {p : ℕ} (hp : Nat.Prime p) (hp6 : p ∣ 6)
    {x : subringZ23} {a : ℤ} {b : ℕ} (hb : Nat.Coprime b 6)
    (hxb : x * (b : subringZ23) = (a : subringZ23)) :
    x ∈ Ideal.span {(p : subringZ23)} ↔ (p : ℤ) ∣ a := by
  refine ⟨fun hmem ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨c, d, hd, hyd⟩ := exists_mul_natCast_eq_intCast y
    have hreal : (a : ℝ) * (d : ℝ) = (p : ℝ) * ((c : ℝ) * (b : ℝ)) := by
      have hx_val : x.1 * (b : ℝ) = (a : ℝ) := congrArg Subtype.val hxb
      have hy_val : x.1 = (p : ℝ) * y.1 := congrArg Subtype.val hy
      have hyd_val : y.1 * (d : ℝ) = (c : ℝ) := congrArg Subtype.val hyd
      calc (a : ℝ) * (d : ℝ) = x.1 * (b : ℝ) * (d : ℝ) := by rw [← hx_val]
        _ = (p : ℝ) * (y.1 * (d : ℝ)) * (b : ℝ) := by rw [hy_val]; ring
        _ = (p : ℝ) * ((c : ℝ) * (b : ℝ)) := by rw [hyd_val]; ring
    have hint : a * (d : ℤ) = (p : ℤ) * (c * (b : ℤ)) := by exact_mod_cast hreal
    have hdvd : (p : ℤ) ∣ a * (d : ℤ) := ⟨c * b, hint⟩
    have hcop_pd : Nat.Coprime p d := (Nat.Coprime.coprime_dvd_right hp6 hd).symm
    rcases Int.Prime.dvd_mul' hp hdvd with hpa | hpd
    · exact hpa
    · have hpd_nat : p ∣ d := Int.ofNat_dvd.mp hpd
      exact False.elim (hp.not_dvd_one (hcop_pd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpd_nat))
  · obtain ⟨u, hu⟩ := isUnit_natCast_subringZ23 hb
    rw [Ideal.mem_span_singleton]
    refine ⟨(k : subringZ23) * ↑u⁻¹, ?_⟩
    calc x = x * 1 := (mul_one x).symm
      _ = x * ((b : subringZ23) * ↑u⁻¹) := by
        rw [← hu, Units.mul_inv]
      _ = (x * (b : subringZ23)) * ↑u⁻¹ := (mul_assoc _ _ _).symm
      _ = (p : subringZ23) * ((k : subringZ23) * ↑u⁻¹) := by rw [hxb, hk]; push_cast; ring

private lemma isMaximal_span_two_subringZ23 :
    (Ideal.span {(2 : subringZ23)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J x hIJ hxI hxJ ↦ ?_⟩
  · have hdvd := (mem_span_prime_subringZ23_iff Nat.prime_two (by decide)
      (a := 1) (b := 1) (by decide) (by simp)).mp h1
    omega
  · obtain ⟨a, b, hb, hxb⟩ := exists_mul_natCast_eq_intCast x
    have hndvd : ¬ ((2 : ℤ) ∣ a) := fun hdvd ↦
      hxI ((mem_span_prime_subringZ23_iff Nat.prime_two (by decide) hb hxb).mpr hdvd)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    have hident : (1 : subringZ23) =
        x * (b : subringZ23) - (2 : subringZ23) * (k : subringZ23) := by
      rw [hxb, hk]; push_cast; ring
    rw [hident]
    exact J.sub_mem (J.mul_mem_right _ hxJ) (J.mul_mem_right _ (hIJ (Ideal.subset_span rfl)))

private lemma isMaximal_span_three_subringZ23 :
    (Ideal.span {(3 : subringZ23)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J x hIJ hxI hxJ ↦ ?_⟩
  · have hdvd := (mem_span_prime_subringZ23_iff Nat.prime_three (by decide)
      (a := 1) (b := 1) (by decide) (by simp)).mp h1
    omega
  · obtain ⟨a, b, hb, hxb⟩ := exists_mul_natCast_eq_intCast x
    have hndvd : ¬ ((3 : ℤ) ∣ a) := fun hdvd ↦
      hxI ((mem_span_prime_subringZ23_iff Nat.prime_three (by decide) hb hxb).mpr hdvd)
    have hmod : (∃ k : ℤ, a = 3 * k + 1) ∨ (∃ k : ℤ, a = 3 * k - 1) := by
      rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with h1 | h2
      · exact Or.inl ⟨a / 3, by omega⟩
      · exact Or.inr ⟨a / 3 + 1, by omega⟩
    have h3mem : (3 : subringZ23) ∈ J := hIJ (Ideal.subset_span rfl)
    rcases hmod with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hident : (1 : subringZ23) =
          x * (b : subringZ23) - (3 : subringZ23) * (k : subringZ23) := by
        rw [hxb, hk]; push_cast; ring
      rw [hident]
      exact J.sub_mem (J.mul_mem_right _ hxJ) (J.mul_mem_right _ h3mem)
    · have hident : (1 : subringZ23) =
          (3 : subringZ23) * (k : subringZ23) - x * (b : subringZ23) := by
        rw [hxb, hk]; push_cast; ring
      rw [hident]
      exact J.sub_mem (J.mul_mem_right _ h3mem) (J.mul_mem_right _ hxJ)

private lemma span_two_ne_span_three_subringZ23 :
    Ideal.span {(2 : subringZ23)} ≠ Ideal.span {(3 : subringZ23)} := by
  intro h
  have h3 : (3 : subringZ23) ∈ Ideal.span {(2 : subringZ23)} := h ▸ Ideal.subset_span rfl
  have hdvd := (mem_span_prime_subringZ23_iff Nat.prime_two (by decide)
    (a := 3) (b := 1) (by decide) (by simp)).mp h3
  omega

private lemma coprime_six_of_not_dvd {n : ℕ} (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    Nat.Coprime n 6 := by
  change Nat.gcd n 6 = 1
  set d := Nat.gcd n 6
  have hd_n : d ∣ n := Nat.gcd_dvd_left n 6
  have hd_6 : d ∣ 6 := Nat.gcd_dvd_right n 6
  have hd_le : d ≤ 6 := Nat.le_of_dvd (by decide) hd_6
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_6 (by decide)
  interval_cases d
  · rfl
  · exact False.elim (h2 hd_n)
  · exact False.elim (h3 hd_n)
  · norm_num at hd_6
  · norm_num at hd_6
  · exact False.elim (h2 (dvd_trans (by decide : 2 ∣ 6) hd_n))

private lemma eq_span_two_or_span_three_of_isMaximal_subringZ23
    {M : Ideal subringZ23} (hM : M.IsMaximal) :
    M = Ideal.span {(2 : subringZ23)} ∨ M = Ideal.span {(3 : subringZ23)} := by
  by_cases h2 : (2 : subringZ23) ∈ M
  · exact Or.inl (isMaximal_span_two_subringZ23.eq_of_le hM.ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2))).symm
  · refine Or.inr ?_
    by_cases h3 : (3 : subringZ23) ∈ M
    · exact (isMaximal_span_three_subringZ23.eq_of_le hM.ne_top
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h3))).symm
    · exfalso
      have hnot_mem_nat : ∀ n : ℕ, 0 < n → (n : subringZ23) ∉ M := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hpos hnM
          by_cases h2n : 2 ∣ n
          · obtain ⟨m, rfl⟩ := h2n
            have hmul : (2 : subringZ23) * (m : subringZ23) ∈ M := by
              simpa [Nat.cast_mul] using hnM
            exact ih m (by omega) (by omega) ((hM.isPrime.mem_or_mem hmul).resolve_left h2)
          · by_cases h3n : 3 ∣ n
            · obtain ⟨m, rfl⟩ := h3n
              have hmul : (3 : subringZ23) * (m : subringZ23) ∈ M := by
                simpa [Nat.cast_mul] using hnM
              exact ih m (by omega) (by omega) ((hM.isPrime.mem_or_mem hmul).resolve_left h3)
            · exact hM.ne_top (M.eq_top_of_isUnit_mem hnM
                (isUnit_natCast_subringZ23 (coprime_six_of_not_dvd h2n h3n)))
      have hM_ne_bot : M ≠ ⊥ := by
        intro hbot
        have hbot_eq : (⊥ : Ideal subringZ23) = Ideal.span {(2 : subringZ23)} :=
          (hbot ▸ hM).eq_of_le isMaximal_span_two_subringZ23.ne_top bot_le
        have h2mem : (2 : subringZ23) ∈ (⊥ : Ideal subringZ23) := by
          rw [hbot_eq]
          exact Ideal.subset_span rfl
        have h2real : (2 : ℝ) = 0 := congrArg Subtype.val (Ideal.mem_bot.mp h2mem)
        norm_num at h2real
      obtain ⟨y, hyM, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne_bot
      obtain ⟨a, b, hb, hyb⟩ := exists_mul_natCast_eq_intCast y
      have haM : (a : subringZ23) ∈ M := hyb ▸ M.mul_mem_right _ hyM
      have ha0 : a ≠ 0 := by
        intro ha_eq
        rw [ha_eq, Int.cast_zero] at hyb
        obtain ⟨u, hu⟩ := isUnit_natCast_subringZ23 hb
        rw [← hu] at hyb
        exact hy0 ((Units.mul_left_eq_zero u).mp hyb)
      have hnatM : (a.natAbs : subringZ23) ∈ M := by
        rcases Int.natAbs_eq a with hpos | hneg
        · have ha_eq : (a : subringZ23) = (a.natAbs : subringZ23) := by
            conv_lhs => rw [hpos]
            rw [Int.cast_natCast]
          rwa [← ha_eq]
        · have ha_eq : (a : subringZ23) = -(a.natAbs : subringZ23) := by
            conv_lhs => rw [hneg]
            rw [Int.cast_neg, Int.cast_natCast]
          have hnegM : -(a : subringZ23) ∈ M := M.neg_mem haM
          rwa [ha_eq, neg_neg] at hnegM
      exact hnot_mem_nat a.natAbs (Int.natAbs_pos.mpr ha0) hnatM

private noncomputable def maximalSpectrumSubringZ23HomeomorphBool :
    MaximalSpectrum subringZ23 ≃ₜ Bool := by
  classical
  let m₂ : MaximalSpectrum subringZ23 :=
    ⟨Ideal.span {(2 : subringZ23)}, isMaximal_span_two_subringZ23⟩
  let m₃ : MaximalSpectrum subringZ23 :=
    ⟨Ideal.span {(3 : subringZ23)}, isMaximal_span_three_subringZ23⟩
  have hm_ne : m₂ ≠ m₃ := fun h ↦
    span_two_ne_span_three_subringZ23 (congrArg MaximalSpectrum.asIdeal h)
  have hm_exhaust : ∀ m : MaximalSpectrum subringZ23, m = m₂ ∨ m = m₃ := fun m ↦
    (eq_span_two_or_span_three_of_isMaximal_subringZ23 m.isMaximal).imp
      MaximalSpectrum.ext MaximalSpectrum.ext
  let f : Bool → MaximalSpectrum subringZ23 := fun b ↦ cond b m₂ m₃
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, fun m ↦ ?_⟩
    · intro b₁ b₂ h
      cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (hm_ne h.symm)
      · exact False.elim (hm_ne h)
      · rfl
    · rcases hm_exhaust m with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  let e : Bool ≃ MaximalSpectrum subringZ23 := Equiv.ofBijective f hf_bij
  have _ : T1Space (MaximalSpectrum subringZ23) := t1Space_maximalSpectrum subringZ23
  have _ : Finite (MaximalSpectrum subringZ23) := Finite.of_equiv Bool e
  exact
    { toFun := e.symm
      invFun := e
      left_inv := e.right_inv
      right_inv := e.left_inv
      continuous_toFun := continuous_iff_isClosed.mpr fun U _ ↦ (Set.toFinite _).isClosed
      continuous_invFun := continuous_of_discreteTopology }

private noncomputable def maximalSpectrumProdHomeomorph (A B : Type*) [CommRing A] [CommRing B] :
    MaximalSpectrum (A × B) ≃ₜ MaximalSpectrum A ⊕ MaximalSpectrum B := by
  let fst : A × B →+* A := RingHom.fst A B
  let snd : A × B →+* B := RingHom.snd A B
  have hfst : Function.Surjective fst := fun a ↦ ⟨(a, 0), rfl⟩
  have hsnd : Function.Surjective snd := fun b ↦ ⟨(0, b), rfl⟩
  let _ : fst.IsMaximalContracting := .of_surjective hfst
  let _ : snd.IsMaximalContracting := .of_surjective hsnd
  let f₁ : C(MaximalSpectrum A, MaximalSpectrum (A × B)) := MaximalSpectrum.comap fst
  let f₂ : C(MaximalSpectrum B, MaximalSpectrum (A × B)) := MaximalSpectrum.comap snd
  have hf₁ : Topology.IsClosedEmbedding f₁ :=
    MaximalSpectrum.isClosedEmbedding_comap_of_surjective hfst
  have hf₂ : Topology.IsClosedEmbedding f₂ :=
    MaximalSpectrum.isClosedEmbedding_comap_of_surjective hsnd
  let g : MaximalSpectrum A ⊕ MaximalSpectrum B → MaximalSpectrum (A × B) := Sum.elim f₁ f₂
  have hg_cont : Continuous g := continuous_sum_dom.mpr ⟨f₁.continuous, f₂.continuous⟩
  have hg_inj : Function.Injective g := by
    rintro (m₁ | m₂) (n₁ | n₂) h
    · exact congrArg Sum.inl (hf₁.injective h)
    · exfalso
      have h' : f₁ m₁ = f₂ n₂ := h
      have h01 : ((0 : A), (1 : B)) ∈ (f₁ m₁).asIdeal := m₁.asIdeal.zero_mem
      rw [h'] at h01
      exact n₂.isMaximal.ne_top (n₂.asIdeal.eq_top_of_isUnit_mem h01 isUnit_one)
    · exfalso
      have h' : f₁ n₁ = f₂ m₂ := h.symm
      have h01 : ((0 : A), (1 : B)) ∈ (f₁ n₁).asIdeal := n₁.asIdeal.zero_mem
      rw [h'] at h01
      exact m₂.isMaximal.ne_top (m₂.asIdeal.eq_top_of_isUnit_mem h01 isUnit_one)
    · exact congrArg Sum.inr (hf₂.injective h)
  have hg_surj : Function.Surjective g := by
    intro M
    have hprod : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) ∈ M.asIdeal := by
      have h0 : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) = 0 := by ext <;> simp
      rw [h0]; exact M.asIdeal.zero_mem
    rcases M.isMaximal.isPrime.mem_or_mem hprod with h10 | h01
    · have hmem : M ∈ Set.range f₂ := by
        rw [MaximalSpectrum.range_comap_of_surjective hsnd, MaximalSpectrum.mem_zeroLocus]
        rintro ⟨a, b⟩ hab
        have hb0 : b = 0 := hab
        have heq : (a, b) = (a, 0) * ((1 : A), (0 : B)) := by ext <;> simp [hb0]
        rw [heq]; exact M.asIdeal.mul_mem_left _ h10
      obtain ⟨m₂, rfl⟩ := hmem
      exact ⟨Sum.inr m₂, rfl⟩
    · have hmem : M ∈ Set.range f₁ := by
        rw [MaximalSpectrum.range_comap_of_surjective hfst, MaximalSpectrum.mem_zeroLocus]
        rintro ⟨a, b⟩ hab
        have ha0 : a = 0 := hab
        have heq : (a, b) = (0, b) * ((0 : A), (1 : B)) := by ext <;> simp [ha0]
        rw [heq]; exact M.asIdeal.mul_mem_left _ h01
      obtain ⟨m₁, rfl⟩ := hmem
      exact ⟨Sum.inl m₁, rfl⟩
  let e : MaximalSpectrum A ⊕ MaximalSpectrum B ≃ MaximalSpectrum (A × B) :=
    Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  have hg_closed : IsClosedMap g := by
    intro C hC
    have himg : g '' C = f₁ '' (Sum.inl ⁻¹' C) ∪ f₂ '' (Sum.inr ⁻¹' C) := by
      ext M
      simp only [Set.mem_image, Set.mem_union, Set.mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨x | y, hx, rfl⟩
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨y, hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨Sum.inl x, hx, rfl⟩
        · exact ⟨Sum.inr y, hy, rfl⟩
    rw [himg]
    exact (hf₁.isClosedMap _ (hC.preimage continuous_inl)).union
      (hf₂.isClosedMap _ (hC.preimage continuous_inr))
  exact
    { toFun := e.symm
      invFun := e
      left_inv := e.right_inv
      right_inv := e.left_inv
      continuous_toFun := continuous_iff_isClosed.mpr fun C hC ↦ by
        have hpre : e.symm ⁻¹' C = g '' C := by
          ext M
          simp only [Set.mem_preimage, Set.mem_image]
          refine ⟨fun h ↦ ⟨e.symm M, h, e.apply_symm_apply M⟩, ?_⟩
          rintro ⟨x, hx, rfl⟩
          change e.symm (e x) ∈ C
          rwa [e.symm_apply_apply]
        rw [hpre]
        exact hg_closed C hC
      continuous_invFun := hg_cont }

/-- The $\chi$-ring $\{f \in \mathcal{M}(\mathbb{N}, \mathcal{P}(\mathbb{N})) \mid
f(0) \in \mathbb{Z}_{(2)} \cap \mathbb{Z}_{(3)}\}$ on $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$. -/
def nonGelfandHomeomorphSubring : Subring (MeasurableFun ℕ) where
  carrier := {f : MeasurableFun ℕ | f 0 ∈ subringZ23}
  mul_mem' hf hg := subringZ23.mul_mem hf hg
  one_mem' := subringZ23.one_mem
  add_mem' hf hg := subringZ23.add_mem hf hg
  zero_mem' := subringZ23.zero_mem
  neg_mem' hf := subringZ23.neg_mem hf

/-- Definitional characterization of `nonGelfandHomeomorphSubring`. -/
theorem nonGelfandHomeomorphSubring_def :
    (nonGelfandHomeomorphSubring : Set (MeasurableFun ℕ)) =
      {f : MeasurableFun ℕ | f 0 ∈ subringZ23} := rfl

@[simp, grind =] theorem mem_nonGelfandHomeomorphSubring_iff {f : MeasurableFun ℕ} :
    f ∈ nonGelfandHomeomorphSubring ↔ f 0 ∈ subringZ23 := Iff.rfl

instance instIsChiRingNonGelfandHomeomorphSubring : IsChiRing nonGelfandHomeomorphSubring where
  chi_mem E hE := by
    rw [mem_nonGelfandHomeomorphSubring_iff]
    by_cases h0 : (0 : ℕ) ∈ E
    · rw [chi_apply_of_mem hE h0]; exact subringZ23.one_mem
    · rw [chi_apply_of_notMem hE h0]; exact subringZ23.zero_mem

private def nonGelfandHomeomorphSubringEquivProd :
    nonGelfandHomeomorphSubring ≃+* subringZ23 × MeasurableFun ℕ where
  toFun f := (⟨f.1 0, f.2⟩, ⟨fun n ↦ f.1 (n + 1), Measurable.of_discrete⟩)
  invFun p :=
    ⟨⟨fun n ↦ Nat.casesOn n p.1.1 (fun k ↦ p.2 k), Measurable.of_discrete⟩,
      mem_nonGelfandHomeomorphSubring_iff.mpr p.1.2⟩
  left_inv f := by ext n; cases n <;> rfl
  right_inv _ := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl

private def measurableFunNatEquivProd :
    MeasurableFun ℕ ≃+* ℝ × MeasurableFun ℕ where
  toFun f := (f 0, ⟨fun n ↦ f (n + 1), Measurable.of_discrete⟩)
  invFun p := ⟨fun n ↦ Nat.casesOn n p.1 (fun k ↦ p.2 k), Measurable.of_discrete⟩
  left_inv f := by ext n; cases n <;> rfl
  right_inv _ := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl

/-- The $\chi$-ring `nonGelfandHomeomorphSubring` on $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ is not
a Gelfand ring. -/
theorem not_isGelfandRing_nonGelfandHomeomorphSubring :
    ¬ Ring.IsGelfandRing nonGelfandHomeomorphSubring := by
  intro hG
  let φ : nonGelfandHomeomorphSubring →+* subringZ23 :=
    (RingHom.fst subringZ23 (MeasurableFun ℕ)).comp nonGelfandHomeomorphSubringEquivProd.toRingHom
  have hsurj : Function.Surjective φ := fun r ↦
    ⟨nonGelfandHomeomorphSubringEquivProd.symm (r, 0), rfl⟩
  let P : Ideal nonGelfandHomeomorphSubring := (⊥ : Ideal subringZ23).comap φ
  let M₂ : Ideal nonGelfandHomeomorphSubring := (Ideal.span {(2 : subringZ23)}).comap φ
  let M₃ : Ideal nonGelfandHomeomorphSubring := (Ideal.span {(3 : subringZ23)}).comap φ
  have hP : P.IsPrime := Ideal.IsPrime.comap φ (hK := isPrime_bot_of_isDomain)
  have _ : (Ideal.span {(2 : subringZ23)}).IsMaximal := isMaximal_span_two_subringZ23
  have _ : (Ideal.span {(3 : subringZ23)}).IsMaximal := isMaximal_span_three_subringZ23
  have hM₂ : M₂.IsMaximal := Ideal.comap_isMaximal_of_surjective φ hsurj
  have hM₃ : M₃.IsMaximal := Ideal.comap_isMaximal_of_surjective φ hsurj
  have heq : M₂ = M₃ :=
    hG.unique_maximal_of_isPrime hP hM₂ hM₃ (Ideal.comap_mono bot_le) (Ideal.comap_mono bot_le)
  exact span_two_ne_span_three_subringZ23 (Ideal.comap_injective_of_surjective φ hsurj heq)

private def maximalSpectrumRealHomeomorphUnit : MaximalSpectrum ℝ ≃ₜ Unit where
  toFun _ := ()
  invFun _ := ⟨⊥, Ideal.bot_isMaximal⟩
  left_inv m := MaximalSpectrum.ext <| by
    rcases Ideal.eq_bot_or_top m.asIdeal with hbot | htop
    · exact hbot.symm
    · exact False.elim (m.isMaximal.ne_top htop)
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

private def unitSumUnitHomeomorphBool : Unit ⊕ Unit ≃ₜ Bool where
  toFun
    | .inl () => true
    | .inr () => false
  invFun b := cond b (.inl ()) (.inr ())
  left_inv
    | .inl () => rfl
    | .inr () => rfl
  right_inv b := by cases b <;> rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

end CounterexampleHomeomorphNotGelfand
end Papers.arxiv_2408_00505
end

public section
namespace Papers.arxiv_2408_00505
section CounterexampleHomeomorphNotGelfand

/-- Explicit homeomorphism `MaximalSpectrum nonGelfandHomeomorphSubring ≃ₜ MeasurableUltrafilter ℕ`
witnessing that $(3) \Rightarrow (1)$ fails without finiteness. -/
noncomputable def maximalSpectrumHomeomorphNonGelfandHomeomorphSubring :
    MaximalSpectrum nonGelfandHomeomorphSubring ≃ₜ MeasurableUltrafilter ℕ :=
  let h₁ : MaximalSpectrum nonGelfandHomeomorphSubring ≃ₜ
      MaximalSpectrum subringZ23 ⊕ MaximalSpectrum (MeasurableFun ℕ) :=
    (MaximalSpectrum.homeomorphOfRingEquiv nonGelfandHomeomorphSubringEquivProd).trans
      (maximalSpectrumProdHomeomorph subringZ23 (MeasurableFun ℕ))
  let hStep : MaximalSpectrum (MeasurableFun ℕ) ≃ₜ
      Unit ⊕ MaximalSpectrum (MeasurableFun ℕ) :=
    (MaximalSpectrum.homeomorphOfRingEquiv measurableFunNatEquivProd).trans <|
      (maximalSpectrumProdHomeomorph ℝ (MeasurableFun ℕ)).trans <|
        maximalSpectrumRealHomeomorphUnit.sumCongr (Homeomorph.refl _)
  let hTwoSteps : MaximalSpectrum (MeasurableFun ℕ) ≃ₜ
      Bool ⊕ MaximalSpectrum (MeasurableFun ℕ) :=
    hStep.trans <|
      ((Homeomorph.refl Unit).sumCongr hStep).trans <|
        (Homeomorph.sumAssoc Unit Unit (MaximalSpectrum (MeasurableFun ℕ))).symm.trans <|
          unitSumUnitHomeomorphBool.sumCongr (Homeomorph.refl _)
  let hSubring : MaximalSpectrum nonGelfandHomeomorphSubring ≃ₜ
      MaximalSpectrum (MeasurableFun ℕ) :=
    h₁.trans <|
      (maximalSpectrumSubringZ23HomeomorphBool.sumCongr (Homeomorph.refl _)).trans hTwoSteps.symm
  let hTop : MaximalSpectrum (MeasurableFun ℕ) ≃ₜ MeasurableUltrafilter ℕ :=
    (MaximalSpectrum.homeomorphOfRingEquiv (Subring.topEquiv (R := MeasurableFun ℕ))).symm.trans
      (zMapHomeomorph (⊤ : Subring (MeasurableFun ℕ)))
  hSubring.trans hTop

end CounterexampleHomeomorphNotGelfand
end Papers.arxiv_2408_00505
end

@[expose] public section
namespace Papers.arxiv_2408_00505
section CounterexampleHomeomorphNotGelfand

/-- `MaximalSpectrum nonGelfandHomeomorphSubring` is homeomorphic to `MeasurableUltrafilter ℕ`. -/
theorem nonempty_maximalSpectrum_homeomorph_nonGelfandHomeomorphSubring :
    Nonempty (MaximalSpectrum nonGelfandHomeomorphSubring ≃ₜ MeasurableUltrafilter ℕ) :=
  ⟨maximalSpectrumHomeomorphNonGelfandHomeomorphSubring⟩

/-- There exists a nonempty measurable space $(X, \mathcal{A})$ and a $\chi$-ring $S$ on $X$ whose
structure space $\mathcal{M}_S$ is homeomorphic to $\mathcal{U}_X$, yet $S$ is not a Gelfand
ring. -/
theorem exists_chiRing_maximalSpectrum_homeomorph_not_isGelfandRing :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nonempty X)
      (S : Subring (MeasurableFun X)) (_ : IsChiRing S),
      Nonempty (MaximalSpectrum S ≃ₜ MeasurableUltrafilter X) ∧ ¬ Ring.IsGelfandRing S :=
  ⟨ℕ, inferInstance, inferInstance, nonGelfandHomeomorphSubring, inferInstance,
    nonempty_maximalSpectrum_homeomorph_nonGelfandHomeomorphSubring,
    not_isGelfandRing_nonGelfandHomeomorphSubring⟩

end CounterexampleHomeomorphNotGelfand

/-! ### 6. Intermediate-Ring Structure Spaces, $\tau_\chi$ Homeomorphisms, and Coincidence -/

section CorollariesAndCoincidence

variable {X : Type*} [MeasurableSpace X]

/-- The structure space `MaximalSpectrum S` of every intermediate ring `S` of measurable functions
is homeomorphic to `MeasurableUltrafilter X` via `zMap S`. -/
noncomputable def maximalSpectrumHomeomorphOfIntermediate (S : Subring (MeasurableFun X))
    [IsIntermediateMeasurableRing S] : MaximalSpectrum S ≃ₜ MeasurableUltrafilter X :=
  zMapHomeomorph S

/-- Definitional unfolding of `maximalSpectrumHomeomorphOfIntermediate`. -/
theorem maximalSpectrumHomeomorphOfIntermediate_def (S : Subring (MeasurableFun X))
    [IsIntermediateMeasurableRing S] :
    maximalSpectrumHomeomorphOfIntermediate S = zMapHomeomorph S := rfl

@[simp, grind =] theorem maximalSpectrumHomeomorphOfIntermediate_apply
    (S : Subring (MeasurableFun X)) [IsIntermediateMeasurableRing S] (M : MaximalSpectrum S) :
    maximalSpectrumHomeomorphOfIntermediate S M = zMap S M := rfl

/-- A $\chi$-ring `S` is a Gelfand ring if and only if
$\mathcal{Z}_S^\chi : (\mathcal{M}_S, \tau_\chi) \to (\mathcal{U}_X, \tau)$ is a homeomorphism. -/
theorem isGelfandRing_iff_isHomeomorph_zMapChi (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Ring.IsGelfandRing S ↔ IsHomeomorph (zMapChi S) := by
  refine ⟨fun hG ↦ ?_, fun hh ↦ ?_⟩
  · have hinj : Function.Injective (zMapChi S) := fun M₁ M₂ h ↦
      ChiMaximalSpectrum.ext (((zMap_injective_iff_isGelfandRing S).mpr hG) h)
    let e : ChiMaximalSpectrum S ≃ MeasurableUltrafilter X :=
      Equiv.ofBijective (zMapChi S) ⟨hinj, zMapChi_surjective S⟩
    exact ((continuous_zMapChi S).homeoOfEquivCompactToT2 (f := e)).isHomeomorph
  · refine (zMap_injective_iff_isGelfandRing S).mp fun M₁ M₂ h ↦ ?_
    have heq : toChiMaximalSpectrum S M₁ = toChiMaximalSpectrum S M₂ := hh.bijective.1 h
    exact congrArg ChiMaximalSpectrum.toMaximalSpectrum heq

/-- Bundled homeomorphism $(\mathcal{M}_S, \tau_\chi) \simeq_{\mathrm{top}} (\mathcal{U}_X, \tau)$
for a Gelfand $\chi$-ring `S`. -/
noncomputable def zMapChiHomeomorph (S : Subring (MeasurableFun X)) [IsChiRing S]
    [Ring.IsGelfandRing S] : ChiMaximalSpectrum S ≃ₜ MeasurableUltrafilter X :=
  (continuous_zMapChi S).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (zMapChi S)
      ⟨fun _ _ h ↦ ChiMaximalSpectrum.ext
        (((zMap_injective_iff_isGelfandRing S).mpr inferInstance) h), zMapChi_surjective S⟩)

@[simp, grind =] theorem zMapChiHomeomorph_apply (S : Subring (MeasurableFun X)) [IsChiRing S]
    [Ring.IsGelfandRing S] (M : ChiMaximalSpectrum S) :
    zMapChiHomeomorph S M = zMapChi S M := rfl

/-- When a $\chi$-ring `S` is a Gelfand ring, the characteristic topology `chiTopology S` coincides
with the hull-kernel topology on `MaximalSpectrum S`. -/
theorem chiTopology_eq_zariski_of_isGelfandRing (S : Subring (MeasurableFun X)) [IsChiRing S]
    [Ring.IsGelfandRing S] :
    chiTopology S = (inferInstance : TopologicalSpace (MaximalSpectrum S)) := by
  rw [chiTopology_eq_induced_zMap S]
  exact (zMapHomeomorph S).isInducing.eq_induced.symm

/-- Canonical homeomorphism $(\mathcal{M}_S, \tau_S) \simeq_{\mathrm{top}} (\mathcal{M}_S,
\tau_\chi)$ when `S` is a Gelfand $\chi$-ring. -/
def chiMaximalSpectrumHomeomorph (S : Subring (MeasurableFun X)) [IsChiRing S]
    [Ring.IsGelfandRing S] : MaximalSpectrum S ≃ₜ ChiMaximalSpectrum S where
  toFun := toChiMaximalSpectrum S
  invFun := ChiMaximalSpectrum.toMaximalSpectrum
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toChiMaximalSpectrum S
  continuous_invFun := by
    rw [continuous_iff_le_induced]
    change TopologicalSpace.induced ChiMaximalSpectrum.toMaximalSpectrum (chiTopology S) ≤
      TopologicalSpace.induced ChiMaximalSpectrum.toMaximalSpectrum
        (inferInstance : TopologicalSpace (MaximalSpectrum S))
    rw [chiTopology_eq_zariski_of_isGelfandRing S]

@[simp, grind =] theorem chiMaximalSpectrumHomeomorph_apply
    (S : Subring (MeasurableFun X)) [IsChiRing S] [Ring.IsGelfandRing S]
    (M : MaximalSpectrum S) :
    chiMaximalSpectrumHomeomorph S M = toChiMaximalSpectrum S M := rfl

@[simp, grind =] theorem chiMaximalSpectrumHomeomorph_symm_apply
    (S : Subring (MeasurableFun X)) [IsChiRing S] [Ring.IsGelfandRing S]
    (M : ChiMaximalSpectrum S) :
    (chiMaximalSpectrumHomeomorph S).symm M = M.toMaximalSpectrum := rfl

/-- Canonical homeomorphism $(\mathcal{M}_S, \tau_S) \simeq_{\mathrm{top}} (\mathcal{M}_S / {\sim},
\tau_q)$ when `S` is a Gelfand $\chi$-ring. -/
noncomputable def maximalSpectrumHomeomorphQuot (S : Subring (MeasurableFun X)) [IsChiRing S]
    [Ring.IsGelfandRing S] : MaximalSpectrum S ≃ₜ MaximalSpectrumQuot S :=
  (zMapHomeomorph S).trans (zMapQuotHomeomorph S).symm

@[simp, grind =] theorem maximalSpectrumHomeomorphQuot_apply
    (S : Subring (MeasurableFun X)) [IsChiRing S] [Ring.IsGelfandRing S]
    (M : MaximalSpectrum S) :
    maximalSpectrumHomeomorphQuot S M = zQuotMk S M := by
  apply (zMapQuotHomeomorph S).injective
  simp [maximalSpectrumHomeomorphQuot]

end CorollariesAndCoincidence

end Papers.arxiv_2408_00505
