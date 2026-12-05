module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Borisov, "Locally Integer Polynomial Functions", arXiv:2401.17955,
https://arxiv.org/abs/2401.17955v1. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2401_17955/README.md. -/

public import Papers.arxiv_2401_17955.SheafPresheaf
public import PaperLib.Topology.Instances.ArithmeticTopology
public import Mathlib.Topology.Connected.LocallyConnected

import PaperLib.Data.Int.ChineseRemainder
import Mathlib.Data.Nat.ModEq

/-!
# Locally Integer Polynomial Functions: Kirch Topology and Arithmetic Progressions

This module formalizes Section 5 of Alexander Borisov, *Locally Integer Polynomial Functions*
(`arXiv:2401.17955`, lines 484–522): the Kirch topology on `pnatSet` (induced from `KirchSpace`),
its Hausdorff, connectedness, local connectedness, basic-open connectedness, and prime-density
properties, Lemmas 8–9 on arithmetic progressions, and Corollary 6 on LIP gluing over unions of
two intersecting progressions. Following Borisov's Section 5 convention (lines 486–520, where
`ℕ+` is needed for Hausdorffness and line 500 positivity, and Corollary 6 assumes infinite
progressions), `KirchSpace`/`pnatSet` model `ℤ_{> 0}`, while Lemmas 8–9 and Corollary 6 cover
both `PNat.arithProg` and `0`-based `natAP` (`0 < d₁, d₂`).

## Main declarations

* `Papers.arxiv_2401_17955.pnatSet`, `Papers.arxiv_2401_17955.pnatEquivKirch`,
  `Papers.arxiv_2401_17955.kirchTopologyPNat`,
  `Papers.arxiv_2401_17955.pnatEquivKirchHomeo`: positive integers with the Kirch topology.
* `Papers.arxiv_2401_17955.isTopologicalBasis_kirchTopologyPNat`,
  `Papers.arxiv_2401_17955.hasInfiniteNonemptyOpens_kirchTopologyPNat`,
  `Papers.arxiv_2401_17955.t2Space_kirchTopologyPNat`,
  `Papers.arxiv_2401_17955.connectedSpace_kirchTopologyPNat`,
  `Papers.arxiv_2401_17955.locallyConnectedSpace_kirchTopologyPNat`,
  `Papers.arxiv_2401_17955.isConnected_kirchTopologyPNat_arithProg`,
  `Papers.arxiv_2401_17955.dense_primes_kirchTopologyPNat`: Kirch space properties.
* `Papers.arxiv_2401_17955.pnat_arithProg_inter_nonempty_iff`,
  `Papers.arxiv_2401_17955.pnat_arithProg_inter_eq`, `Papers.arxiv_2401_17955.natAP`,
  `Papers.arxiv_2401_17955.natAP_inter_nonempty_iff`,
  `Papers.arxiv_2401_17955.natAP_inter_eq`: Lemma 8 (`ℕ+` and `ℕ`).
* `Papers.arxiv_2401_17955.pnat_arithProg_inter_inter_arithProg_infinite`,
  `Papers.arxiv_2401_17955.pnat_arithProg_inter_inter_progression_infinite`,
  `Papers.arxiv_2401_17955.natAP_inter_inter_progression_infinite`,
  `Papers.arxiv_2401_17955.natAP_inter_inter_int_progression_infinite`: Lemma 9 (`ℕ+` and `ℕ`).
* `Papers.arxiv_2401_17955.isLIP_union_pnat_arithProg_iff`,
  `Papers.arxiv_2401_17955.isLIP_union_natAP_iff`: Corollary 6.

## Source correspondence

Section 5 of `main.tex` (lines 484–522):
* Definition 11 (lines 486–487) -> `pnatSet`, `pnatEquivKirch`, `kirchTopologyPNat`,
  `pnatEquivKirchHomeo`, `isTopologicalBasis_kirchTopologyPNat`.
* Kirch properties (line 493) -> `hasInfiniteNonemptyOpens_kirchTopologyPNat`,
  `t2Space_kirchTopologyPNat`, `connectedSpace_kirchTopologyPNat`,
  `isConnected_kirchSpace_arithProg`, `isConnected_kirchTopologyPNat_arithProg`,
  `locallyConnectedSpace_kirchSpace`, `locallyConnectedSpace_kirchTopologyPNat`,
  `dense_primes_kirchTopologyPNat`.
* Lemma 8 (lines 497–505) -> `pnat_arithProg_inter_nonempty_iff`, `pnat_arithProg_inter_eq`,
  `natAP`, `natAP_inter_nonempty_iff`, `natAP_inter_eq`.
* Lemma 9 (lines 509–513) -> `pnat_arithProg_inter_inter_arithProg_infinite`,
  `pnat_arithProg_inter_inter_progression_infinite`, `natAP_inter_inter_progression_infinite`,
  `natAP_inter_inter_int_progression_infinite`.
* Corollary 6 (lines 516–520) -> `isLIP_union_pnat_arithProg_iff`, `isLIP_union_natAP_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_17955

/-! ### Kirch topology on positive integers (Definition 11 and basic properties) -/

/-- The subset of positive integers inside `ℤ`, corresponding to `ℕ+`. -/
def pnatSet : Set ℤ := Set.range (fun n : ℕ+ ↦ ((n : ℕ) : ℤ))

/-- Definitional unfolding of `pnatSet`. -/
theorem pnatSet_def : pnatSet = Set.range (fun n : ℕ+ ↦ ((n : ℕ) : ℤ)) := by rfl

/-- Membership in `pnatSet` characterizes strictly positive integers. -/
@[simp, grind =]
theorem mem_pnatSet_iff {z : ℤ} : z ∈ pnatSet ↔ 0 < z :=
  ⟨fun ⟨n, hn⟩ ↦ hn ▸ Int.natCast_pos.mpr n.pos,
    fun hz ↦ ⟨⟨z.toNat, Int.lt_toNat.mpr hz⟩, Int.toNat_of_nonneg hz.le⟩⟩

/-- Canonical bijection between `pnatSet` and `KirchSpace`. -/
def pnatEquivKirch : pnatSet ≃ KirchSpace where
  toFun x := KirchSpace.ofNat x.1.toNat (Int.lt_toNat.mpr (mem_pnatSet_iff.mp x.2))
  invFun k := ⟨(k.natVal : ℤ), mem_pnatSet_iff.mpr (Int.natCast_pos.mpr k.natVal_pos)⟩
  left_inv x := Subtype.ext (Int.toNat_of_nonneg (mem_pnatSet_iff.mp x.2).le)
  right_inv k := KirchSpace.ext (PNat.eq (Int.toNat_natCast k.natVal))

/-- Definitional unfolding of `pnatEquivKirch`. -/
theorem pnatEquivKirch_def (x : pnatSet) :
    pnatEquivKirch x =
      KirchSpace.ofNat x.1.toNat (Int.lt_toNat.mpr (mem_pnatSet_iff.mp x.2)) := by rfl

/-- The natural-number value of `pnatEquivKirch x` equals `x.1.toNat`. -/
@[simp, grind =]
theorem coe_pnatEquivKirch_natVal (x : pnatSet) : (pnatEquivKirch x).natVal = x.1.toNat := by rfl

/-- The underlying `ℕ+` value of `pnatEquivKirch x` equals `x.1.toNat`. -/
@[simp, grind =]
theorem coe_pnatEquivKirch_val (x : pnatSet) : ((pnatEquivKirch x).val : ℕ) = x.1.toNat := by rfl

/-- Characterization of `pnatEquivKirch.symm`. -/
@[simp, grind =]
theorem pnatEquivKirch_symm_apply (k : KirchSpace) :
    pnatEquivKirch.symm k =
      ⟨(k.natVal : ℤ), mem_pnatSet_iff.mpr (Int.natCast_pos.mpr k.natVal_pos)⟩ := by rfl

/-- The integer value of `pnatEquivKirch.symm k` is `(k.natVal : ℤ)`. -/
theorem coe_pnatEquivKirch_symm_val (k : KirchSpace) :
    ((pnatEquivKirch.symm k : pnatSet) : ℤ) = (k.natVal : ℤ) := by rfl

/-- The Kirch topology on `pnatSet`, induced along `pnatEquivKirch` from `KirchSpace`. -/
@[instance_reducible]
def kirchTopologyPNat : TopologicalSpace pnatSet :=
  TopologicalSpace.induced pnatEquivKirch inferInstance

/-- Definitional unfolding of `kirchTopologyPNat`. -/
theorem kirchTopologyPNat_def :
    kirchTopologyPNat = TopologicalSpace.induced pnatEquivKirch inferInstance := by rfl

/-- Canonical homeomorphism between `(pnatSet, kirchTopologyPNat)` and `KirchSpace`. -/
def pnatEquivKirchHomeo : @Homeomorph pnatSet KirchSpace kirchTopologyPNat inferInstance :=
  let _ : TopologicalSpace pnatSet := kirchTopologyPNat
  pnatEquivKirch.toHomeomorphOfIsInducing (Topology.IsInducing.induced pnatEquivKirch)

/-- Definitional unfolding of `pnatEquivKirchHomeo`. -/
theorem pnatEquivKirchHomeo_def :
    (pnatEquivKirchHomeo : pnatSet ≃ KirchSpace) = pnatEquivKirch := by rfl

/-- Evaluating `pnatEquivKirchHomeo` agrees with `pnatEquivKirch`. -/
@[simp, grind =]
theorem pnatEquivKirchHomeo_apply (x : pnatSet) :
    pnatEquivKirchHomeo x = pnatEquivKirch x := by rfl

/-- Evaluating `pnatEquivKirchHomeo.symm` agrees with `pnatEquivKirch.symm`. -/
@[simp, grind =]
theorem pnatEquivKirchHomeo_symm_apply (k : KirchSpace) :
    (@Homeomorph.symm pnatSet KirchSpace kirchTopologyPNat inferInstance
      pnatEquivKirchHomeo) k = pnatEquivKirch.symm k := by rfl

/-- Openness in `kirchTopologyPNat` is equivalent to openness of the image in `KirchSpace`. -/
theorem isOpen_kirchTopologyPNat_iff {U : Set pnatSet} :
    kirchTopologyPNat.IsOpen U ↔ IsOpen (pnatEquivKirch '' U) := by
  let _ : TopologicalSpace pnatSet := kirchTopologyPNat
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · simpa [pnatEquivKirchHomeo] using pnatEquivKirchHomeo.isOpen_image.mpr hU
  · rw [← pnatEquivKirch.injective.preimage_image U]
    exact pnatEquivKirchHomeo.continuous.isOpen_preimage _ hU

private lemma pnatEquivKirch_preimage_arithProg (a d : ℕ+) :
    pnatEquivKirch ⁻¹' KirchSpace.arithProg a d =
      {x : pnatSet | ∃ k : ℕ, (x : ℤ) = ((a : ℕ) : ℤ) + ((d : ℕ) : ℤ) * k} := by
  ext x
  simp only [Set.mem_preimage, KirchSpace.mem_arithProg_iff, PNat.mem_arithProg_iff,
    coe_pnatEquivKirch_val, Set.mem_ofPred_eq]
  have hx0 : ((x.1.toNat : ℕ) : ℤ) = (x : ℤ) :=
    Int.toNat_of_nonneg (mem_pnatSet_iff.mp x.2).le
  refine exists_congr fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · exact hx0 ▸
      (by exact_mod_cast hk : ((x.1.toNat : ℕ) : ℤ) = ((a : ℕ) : ℤ) + ((d : ℕ) : ℤ) * k)
  · exact Int.natCast_inj.mp (by rw [hx0]; exact_mod_cast hk)

/-- **Definition 11**: the coprime squarefree-step arithmetic progressions
`{x ∈ pnatSet | ∃ k : ℕ, x = a + d * k}` form a topological basis for `kirchTopologyPNat`. -/
theorem isTopologicalBasis_kirchTopologyPNat :
    @TopologicalSpace.IsTopologicalBasis pnatSet kirchTopologyPNat
      {U : Set pnatSet | ∃ a d : ℕ+, Nat.Coprime (a : ℕ) (d : ℕ) ∧ Squarefree (d : ℕ) ∧
        U = {x : pnatSet | ∃ k : ℕ, (x : ℤ) = ((a : ℕ) : ℤ) + ((d : ℕ) : ℤ) * k}} := by
  let _ : TopologicalSpace pnatSet := kirchTopologyPNat
  have hb := pnatEquivKirchHomeo.isInducing.isTopologicalBasis
    KirchSpace.isTopologicalBasis_kirchBasis
  have himg : (fun s : Set KirchSpace ↦ (pnatEquivKirchHomeo ⁻¹' s)) '' KirchSpace.kirchBasis =
      {U : Set pnatSet | ∃ a d : ℕ+, Nat.Coprime (a : ℕ) (d : ℕ) ∧ Squarefree (d : ℕ) ∧
        U = {x : pnatSet | ∃ k : ℕ, (x : ℤ) = ((a : ℕ) : ℤ) + ((d : ℕ) : ℤ) * k}} := by
    ext U
    simp only [Set.mem_image, KirchSpace.mem_kirchBasis_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨V, ⟨a, d, hcop, hsq, rfl⟩, rfl⟩
      exact ⟨a, d, hcop, hsq, pnatEquivKirch_preimage_arithProg a d⟩
    · rintro ⟨a, d, hcop, hsq, rfl⟩
      exact ⟨KirchSpace.arithProg a d, ⟨a, d, hcop, hsq, rfl⟩,
        pnatEquivKirch_preimage_arithProg a d⟩
  rwa [himg] at hb

/-- Every nonempty open subset of `(pnatSet, kirchTopologyPNat)` is infinite. -/
theorem hasInfiniteNonemptyOpens_kirchTopologyPNat :
    HasInfiniteNonemptyOpens pnatSet kirchTopologyPNat := by
  rw [hasInfiniteNonemptyOpens_iff]
  intro U hU ⟨x, hx⟩
  obtain ⟨b, _, _, hsub⟩ := KirchSpace.exists_squarefree_coprime_arithProg_subset
    (isOpen_kirchTopologyPNat_iff.mp hU) (Set.mem_image_of_mem pnatEquivKirch hx)
  let a : ℕ+ := (pnatEquivKirch x).val
  let φ : ℕ → pnatSet := fun k ↦
    pnatEquivKirch.symm ⟨⟨(a : ℕ) + (b : ℕ) * k, Nat.add_pos_left a.pos _⟩⟩
  have hφ_inj : Function.Injective φ := fun k₁ k₂ hk ↦ by
    have hval := congrArg (fun z : pnatSet ↦ (z : ℤ)) hk
    simp only [φ, coe_pnatEquivKirch_symm_val] at hval
    exact Nat.eq_of_mul_eq_mul_left b.pos (Nat.add_left_cancel (Int.ofNat.inj hval))
  refine (Set.infinite_range_of_injective hφ_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨y, hyU, hy_eq⟩ := hsub (⟨k, rfl⟩ : (⟨⟨(a : ℕ) + (b : ℕ) * k,
    Nat.add_pos_left a.pos _⟩⟩ : KirchSpace) ∈ KirchSpace.arithProg a b)
  exact (pnatEquivKirch.injective
    (hy_eq.trans (pnatEquivKirch.apply_symm_apply _).symm) : y = φ k) ▸ hyU

/-- `(pnatSet, kirchTopologyPNat)` is Hausdorff (`T2Space`). -/
theorem t2Space_kirchTopologyPNat : @T2Space pnatSet kirchTopologyPNat :=
  let _ : TopologicalSpace pnatSet := kirchTopologyPNat
  pnatEquivKirchHomeo.symm.t2Space

/-- `(pnatSet, kirchTopologyPNat)` is connected (`ConnectedSpace`). -/
theorem connectedSpace_kirchTopologyPNat : @ConnectedSpace pnatSet kirchTopologyPNat :=
  let _ : TopologicalSpace pnatSet := kirchTopologyPNat
  pnatEquivKirchHomeo.symm.connectedSpace_iff.mp inferInstance

/-- Every basic open arithmetic progression `KirchSpace.arithProg a b` (`gcd(a, b) = 1`, `b`
squarefree) is connected in `KirchSpace`. -/
theorem isConnected_kirchSpace_arithProg {a b : ℕ+} (hcop : Nat.Coprime (a : ℕ) (b : ℕ))
    (hsq : Squarefree (b : ℕ)) : IsConnected (KirchSpace.arithProg a b) := by
  classical
  refine ⟨KirchSpace.arithProg_nonempty a b, ?_⟩
  intro u v hu hv hsuv ⟨x₁, hx₁s, hx₁u⟩ ⟨x₂, hx₂s, hx₂v⟩
  have hs_open : IsOpen (KirchSpace.arithProg a b) := KirchSpace.isOpen_arithProg hcop hsq
  obtain ⟨b₁, _, _, hb₁_sub⟩ :=
    KirchSpace.exists_squarefree_coprime_arithProg_subset (hs_open.inter hu) ⟨hx₁s, hx₁u⟩
  obtain ⟨b₂, _, _, hb₂_sub⟩ :=
    KirchSpace.exists_squarefree_coprime_arithProg_subset (hs_open.inter hv) ⟨hx₂s, hx₂v⟩
  let S_primes : Finset ℕ :=
    ((b₁ : ℕ).primeFactors ∪ (b₂ : ℕ).primeFactors).filter (fun p ↦ ¬ p ∣ (b : ℕ))
  let Q : ℕ := ∏ p ∈ S_primes, p
  have hp_mem : ∀ p ∈ S_primes, p.Prime := fun p hp ↦ (Finset.mem_union.mp
    (Finset.mem_filter.mp hp).1).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp ↦ (hp_mem p hp).pos
  have hQ_cop : Nat.Coprime (b : ℕ) Q := Nat.Coprime.prod_right fun p hp ↦
    ((hp_mem p hp).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2).symm
  let Qpos : ℕ+ := ⟨Q, hQ_pos⟩
  have hg : ((Nat.gcd (b : ℕ) (Qpos : ℕ) : ℕ) : ℤ) ∣ ((Qpos : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by
    rw [show Nat.gcd (b : ℕ) (Qpos : ℕ) = 1 from hQ_cop.gcd_eq_one]; exact one_dvd _
  obtain ⟨y, hy_ab, ⟨k, hk⟩⟩ := PNat.arithProg_inter_nonempty_of_gcd_dvd hg
  have hxQ : Q ∣ (⟨y⟩ : KirchSpace).natVal :=
    ⟨1 + k, by change (y : ℕ) = Q * (1 + k); have : (y : ℕ) = Q + Q * k := hk; linarith⟩
  have hcl_of : ∀ (x₀ : KirchSpace) (b₀ : ℕ+), x₀ ∈ KirchSpace.arithProg a b →
      (b₀ : ℕ).primeFactors ⊆ (b₁ : ℕ).primeFactors ∪ (b₂ : ℕ).primeFactors →
      (⟨y⟩ : KirchSpace) ∈ closure (KirchSpace.arithProg x₀.val b₀) := by
    intro x₀ b₀ hx₀s hsub_pf
    rw [KirchSpace.mem_closure_arithProg_iff]
    intro p hp hpb₀
    by_cases hpb : p ∣ (b : ℕ)
    · exact Or.inr (((PNat.mem_arithProg_iff_le_and_modEq.mp hy_ab).2.of_dvd hpb).trans
        ((PNat.mem_arithProg_iff_le_and_modEq.mp hx₀s).2.of_dvd hpb).symm)
    · exact Or.inl ((Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
        ⟨hsub_pf (Nat.mem_primeFactors.mpr ⟨hp, hpb₀, b₀.ne_zero⟩), hpb⟩)).trans hxQ)
  rcases hsuv hy_ab with hxu | hxv
  · obtain ⟨z, hz_su, hz_b₂⟩ := mem_closure_iff.mp (hcl_of x₂ b₂ hx₂s Finset.subset_union_right)
      (KirchSpace.arithProg a b ∩ u) (hs_open.inter hu) ⟨hy_ab, hxu⟩
    exact ⟨z, hz_su.1, hz_su.2, (hb₂_sub hz_b₂).2⟩
  · obtain ⟨z, hz_sv, hz_b₁⟩ := mem_closure_iff.mp (hcl_of x₁ b₁ hx₁s Finset.subset_union_left)
      (KirchSpace.arithProg a b ∩ v) (hs_open.inter hv) ⟨hy_ab, hxv⟩
    exact ⟨z, hz_sv.1, (hb₁_sub hz_b₁).2, hz_sv.2⟩

/-- Every basic open arithmetic progression is connected in `(pnatSet, kirchTopologyPNat)`. -/
theorem isConnected_kirchTopologyPNat_arithProg {a d : ℕ+}
    (hcop : Nat.Coprime (a : ℕ) (d : ℕ)) (hsq : Squarefree (d : ℕ)) :
    @IsConnected pnatSet kirchTopologyPNat
      {x : pnatSet | ∃ k : ℕ, (x : ℤ) = ((a : ℕ) : ℤ) + ((d : ℕ) : ℤ) * k} := by
  let _ : TopologicalSpace pnatSet := kirchTopologyPNat
  rw [← pnatEquivKirch_preimage_arithProg a d, show pnatEquivKirch ⁻¹' KirchSpace.arithProg a d =
      pnatEquivKirchHomeo.symm '' KirchSpace.arithProg a d from
    (pnatEquivKirch.image_symm_eq_preimage _).symm]
  exact (isConnected_kirchSpace_arithProg hcop hsq).image _
    pnatEquivKirchHomeo.symm.continuous.continuousOn

/-- `KirchSpace` is locally connected (`LocallyConnectedSpace`). -/
theorem locallyConnectedSpace_kirchSpace : LocallyConnectedSpace KirchSpace := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨U', hU'_sub, hU'_open, hxU'⟩ := mem_nhds_iff.mp hU
  obtain ⟨b, hcop, hsq, hsub⟩ :=
    KirchSpace.exists_squarefree_coprime_arithProg_subset hU'_open hxU'
  exact ⟨KirchSpace.arithProg x.val b,
    (KirchSpace.isOpen_arithProg hcop hsq).mem_nhds (KirchSpace.mk_mem_arithProg x.val b),
    (isConnected_kirchSpace_arithProg hcop hsq).isPreconnected, hsub.trans hU'_sub⟩

/-- `(pnatSet, kirchTopologyPNat)` is locally connected (`LocallyConnectedSpace`). -/
theorem locallyConnectedSpace_kirchTopologyPNat :
    @LocallyConnectedSpace pnatSet kirchTopologyPNat :=
  let _ : TopologicalSpace pnatSet := kirchTopologyPNat
  have _instLC : LocallyConnectedSpace KirchSpace := locallyConnectedSpace_kirchSpace
  pnatEquivKirchHomeo.isOpenEmbedding.locallyConnectedSpace

/-- The prime numbers are dense in `(pnatSet, kirchTopologyPNat)`. -/
theorem dense_primes_kirchTopologyPNat :
    @Dense pnatSet kirchTopologyPNat {x : pnatSet | (x : ℤ).natAbs.Prime} := by
  let _ : TopologicalSpace pnatSet := kirchTopologyPNat
  have hpre : pnatEquivKirchHomeo ⁻¹' {y : KirchSpace | y.natVal.Prime} =
      {x : pnatSet | (x : ℤ).natAbs.Prime} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, pnatEquivKirchHomeo_apply,
      coe_pnatEquivKirch_natVal]
    have hx0 : 0 ≤ (x : ℤ) := (mem_pnatSet_iff.mp x.2).le
    rw [show x.1.toNat = x.1.natAbs by omega]
  rw [← hpre]
  exact KirchSpace.dense_primes.preimage pnatEquivKirchHomeo.isOpenMap

/-! ### Arithmetic progression intersections (Lemma 8) -/

/-- **Lemma 8 (`ℕ+` intersection criterion)**: two positive arithmetic progressions
`PNat.arithProg a₁ d₁` and `PNat.arithProg a₂ d₂` intersect if and only if
`gcd(d₁, d₂)` divides `a₁ - a₂` in `ℤ`. -/
theorem pnat_arithProg_inter_nonempty_iff (a₁ d₁ a₂ d₂ : ℕ+) :
    (PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂).Nonempty ↔
      ((Nat.gcd (d₁ : ℕ) (d₂ : ℕ) : ℕ) : ℤ) ∣ ((a₁ : ℕ) : ℤ) - ((a₂ : ℕ) : ℤ) := by
  refine ⟨fun ⟨x, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ ↦ ?_,
    fun h ↦ PNat.arithProg_inter_nonempty_of_gcd_dvd (dvd_neg.mp (by simpa [neg_sub] using h))⟩
  have hdiff : ((a₁ : ℕ) : ℤ) - ((a₂ : ℕ) : ℤ) =
      ((d₂ : ℕ) : ℤ) * (k₂ : ℤ) - ((d₁ : ℕ) : ℤ) * (k₁ : ℤ) := by zify at hk₁ hk₂; linarith
  rw [hdiff]
  exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)

/-- **Lemma 8 (`ℕ+` intersection progression)**: whenever `PNat.arithProg a₁ d₁` and
`PNat.arithProg a₂ d₂` intersect, their intersection is `PNat.arithProg a₃ (lcm d₁ d₂)` for its
minimal element `a₃`. -/
theorem pnat_arithProg_inter_eq {a₁ d₁ a₂ d₂ : ℕ+}
    (hne : (PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂).Nonempty) :
    ∃ a₃ : ℕ+, PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂ =
      PNat.arithProg a₃ ⟨Nat.lcm (d₁ : ℕ) (d₂ : ℕ), Nat.lcm_pos d₁.pos d₂.pos⟩ := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : 0 < n,
      (⟨n, hn⟩ : ℕ+) ∈ PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂ :=
    let ⟨x, hx⟩ := hne; ⟨x.1, x.pos, hx⟩
  let a₃ : ℕ+ := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  have hx₃ : a₃ ∈ PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂ := (Nat.find_spec hex).2
  refine ⟨a₃, Set.Subset.antisymm (fun x hx ↦ ?_) (PNat.arithProg_lcm_subset_inter hx₃)⟩
  have hle : a₃ ≤ x := Nat.find_min' hex ⟨x.pos, hx⟩
  refine PNat.mem_arithProg_iff_le_and_dvd.mpr ⟨hle, Nat.lcm_dvd ?_ ?_⟩
  · exact (Nat.modEq_iff_dvd' hle).mp ((PNat.mem_arithProg_iff_le_and_modEq.mp hx.1).2.trans
      (PNat.mem_arithProg_iff_le_and_modEq.mp hx₃.1).2.symm).symm
  · exact (Nat.modEq_iff_dvd' hle).mp ((PNat.mem_arithProg_iff_le_and_modEq.mp hx.2).2.trans
      (PNat.mem_arithProg_iff_le_and_modEq.mp hx₃.2).2.symm).symm

/-- The `0`-based arithmetic progression `a + d * ℕ` inside `ℕ`. -/
def natAP (a d : ℕ) : Set ℕ := {x : ℕ | ∃ k : ℕ, x = a + d * k}

/-- Definitional unfolding of `natAP`. -/
theorem natAP_def (a d : ℕ) : natAP a d = {x : ℕ | ∃ k : ℕ, x = a + d * k} := by rfl

/-- Membership characterization for `natAP`. -/
@[simp, grind =]
theorem mem_natAP_iff {a d x : ℕ} : x ∈ natAP a d ↔ ∃ k : ℕ, x = a + d * k := by rfl

/-- Every arithmetic progression `natAP a d` contains its initial term `a`. -/
theorem self_mem_natAP (a d : ℕ) : a ∈ natAP a d := ⟨0, by simp⟩

/-- Every arithmetic progression `natAP a d` is nonempty. -/
theorem natAP_nonempty (a d : ℕ) : (natAP a d).Nonempty := ⟨a, self_mem_natAP a d⟩

/-- Every arithmetic progression `natAP a d` with positive step `0 < d` is infinite. -/
theorem natAP_infinite (a : ℕ) {d : ℕ} (hd : 0 < d) : (natAP a d).Infinite := by
  have hφ_inj : Function.Injective (fun k ↦ a + d * k) := fun _ _ hk ↦
    Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hk)
  exact (Set.infinite_range_of_injective hφ_inj).mono (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩)

private def shiftPNat (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩

private lemma shiftPNat_injective : Function.Injective shiftPNat := fun _ _ h ↦
  Nat.succ.inj (congrArg (fun x : ℕ+ ↦ (x : ℕ)) h)

private lemma shiftPNat_mem_arithProg_iff (a : ℕ) {d : ℕ} (hd : 0 < d) (x : ℕ) :
    shiftPNat x ∈ PNat.arithProg (shiftPNat a) ⟨d, hd⟩ ↔ x ∈ natAP a d := by
  change (∃ k : ℕ, x + 1 = (a + 1) + d * k) ↔ ∃ k : ℕ, x = a + d * k
  exact exists_congr fun k ↦ by omega

private lemma shiftPNat_image_natAP (a : ℕ) {d : ℕ} (hd : 0 < d) :
    shiftPNat '' natAP a d = PNat.arithProg (shiftPNat a) ⟨d, hd⟩ := by
  ext y
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact (shiftPNat_mem_arithProg_iff a hd x).mpr hx, ?_⟩
  rintro ⟨k, hk⟩
  refine ⟨a + d * k, ⟨k, rfl⟩, PNat.eq ?_⟩
  change a + d * k + 1 = (y : ℕ); have hy' : (y : ℕ) = a + 1 + d * k := hk; omega

private lemma shiftPNat_inter_nonempty {a₁ a₂ d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hne : (natAP a₁ d₁ ∩ natAP a₂ d₂).Nonempty) :
    (PNat.arithProg (shiftPNat a₁) ⟨d₁, hd₁⟩ ∩
      PNat.arithProg (shiftPNat a₂) ⟨d₂, hd₂⟩).Nonempty :=
  let ⟨x, hx₁, hx₂⟩ := hne
  ⟨shiftPNat x, (shiftPNat_mem_arithProg_iff a₁ hd₁ x).mpr hx₁,
    (shiftPNat_mem_arithProg_iff a₂ hd₂ x).mpr hx₂⟩

/-- **Lemma 8 (`ℕ` intersection criterion)**: for positive steps `0 < d₁, 0 < d₂`, the
arithmetic progressions `natAP a₁ d₁` and `natAP a₂ d₂` intersect if and only if
`gcd(d₁, d₂)` divides `a₁ - a₂` in `ℤ`. -/
theorem natAP_inter_nonempty_iff (a₁ a₂ : ℕ) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (natAP a₁ d₁ ∩ natAP a₂ d₂).Nonempty ↔ ((Nat.gcd d₁ d₂ : ℕ) : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := by
  let d₁' : ℕ+ := ⟨d₁, hd₁⟩; let d₂' : ℕ+ := ⟨d₂, hd₂⟩
  have hiff : (natAP a₁ d₁ ∩ natAP a₂ d₂).Nonempty ↔
      (PNat.arithProg (shiftPNat a₁) d₁' ∩ PNat.arithProg (shiftPNat a₂) d₂').Nonempty := by
    refine ⟨shiftPNat_inter_nonempty hd₁ hd₂, fun ⟨y, hy₁, hy₂⟩ ↦ ?_⟩
    have hy_eq : shiftPNat ((y : ℕ) - 1) = y :=
      PNat.eq (by change (y : ℕ) - 1 + 1 = (y : ℕ); have := y.pos; omega)
    exact ⟨(y : ℕ) - 1, (shiftPNat_mem_arithProg_iff a₁ hd₁ _).mp (hy_eq ▸ hy₁),
      (shiftPNat_mem_arithProg_iff a₂ hd₂ _).mp (hy_eq ▸ hy₂)⟩
  rw [hiff, pnat_arithProg_inter_nonempty_iff]; simp [shiftPNat, d₁', d₂']

/-- **Lemma 8 (`ℕ` intersection progression)**: for positive steps `0 < d₁, 0 < d₂`, whenever
`natAP a₁ d₁` and `natAP a₂ d₂` intersect, their intersection equals `natAP a₃ (Nat.lcm d₁ d₂)`
for some `a₃ : ℕ`. -/
theorem natAP_inter_eq {a₁ a₂ d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hne : (natAP a₁ d₁ ∩ natAP a₂ d₂).Nonempty) :
    ∃ a₃ : ℕ, natAP a₁ d₁ ∩ natAP a₂ d₂ = natAP a₃ (Nat.lcm d₁ d₂) := by
  let d₁' : ℕ+ := ⟨d₁, hd₁⟩; let d₂' : ℕ+ := ⟨d₂, hd₂⟩
  obtain ⟨a₃', ha₃'⟩ := pnat_arithProg_inter_eq (a₁ := shiftPNat a₁) (d₁ := d₁')
    (a₂ := shiftPNat a₂) (d₂ := d₂') (shiftPNat_inter_nonempty hd₁ hd₂ hne)
  refine ⟨(a₃' : ℕ) - 1, shiftPNat_injective.image_injective ?_⟩
  have hsub : shiftPNat ((a₃' : ℕ) - 1) = a₃' :=
    PNat.eq (by change (a₃' : ℕ) - 1 + 1 = (a₃' : ℕ); have := a₃'.pos; omega)
  rw [Set.image_inter shiftPNat_injective, shiftPNat_image_natAP a₁ hd₁,
    shiftPNat_image_natAP a₂ hd₂, shiftPNat_image_natAP _ (Nat.lcm_pos hd₁ hd₂), hsub]
  exact ha₃'

/-! ### Connecting progressions and infinite intersections (Lemma 9) -/

private lemma pnat_arithProg_inter_inter_arithProg_infinite_lt {a₁ d₁ a₂ d₂ a b : ℕ+}
    (ha : a ∈ PNat.arithProg a₁ d₁) (hb : b ∈ PNat.arithProg a₂ d₂)
    (hne : (PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂).Nonempty) (hlt : a < b) :
    (PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂ ∩
      PNat.arithProg a ⟨(b : ℕ) - (a : ℕ), Nat.sub_pos_of_lt hlt⟩).Infinite := by
  obtain ⟨a₃, ha₃_eq⟩ := pnat_arithProg_inter_eq hne
  let d₃ : ℕ+ := ⟨Nat.lcm (d₁ : ℕ) (d₂ : ℕ), Nat.lcm_pos d₁.pos d₂.pos⟩
  let d_ab : ℕ+ := ⟨(b : ℕ) - (a : ℕ), Nat.sub_pos_of_lt hlt⟩
  have ha₃_inter := ha₃_eq ▸ PNat.self_mem_arithProg a₃ d₃
  have hd₁_dvd : ((d₁ : ℕ) : ℤ) ∣ ((a₃ : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by
    rcases ha₃_inter.1 with ⟨k₁, hk₁⟩; rcases ha with ⟨m₁, hm₁⟩
    exact ⟨(k₁ : ℤ) - (m₁ : ℤ), by zify at hk₁ hm₁; linarith⟩
  have hd₂_dvd : ((d₂ : ℕ) : ℤ) ∣ ((a₃ : ℕ) : ℤ) - ((b : ℕ) : ℤ) := by
    rcases ha₃_inter.2 with ⟨k₂, hk₂⟩; rcases hb with ⟨m₂, hm₂⟩
    exact ⟨(k₂ : ℤ) - (m₂ : ℤ), by zify at hk₂ hm₂; linarith⟩
  have hgcd₁ : ((Nat.gcd (d_ab : ℕ) (d₁ : ℕ) : ℕ) : ℤ) ∣ ((a₃ : ℕ) : ℤ) - ((a : ℕ) : ℤ) :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans hd₁_dvd
  have hgcd₂ : ((Nat.gcd (d_ab : ℕ) (d₂ : ℕ) : ℕ) : ℤ) ∣ ((a₃ : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by
    have hsub : ((d_ab : ℕ) : ℤ) = ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) := Int.ofNat_sub hlt.le
    rw [show ((a₃ : ℕ) : ℤ) - ((a : ℕ) : ℤ) =
        (((a₃ : ℕ) : ℤ) - ((b : ℕ) : ℤ)) + ((d_ab : ℕ) : ℤ) by linarith]
    exact dvd_add ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans hd₂_dvd)
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
  have hgcd_lcm : ((Nat.gcd (d₃ : ℕ) (d_ab : ℕ) : ℕ) : ℤ) ∣ ((a₃ : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by
    have hlcm := Nat.lcm_dvd (Int.natCast_dvd.mp hgcd₁) (Int.natCast_dvd.mp hgcd₂)
    rw [← Nat.gcd_lcm_right, Nat.gcd_comm] at hlcm; exact Int.natCast_dvd.mpr hlcm
  obtain ⟨a₄, ha₄⟩ :=
    pnat_arithProg_inter_eq ((pnat_arithProg_inter_nonempty_iff a₃ d₃ a d_ab).mpr hgcd_lcm)
  let d₄ : ℕ+ := ⟨Nat.lcm (d₃ : ℕ) (d_ab : ℕ), Nat.lcm_pos d₃.pos d_ab.pos⟩
  have hφ_inj : Function.Injective (fun k ↦ (⟨(a₄ : ℕ) + (d₄ : ℕ) * k,
      Nat.add_pos_left a₄.pos _⟩ : ℕ+)) := fun k₁ k₂ hk ↦
    Nat.eq_of_mul_eq_mul_left d₄.pos (Nat.add_left_cancel (congrArg (fun z : ℕ+ ↦ (z : ℕ)) hk))
  rw [ha₃_eq, ha₄]
  exact (Set.infinite_range_of_injective hφ_inj).mono (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩)

/-- **Lemma 9 (`ℕ+` forward progression cases)**: if `a ∈ PNat.arithProg a₁ d₁`,
`b ∈ PNat.arithProg a₂ d₂`, and `PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂` is nonempty, then
the intersection meets the forward progression generated by `a` and `b` infinitely often. -/
theorem pnat_arithProg_inter_inter_arithProg_infinite {a₁ d₁ a₂ d₂ a b : ℕ+}
    (ha : a ∈ PNat.arithProg a₁ d₁) (hb : b ∈ PNat.arithProg a₂ d₂)
    (hne : (PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂).Nonempty) :
    (∀ hlt : a < b, (PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂ ∩
      PNat.arithProg a ⟨(b : ℕ) - (a : ℕ), Nat.sub_pos_of_lt hlt⟩).Infinite) ∧
    (∀ hgt : b < a, (PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂ ∩
      PNat.arithProg b ⟨(a : ℕ) - (b : ℕ), Nat.sub_pos_of_lt hgt⟩).Infinite) := by
  refine ⟨fun hlt ↦ pnat_arithProg_inter_inter_arithProg_infinite_lt ha hb hne hlt, fun hgt ↦ ?_⟩
  rw [Set.inter_comm (PNat.arithProg a₁ d₁) (PNat.arithProg a₂ d₂)]
  exact pnat_arithProg_inter_inter_arithProg_infinite_lt hb ha
    ⟨hne.choose, hne.choose_spec.2, hne.choose_spec.1⟩ hgt

/-- **Lemma 9 (`ℕ+` doubly-infinite `ℤ`-progression form)**: under the hypotheses of Lemma 9, for
`a ≠ b`, the intersection `PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂` embedded in `ℤ` meets the
connecting progression `a + (b - a) * ℤ` for infinitely many `k : ℤ`. -/
theorem pnat_arithProg_inter_inter_progression_infinite {a₁ d₁ a₂ d₂ a b : ℕ+}
    (ha : a ∈ PNat.arithProg a₁ d₁) (hb : b ∈ PNat.arithProg a₂ d₂)
    (hne : (PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂).Nonempty) (hab : a ≠ b) :
    {k : ℤ | (a : ℤ) + ((b : ℤ) - (a : ℤ)) * k ∈
      ((fun n : ℕ+ ↦ (n : ℤ)) '' (PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂))}.Infinite := by
  let f : ℤ → ℤ := fun k ↦ (a : ℤ) + ((b : ℤ) - (a : ℤ)) * k
  let T : Set ℤ := {k : ℤ | f k ∈
    ((fun n : ℕ+ ↦ (n : ℤ)) '' (PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂))}
  suffices h : (f '' T).Infinite from fun hfin ↦ h (hfin.image f)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ((pnat_arithProg_inter_inter_arithProg_infinite ha hb hne).1 hlt |>.image
      (fun _ _ _ _ h ↦ PNat.coe_injective (Int.ofNat.inj h))).mono ?_
    rintro _ ⟨x, ⟨hx, m, hm⟩, rfl⟩
    have hfx : f (m : ℤ) = ((x : ℕ) : ℤ) := by
      have : ((x : ℕ) : ℤ) = (a : ℤ) + ((b : ℕ) - (a : ℕ) : ℕ) * (m : ℤ) := by exact_mod_cast hm
      dsimp only [f]; rw [this, Int.ofNat_sub (show (a : ℕ) ≤ (b : ℕ) from hlt.le)]
    exact ⟨(m : ℤ), ⟨x, hx, hfx.symm⟩, hfx⟩
  · refine ((pnat_arithProg_inter_inter_arithProg_infinite ha hb hne).2 hgt |>.image
      (fun _ _ _ _ h ↦ PNat.coe_injective (Int.ofNat.inj h))).mono ?_
    rintro _ ⟨x, ⟨hx, m, hm⟩, rfl⟩
    have hfx : f (1 - (m : ℤ)) = ((x : ℕ) : ℤ) := by
      have : ((x : ℕ) : ℤ) = (b : ℤ) + ((a : ℕ) - (b : ℕ) : ℕ) * (m : ℤ) := by exact_mod_cast hm
      dsimp only [f]; rw [this, Int.ofNat_sub (show (b : ℕ) ≤ (a : ℕ) from hgt.le)]; ring
    exact ⟨1 - (m : ℤ), ⟨x, hx, hfx.symm⟩, hfx⟩

private lemma natAP_inter_inter_progression_infinite_lt {a₁ d₁ a₂ d₂ a b : ℕ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (ha : a ∈ natAP a₁ d₁) (hb : b ∈ natAP a₂ d₂)
    (hne : (natAP a₁ d₁ ∩ natAP a₂ d₂).Nonempty) (hlt : a < b) :
    (natAP a₁ d₁ ∩ natAP a₂ d₂ ∩ natAP a (b - a)).Infinite := by
  have hlt' : shiftPNat a < shiftPNat b := Nat.succ_lt_succ hlt
  have hinf := (pnat_arithProg_inter_inter_arithProg_infinite
    ((shiftPNat_mem_arithProg_iff a₁ hd₁ a).mpr ha)
    ((shiftPNat_mem_arithProg_iff a₂ hd₂ b).mpr hb)
    (shiftPNat_inter_nonempty hd₁ hd₂ hne)).1 hlt'
  have hd_eq : (⟨(shiftPNat b : ℕ) - (shiftPNat a : ℕ), Nat.sub_pos_of_lt hlt'⟩ : ℕ+) =
      ⟨b - a, Nat.sub_pos_of_lt hlt⟩ := PNat.eq (by simp [shiftPNat])
  have himg : shiftPNat '' (natAP a₁ d₁ ∩ natAP a₂ d₂ ∩ natAP a (b - a)) =
      PNat.arithProg (shiftPNat a₁) ⟨d₁, hd₁⟩ ∩ PNat.arithProg (shiftPNat a₂) ⟨d₂, hd₂⟩ ∩
        PNat.arithProg (shiftPNat a) ⟨(shiftPNat b : ℕ) - (shiftPNat a : ℕ),
          Nat.sub_pos_of_lt hlt'⟩ := by
    rw [hd_eq, Set.image_inter shiftPNat_injective, Set.image_inter shiftPNat_injective,
      shiftPNat_image_natAP a₁ hd₁, shiftPNat_image_natAP a₂ hd₂,
      shiftPNat_image_natAP a (Nat.sub_pos_of_lt hlt)]
  exact Set.Infinite.of_image shiftPNat (himg ▸ hinf)

/-- **Lemma 9 (`ℕ` forward progression form)**: for positive steps `0 < d₁, 0 < d₂`, if
`a ∈ natAP a₁ d₁`, `b ∈ natAP a₂ d₂`, `natAP a₁ d₁ ∩ natAP a₂ d₂` is nonempty, and `a ≠ b`,
then `natAP a₁ d₁ ∩ natAP a₂ d₂` meets `natAP a (b - a)` (when `a < b`) or `natAP b (a - b)`
(when `b < a`) infinitely often. -/
theorem natAP_inter_inter_progression_infinite {a₁ d₁ a₂ d₂ a b : ℕ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (ha : a ∈ natAP a₁ d₁) (hb : b ∈ natAP a₂ d₂)
    (hne : (natAP a₁ d₁ ∩ natAP a₂ d₂).Nonempty) (hab : a ≠ b) :
    (a < b → (natAP a₁ d₁ ∩ natAP a₂ d₂ ∩ natAP a (b - a)).Infinite) ∧
    (b < a → (natAP a₁ d₁ ∩ natAP a₂ d₂ ∩ natAP b (a - b)).Infinite) := by
  rcases lt_or_gt_of_ne hab with hlt₀ | hgt₀
  · exact ⟨fun hlt ↦ natAP_inter_inter_progression_infinite_lt hd₁ hd₂ ha hb hne hlt,
      fun hgt ↦ absurd (hlt₀.trans hgt) (lt_irrefl a)⟩
  · refine ⟨fun hlt ↦ absurd (hgt₀.trans hlt) (lt_irrefl b), fun hgt ↦ ?_⟩
    rw [Set.inter_comm (natAP a₁ d₁) (natAP a₂ d₂)]
    exact natAP_inter_inter_progression_infinite_lt hd₂ hd₁ hb ha
      ⟨hne.choose, hne.choose_spec.2, hne.choose_spec.1⟩ hgt

/-- **Lemma 9 (`ℕ` doubly-infinite `ℤ`-progression form)**: for positive steps `0 < d₁, 0 < d₂`,
if `a ∈ natAP a₁ d₁`, `b ∈ natAP a₂ d₂`, `natAP a₁ d₁ ∩ natAP a₂ d₂` is nonempty, and `a ≠ b`,
then `natAP a₁ d₁ ∩ natAP a₂ d₂` embedded in `ℤ` meets `a + (b - a) * ℤ` for infinitely many
`k : ℤ`. -/
theorem natAP_inter_inter_int_progression_infinite {a₁ d₁ a₂ d₂ a b : ℕ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (ha : a ∈ natAP a₁ d₁) (hb : b ∈ natAP a₂ d₂)
    (hne : (natAP a₁ d₁ ∩ natAP a₂ d₂).Nonempty) (hab : a ≠ b) :
    {k : ℤ | (a : ℤ) + ((b : ℤ) - (a : ℤ)) * k ∈
      ((fun n : ℕ ↦ (n : ℤ)) '' (natAP a₁ d₁ ∩ natAP a₂ d₂))}.Infinite := by
  have hinf := pnat_arithProg_inter_inter_progression_infinite
    ((shiftPNat_mem_arithProg_iff a₁ hd₁ a).mpr ha)
    ((shiftPNat_mem_arithProg_iff a₂ hd₂ b).mpr hb)
    (shiftPNat_inter_nonempty hd₁ hd₂ hne) (fun h ↦ hab (shiftPNat_injective h))
  refine hinf.mono ?_
  rintro k ⟨m, hm, hmk⟩
  obtain ⟨n, hn, rfl⟩ : m ∈ shiftPNat '' (natAP a₁ d₁ ∩ natAP a₂ d₂) := by
    rwa [Set.image_inter shiftPNat_injective, shiftPNat_image_natAP a₁ hd₁,
      shiftPNat_image_natAP a₂ hd₂]
  dsimp only at hmk
  simp only [shiftPNat, PNat.mk_coe, Nat.cast_add, Nat.cast_one] at hmk
  exact ⟨n, hn, by linarith⟩

/-! ### LIP gluing on intersecting arithmetic progressions (Corollary 6) -/

private lemma isLIP_union_image_iff {α : Type*} (emb : α → ℤ) (hemb : Function.Injective emb)
    (A₁ A₂ : Set α)
    (h_ap : ∀ {B₁ B₂ : Set α}, (B₁ = A₁ ∨ B₁ = A₂) → (B₂ = A₁ ∨ B₂ = A₂) →
      ∀ a ∈ B₁, ∀ b ∈ B₂, a ≠ b →
        {k : ℤ | emb a + (emb b - emb a) * k ∈ emb '' (B₁ ∩ B₂)}.Infinite)
    (f : (emb '' A₁ ∪ emb '' A₂ : Set ℤ) → ℤ) :
    IsLIP f ↔
      IsLIP (fun x : (emb '' A₁ : Set ℤ) ↦ f ⟨x.1, Or.inl x.2⟩) ∧
      IsLIP (fun x : (emb '' A₂ : Set ℤ) ↦ f ⟨x.1, Or.inr x.2⟩) := by
  let U : Bool → Set ℤ := fun b ↦ if b then emb '' A₁ else emb '' A₂
  have hsub₁ : (⋃ b : Bool, U b : Set ℤ) ⊆ emb '' A₁ ∪ emb '' A₂ := fun z hz ↦ by
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hz; cases b <;> [exact Or.inr hb; exact Or.inl hb]
  have hsub₂ : emb '' A₁ ∪ emb '' A₂ ⊆ (⋃ b : Bool, U b : Set ℤ) := fun z hz ↦
    hz.elim (fun h ↦ Set.mem_iUnion.mpr ⟨true, h⟩) (fun h ↦ Set.mem_iUnion.mpr ⟨false, h⟩)
  refine ⟨fun hf ↦ ⟨hf.comp_inclusion Set.subset_union_left,
      hf.comp_inclusion Set.subset_union_right⟩, fun ⟨hf₁, hf₂⟩ ↦ ?_⟩
  have hap : ∀ α₁ α₂ : Bool, ∀ z₁ ∈ U α₁, ∀ z₂ ∈ U α₂, z₁ ≠ z₂ →
      {k : ℤ | z₁ + (z₂ - z₁) * k ∈ U α₁ ∩ U α₂}.Infinite := by
    intro α₁ α₂ z₁ hz₁ z₂ hz₂ hne_z
    let B : Bool → Set α := fun b ↦ if b then A₁ else A₂
    have hBU : ∀ b, U b = emb '' B b := fun b ↦ by cases b <;> rfl
    rw [hBU α₁] at hz₁; rw [hBU α₂] at hz₂; rw [hBU α₁, hBU α₂, ← Set.image_inter hemb]
    obtain ⟨a, ha, rfl⟩ := hz₁; obtain ⟨b, hb, rfl⟩ := hz₂
    exact h_ap (by cases α₁ <;> simp [B]) (by cases α₂ <;> simp [B]) a ha b hb
      fun h ↦ hne_z (congrArg emb h)
  let f' : (⋃ b : Bool, U b : Set ℤ) → ℤ := fun x ↦ f (Set.inclusion hsub₁ x)
  exact ((isLIP_iUnion_iff_of_pairwise_inter_infinite_ap hap f').mpr
    fun b ↦ by cases b <;> assumption).comp_inclusion hsub₂

/-- **Corollary 6 (`ℕ+` form)**: if `U₁ = PNat.arithProg a₁ d₁` and `U₂ = PNat.arithProg a₂ d₂`
intersect, then a function `f : (U₁ ∪ U₂) → ℤ` (embedded into `ℤ`) is LIP if and only if its
restrictions to `U₁` and `U₂` are both LIP. -/
theorem isLIP_union_pnat_arithProg_iff (a₁ d₁ a₂ d₂ : ℕ+)
    (hne : (PNat.arithProg a₁ d₁ ∩ PNat.arithProg a₂ d₂).Nonempty)
    (f : (((fun n : ℕ+ ↦ (n : ℤ)) '' PNat.arithProg a₁ d₁) ∪
      ((fun n : ℕ+ ↦ (n : ℤ)) '' PNat.arithProg a₂ d₂) : Set ℤ) → ℤ) :
    IsLIP f ↔
      IsLIP (fun x : ((fun n : ℕ+ ↦ (n : ℤ)) '' PNat.arithProg a₁ d₁ : Set ℤ) ↦
        f ⟨x.1, Or.inl x.2⟩) ∧
      IsLIP (fun x : ((fun n : ℕ+ ↦ (n : ℤ)) '' PNat.arithProg a₂ d₂ : Set ℤ) ↦
        f ⟨x.1, Or.inr x.2⟩) := by
  refine isLIP_union_image_iff (fun n : ℕ+ ↦ (n : ℤ))
    (fun _ _ h ↦ PNat.coe_injective (Int.ofNat.inj h)) _ _ ?_ f
  rintro B₁ B₂ (rfl | rfl) (rfl | rfl) x₁ hx₁ x₂ hx₂ hne_x
  · exact pnat_arithProg_inter_inter_progression_infinite hx₁ hx₂ ⟨x₁, hx₁, hx₁⟩ hne_x
  · exact pnat_arithProg_inter_inter_progression_infinite hx₁ hx₂ hne hne_x
  · exact pnat_arithProg_inter_inter_progression_infinite hx₁ hx₂
      ⟨hne.choose, hne.choose_spec.2, hne.choose_spec.1⟩ hne_x
  · exact pnat_arithProg_inter_inter_progression_infinite hx₁ hx₂ ⟨x₁, hx₁, hx₁⟩ hne_x

/-- **Corollary 6 (`ℕ` form)**: for positive steps `0 < d₁, 0 < d₂`, if `U₁ = natAP a₁ d₁` and
`U₂ = natAP a₂ d₂` intersect, then a function `f : (U₁ ∪ U₂) → ℤ` (embedded into `ℤ`) is LIP if
and only if its restrictions to `U₁` and `U₂` are both LIP. -/
theorem isLIP_union_natAP_iff (a₁ a₂ : ℕ) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hne : (natAP a₁ d₁ ∩ natAP a₂ d₂).Nonempty)
    (f : (((fun n : ℕ ↦ (n : ℤ)) '' natAP a₁ d₁) ∪
      ((fun n : ℕ ↦ (n : ℤ)) '' natAP a₂ d₂) : Set ℤ) → ℤ) :
    IsLIP f ↔
      IsLIP (fun x : ((fun n : ℕ ↦ (n : ℤ)) '' natAP a₁ d₁ : Set ℤ) ↦
        f ⟨x.1, Or.inl x.2⟩) ∧
      IsLIP (fun x : ((fun n : ℕ ↦ (n : ℤ)) '' natAP a₂ d₂ : Set ℤ) ↦
        f ⟨x.1, Or.inr x.2⟩) := by
  refine isLIP_union_image_iff (Nat.cast : ℕ → ℤ) (fun _ _ h ↦ Int.ofNat.inj h) _ _ ?_ f
  rintro B₁ B₂ (rfl | rfl) (rfl | rfl) x₁ hx₁ x₂ hx₂ hne_x
  · exact natAP_inter_inter_int_progression_infinite hd₁ hd₁ hx₁ hx₂ ⟨x₁, hx₁, hx₁⟩ hne_x
  · exact natAP_inter_inter_int_progression_infinite hd₁ hd₂ hx₁ hx₂ hne hne_x
  · exact natAP_inter_inter_int_progression_infinite hd₂ hd₁ hx₁ hx₂
      ⟨hne.choose, hne.choose_spec.2, hne.choose_spec.1⟩ hne_x
  · exact natAP_inter_inter_int_progression_infinite hd₂ hd₂ hx₁ hx₂ ⟨x₁, hx₁, hx₁⟩ hne_x

end Papers.arxiv_2401_17955
