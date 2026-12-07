module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Bezhanishvili, James Madden, M.
   Andrew Moshier, Marcus Tressl, Joanne Walters-Wayland, "Subfitness in distributive
   (semi)lattices", arXiv:2404.06071, https://arxiv.org/abs/2404.06071, DOI:
   https://doi.org/10.1007/s00233-025-10506-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Separation.PSpace
public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Papers.arxiv_2404_06071.DirectedLattices
public import Papers.arxiv_2404_06071.SemialgebraicLojasiewicz
public import Papers.arxiv_2404_06071.TopologicalSubfit

/-!
# Prime Spectra Applications and Topological Proof of Join-Stability

This module formalizes the prime-spectrum applications (Yosida frames, $C(T, \mathbb{R})$, and
continuous semialgebraic functions) and the direct topological proof of Theorem 2.1 in Section 5 of
Guram Bezhanishvili, James Madden, M. Andrew Moshier, Marcus Tressl, and Joanne Walters-Wayland,
*Subfitness in distributive (semi)lattices* (`subfit.tex`, `arXiv:2404.06071`), building on
`TopologicalSubfit`.

## Main declarations

- **Prime spectra of rings, $C(T, \mathbb{R})$, and continuous semialgebraic functions**:
  - `TopologicalSpace.isJoinSubfit_compactOpens_iff_isYosidaFrame_opens`,
    `PrimeSpectrum.isJoinSubfit_compactOpens_iff_isYosidaFrame_opens`,
    `PrimeSpectrum.isJoinSubfit_compactOpens_iff_isYosidaFrame_radicalIdeal`: Yosida-frame
    equivalences.
  - `PrimeSpectrum.isJoinSubfit_compactOpens_continuousMap_iff_isPSpace`,
    `PrimeSpectrum.isJoinSubfit_compactOpens_continuousMap_iff_isVonNeumannRegular`: Example 1,
    characterizing join-subfitness of `CompactOpens (PrimeSpectrum C(T, ℝ))` for completely
    regular `T` via $P$-spaces and von Neumann regularity.
  - `ContinuousMap.dense_patchTopology_closedPoints_primeSpectrum_semialgebraic`,
    `ContinuousMap.isJoinSubfit_compactOpens_primeSpectrum_semialgebraic`,
    `ContinuousMap.isJoinSubfit_compactOpens_primeSpectrum_semialgebraicEuclidean`: Example 2,
    proving patch-density of closed points and join-subfitness of `CompactOpens (PrimeSpectrum R)`
    for the ring $R$ of continuous semialgebraic functions on $\mathbb{R}^n$.
- **Topological proof of Theorem 2.1 (`TopologicalSpace`, `Order`)**:
  - `TopologicalSpace.HasPatchSubspaceOpenCondition`,
    `TopologicalSpace.hasPatchSubspaceOpenCondition_of_quasiSeparatedSpace`,
    `TopologicalSpace.dense_patchTopology_closedPoints_sup`,
    `TopologicalSpace.SpectralSpace.isIdeal_setOf_isJoinSubfitElem_compactOpens`,
    `Order.isIdeal_setOf_isJoinSubfitElem_of_boundedOrder_via_gratzerStone`: property `(*)`,
    direct topological proof of binary-join stability of patch-dense closed points, ideal
    closure in `CompactOpens X` for spectral spaces `X`, and Grätzer--Stone deduction of
    Theorem 2.1 for bounded distributive lattices.

## Source correspondence

- `subfit.tex` (Section 5, lines 962–1023):
  - Prime spectra of rings, $C(T)$, and continuous semialgebraic functions (lines 962–988):
    `TopologicalSpace.isJoinSubfit_compactOpens_iff_isYosidaFrame_opens`,
    `PrimeSpectrum.isJoinSubfit_compactOpens_continuousMap_iff_isPSpace`,
    `PrimeSpectrum.isJoinSubfit_compactOpens_continuousMap_iff_isVonNeumannRegular`,
    `ContinuousMap.dense_patchTopology_closedPoints_primeSpectrum_semialgebraic`,
    `ContinuousMap.isJoinSubfit_compactOpens_primeSpectrum_semialgebraic`.
  - Topological perspective on Theorem 2.1 (lines 991–1023):
    `TopologicalSpace.HasPatchSubspaceOpenCondition`,
    `TopologicalSpace.dense_patchTopology_closedPoints_sup`,
    `TopologicalSpace.SpectralSpace.isIdeal_setOf_isJoinSubfitElem_compactOpens`,
    `Order.isIdeal_setOf_isJoinSubfitElem_of_boundedOrder_via_gratzerStone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_06071

open PaperLib

/-! ### 1. Prime spectra of rings, `C(T, ℝ)`, and continuous semialgebraic functions -/

section YosidaAndPrimeSpectra

/-- Spectral-space Yosida equivalence (`subfit.tex:965-966`): for any spectral space `X`, the
lattice `TopologicalSpace.CompactOpens X` is join-subfit if and only if the open-set frame
`TopologicalSpace.Opens X` is a Yosida frame. -/
theorem TopologicalSpace.isJoinSubfit_compactOpens_iff_isYosidaFrame_opens
    {X : Type*} [TopologicalSpace X] [SpectralSpace X] :
    Order.IsJoinSubfit (TopologicalSpace.CompactOpens X) ↔
      Order.IsYosidaFrame (TopologicalSpace.Opens X) := by
  rw [Order.isYosidaFrame_iff, ← Order.isIdeallySubfit_iff_isJoinSubfit,
    PaperLib.OrderIso.isIdeallySubfit_iff (Order.compactElementsOpensOrderIso X)]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  refine ⟨fun U ↦ ⟨{V : TopologicalSpace.Opens X | IsCompact (V : Set X) ∧ V ≤ U},
    fun _ hV ↦ (TopologicalSpace.Opens.isCompactElement_iff _).mpr hV.1,
    ⟨fun _ hV ↦ hV.2, fun W hW x hxU ↦ ?_⟩⟩⟩
  obtain ⟨S, ⟨hSo, hSc⟩, hxS, hSU⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxU U.isOpen
  exact hW (a := ⟨S, hSo⟩) ⟨hSc, hSU⟩ hxS

/-- For any commutative ring `R`, `TopologicalSpace.CompactOpens (PrimeSpectrum R)` is
join-subfit if and only if `TopologicalSpace.Opens (PrimeSpectrum R)` is a Yosida frame. -/
theorem PrimeSpectrum.isJoinSubfit_compactOpens_iff_isYosidaFrame_opens
    (R : Type*) [CommRing R] :
    Order.IsJoinSubfit (TopologicalSpace.CompactOpens (PrimeSpectrum R)) ↔
      Order.IsYosidaFrame (TopologicalSpace.Opens (PrimeSpectrum R)) :=
  TopologicalSpace.isJoinSubfit_compactOpens_iff_isYosidaFrame_opens

/-- For any commutative ring `R`, `TopologicalSpace.CompactOpens (PrimeSpectrum R)` is
join-subfit if and only if `Ideal.RadicalIdeal R` is a Yosida frame. -/
theorem PrimeSpectrum.isJoinSubfit_compactOpens_iff_isYosidaFrame_radicalIdeal
    (R : Type*) [CommRing R] :
    Order.IsJoinSubfit (TopologicalSpace.CompactOpens (PrimeSpectrum R)) ↔
      Order.IsYosidaFrame (Ideal.RadicalIdeal R) := by
  rw [PrimeSpectrum.isJoinSubfit_compactOpens_iff_isYosidaFrame_opens,
    PaperLib.OrderIso.isYosidaFrame_iff (Ideal.RadicalIdeal.orderIsoOpensPrimeSpectrum R)]

end YosidaAndPrimeSpectra

section ContinuousMapSpectrumExample

open _root_.TopologicalSpace
open Papers.arxiv_2404_06071.TopologicalSpace

private noncomputable def basicOpenCompactOpens {R : Type*} [CommRing R] (r : R) :
    CompactOpens (PrimeSpectrum R) :=
  ⟨⟨PrimeSpectrum.basicOpen r, PrimeSpectrum.isCompact_basicOpen r⟩,
    PrimeSpectrum.isOpen_basicOpen⟩

/-- In `PrimeSpectrum C(T, ℝ)`, every closed point (maximal ideal) is a ring $z$-ideal. -/
theorem PrimeSpectrum.closedPoints_subset_setOf_isZIdeal
    (T : Type*) [TopologicalSpace T] :
    closedPoints (PrimeSpectrum C(T, ℝ)) ⊆
      {𝔭 : PrimeSpectrum C(T, ℝ) | 𝔭.asIdeal.IsZIdeal} := by
  intro 𝔭 hp
  rw [mem_closedPoints_iff, PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hp
  exact hp.isZIdeal

/-- Example 1 (`subfit.tex:974-975`): in `PrimeSpectrum C(T, ℝ)`, the set of prime ring
$z$-ideals is closed in the patch topology. -/
theorem PrimeSpectrum.isClosed_patchTopology_setOf_isZIdeal
    (T : Type*) [TopologicalSpace T] :
    @IsClosed (PrimeSpectrum C(T, ℝ)) (patchTopology (PrimeSpectrum C(T, ℝ)))
      {𝔭 : PrimeSpectrum C(T, ℝ) | 𝔭.asIdeal.IsZIdeal} := by
  rw [← @isOpen_compl_iff (PrimeSpectrum C(T, ℝ))
    {𝔭 : PrimeSpectrum C(T, ℝ) | 𝔭.asIdeal.IsZIdeal} (patchTopology _)]
  refine (@isOpen_iff_mem_nhds (PrimeSpectrum C(T, ℝ)) (patchTopology _) _).mpr fun 𝔭 h𝔭 ↦ ?_
  change ¬ 𝔭.asIdeal.IsZIdeal at h𝔭
  rw [ContinuousMap.isZIdeal_iff_isZeroSetZIdeal, ContinuousMap.isZeroSetZIdeal_iff] at h𝔭
  push Not at h𝔭
  obtain ⟨f, g, hsub, hf𝔭, hg𝔭⟩ := h𝔭
  let W : Set (PrimeSpectrum C(T, ℝ)) :=
    (basicOpenCompactOpens g : Set (PrimeSpectrum C(T, ℝ))) \
      (basicOpenCompactOpens f : Set (PrimeSpectrum C(T, ℝ)))
  have hWo : @IsOpen (PrimeSpectrum C(T, ℝ)) (patchTopology _) W :=
    isOpen_patchTopology_sdiff (basicOpenCompactOpens g) (basicOpenCompactOpens f)
  have h𝔭W : 𝔭 ∈ W :=
    ⟨(PrimeSpectrum.mem_basicOpen g 𝔭).mpr hg𝔭,
      fun h ↦ ((PrimeSpectrum.mem_basicOpen f 𝔭).mp h) hf𝔭⟩
  refine @Filter.mem_of_superset (PrimeSpectrum C(T, ℝ))
    (@nhds (PrimeSpectrum C(T, ℝ)) (patchTopology _) 𝔭) _ _
    (@IsOpen.mem_nhds (PrimeSpectrum C(T, ℝ)) (patchTopology _) _ _ hWo h𝔭W) fun 𝔮 h𝔮W h𝔮Z ↦ ?_
  have hf𝔮 : f ∈ 𝔮.asIdeal := by
    by_contra hf_not
    exact h𝔮W.2 ((PrimeSpectrum.mem_basicOpen f 𝔮).mpr hf_not)
  have hg𝔮 : g ∉ 𝔮.asIdeal := (PrimeSpectrum.mem_basicOpen g 𝔮).mp h𝔮W.1
  exact hg𝔮 ((ContinuousMap.isZIdeal_iff_isZeroSetZIdeal.mp h𝔮Z) hsub hf𝔮)

private noncomputable def slowZeroBump : ℝ → ℝ :=
  fun t ↦ ∑' k : ℕ, (1 / 2 : ℝ) ^ k * min 1 ((2 : ℝ) ^ (k ^ 2) * |t|)

private lemma continuous_slowZeroBump : Continuous slowZeroBump :=
  continuous_tsum (fun _ ↦ continuous_const.mul
    (continuous_const.min (continuous_const.mul continuous_abs)))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) fun k t ↦ by
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ k * min 1 ((2 : ℝ) ^ (k ^ 2) * |t|) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

private lemma slowZeroBump_eq_zero_iff (t : ℝ) : slowZeroBump t = 0 ↔ t = 0 := by
  have hsumm : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * min 1 ((2 : ℝ) ^ (k ^ 2) * |t|)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _))
  refine ⟨fun h0 ↦ ?_, fun ht ↦ by simp [slowZeroBump, ht]⟩
  have h0_term : (1 / 2 : ℝ) ^ 0 * min 1 ((2 : ℝ) ^ (0 ^ 2) * |t|) ≤ 0 :=
    h0 ▸ hsumm.le_tsum 0 (fun _ _ ↦ by positivity)
  simp only [pow_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    min_le_iff] at h0_term
  rcases h0_term with h1 | ht0
  · linarith
  · exact abs_eq_zero.mp (le_antisymm ht0 (abs_nonneg t))

private lemma two_pow_growth_bound {n s : ℕ} {C : ℝ} (hC : C < (2 : ℝ) ^ s)
    (hs : 3 * n + 2 ≤ s) :
    C * ((1 / 2 : ℝ) ^ (s ^ 2)) < ((1 / 2 : ℝ) ^ (n * (3 * s + 1))) := by
  have hexp : n * (3 * s + 1) + s ≤ s ^ 2 := by nlinarith
  have hpow : (2 : ℝ) ^ (n * (3 * s + 1) + s) ≤ (2 : ℝ) ^ (s ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (n * (3 * s + 1)) := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (s ^ 2) := by positivity
  have hmul : C * (2 : ℝ) ^ (n * (3 * s + 1)) < (2 : ℝ) ^ (s ^ 2) := by
    calc C * (2 : ℝ) ^ (n * (3 * s + 1)) < (2 : ℝ) ^ s * (2 : ℝ) ^ (n * (3 * s + 1)) :=
          mul_lt_mul_of_pos_right hC hpos1
      _ = (2 : ℝ) ^ (n * (3 * s + 1) + s) := by rw [← pow_add, add_comm]
      _ ≤ (2 : ℝ) ^ (s ^ 2) := hpow
  simp only [one_div, inv_pow]
  rw [mul_inv_lt_iff₀ hpos2, inv_mul_eq_div, lt_div_iff₀ hpos1]
  exact hmul

/-- Gillman--Jerison 4J (`subfit.tex:977`): in a completely regular space `T`, if every prime
ideal of `C(T, ℝ)` is a ring $z$-ideal, then `T` is a $P$-space. -/
theorem PrimeSpectrum.isPSpace_of_forall_prime_isZIdeal {T : Type*} [TopologicalSpace T]
    [CompletelyRegularSpace T]
    (hZ : ∀ 𝔭 : PrimeSpectrum C(T, ℝ), 𝔭.asIdeal.IsZIdeal) :
    TopologicalSpace.IsPSpace T := by
  refine TopologicalSpace.isPSpace_iff_forall_isPPoint.mpr fun x₀ ↦
    TopologicalSpace.isPPoint_of_forall_zeroSet_mem_nhds fun f hfx₀ ↦ ?_
  by_contra hf_not_nhds
  let J : Ideal C(T, ℝ) :=
    { carrier := {u : C(T, ℝ) | u.zeroSet ∈ nhds x₀}
      add_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ Filter.mem_of_superset (Filter.inter_mem hu₁ hu₂)
        fun y ⟨hy₁, hy₂⟩ ↦ by
          change u₁ y + u₂ y = 0
          rw [ContinuousMap.mem_zeroSet_iff.mp hy₁, ContinuousMap.mem_zeroSet_iff.mp hy₂, add_zero]
      zero_mem' := by
        change (0 : C(T, ℝ)).zeroSet ∈ nhds x₀
        have hz : (0 : C(T, ℝ)).zeroSet = Set.univ := by ext y; simp
        rw [hz]; exact Filter.univ_mem
      smul_mem' := fun q {u} hu ↦ Filter.mem_of_superset hu fun y hy ↦ by
        change q y * u y = 0
        rw [ContinuousMap.mem_zeroSet_iff.mp hy, mul_zero] }
  let K : Ideal C(T, ℝ) := Ideal.span {f} ⊔ J
  let g : C(T, ℝ) := ⟨fun x ↦ slowZeroBump (f x), continuous_slowZeroBump.comp f.continuous⟩
  have hg_zero : g.zeroSet = f.zeroSet := by ext x; simp [g, slowZeroBump_eq_zero_iff]
  have hKrad_z : K.radical.IsZIdeal := by
    rw [Ideal.radical_eq_sInf]
    exact fun a b ha hmax ↦ Ideal.mem_sInf.mpr fun 𝔭 ⟨hK𝔭, h𝔭⟩ ↦
      hZ ⟨𝔭, h𝔭⟩ (Ideal.mem_sInf.mp ha ⟨hK𝔭, h𝔭⟩) hmax
  obtain ⟨n, hgn⟩ := (ContinuousMap.isZIdeal_iff_isZeroSetZIdeal.mp hKrad_z) hg_zero.symm.subset
    (Ideal.le_radical (Ideal.mem_sup_left (Ideal.subset_span rfl)))
  obtain ⟨a, ha, u, huJ, hgu⟩ := Submodule.mem_sup.mp hgn
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨W₁, hW₁_sub, hW₁o, hx₀W₁⟩ := mem_nhds_iff.mp huJ
  let C : ℝ := |q x₀| + 1
  let W : Set T := W₁ ∩ {y : T | |q y| < C}
  have hx₀W : x₀ ∈ W := ⟨hx₀W₁, show |q x₀| < C from lt_add_one _⟩
  obtain ⟨M, hM⟩ := exists_nat_gt C
  let r : ℕ := max M (3 * n + 2)
  let U_r : Set T := W ∩ {y : T | |f y| < (1 / 2 : ℝ) ^ (r ^ 2)}
  have hU_ro : IsOpen U_r :=
    (hW₁o.inter (isOpen_lt q.continuous.abs continuous_const)).inter
      (isOpen_lt f.continuous.abs continuous_const)
  have hx₀U_r : x₀ ∈ U_r := ⟨hx₀W, by simp [hfx₀]⟩
  have hnot_sub : ¬ U_r ⊆ f.zeroSet := fun hsub ↦
    hf_not_nhds (Filter.mem_of_superset (hU_ro.mem_nhds hx₀U_r) hsub)
  obtain ⟨y, hyU_r, hy_not_zero⟩ := Set.not_subset.mp hnot_sub
  have hfy_pos : 0 < |f y| := abs_pos.mpr hy_not_zero
  have hex_m : ∃ m : ℕ, |f y| ≥ (1 / 2 : ℝ) ^ (m + 1) := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hfy_pos (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)).trans hm.le⟩
  let m : ℕ := Nat.find hex_m
  have hm_ge : (1 / 2 : ℝ) ^ (m + 1) ≤ |f y| := Nat.find_spec hex_m
  have hm_lt : |f y| < (1 / 2 : ℝ) ^ m := by
    rcases hm_eq : m with _ | k
    · rw [pow_zero]
      exact hyU_r.2.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
    · have hk_lt : k < Nat.find hex_m := by
        change k < m
        rw [hm_eq]
        exact Nat.lt_succ_self k
      exact not_le.mp (Nat.find_min hex_m hk_lt)
  have hr2_le_m : r ^ 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hpow_le : (1 / 2 : ℝ) ^ (r ^ 2) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hyf : |f y| < (1 / 2 : ℝ) ^ (r ^ 2) := hyU_r.2
    linarith
  let s : ℕ := Nat.sqrt m
  have hs2_le : s ^ 2 ≤ m := by simpa [sq] using Nat.sqrt_le m
  have hm_lt_s1 : m < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt m
  have hr_le_s : r ≤ s := Nat.le_sqrt.mpr (by simpa [sq] using hr2_le_m)
  have hs_le_one : (2 : ℝ) ^ (s ^ 2) * |f y| ≤ 1 := by
    have h1 : |f y| ≤ (1 / 2 : ℝ) ^ (s ^ 2) :=
      hm_lt.le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2_le)
    calc (2 : ℝ) ^ (s ^ 2) * |f y| ≤ (2 : ℝ) ^ (s ^ 2) * (1 / 2 : ℝ) ^ (s ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by simp [one_div]
  have hsumm : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * min 1 ((2 : ℝ) ^ (k ^ 2) * |f y|)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _))
  have hgy_lower : (1 / 2 : ℝ) ^ (3 * s + 1) ≤ g y := by
    have hterm : (1 / 2 : ℝ) ^ s * min 1 ((2 : ℝ) ^ (s ^ 2) * |f y|) ≤ g y :=
      hsumm.le_tsum s (fun _ _ ↦ by positivity)
    rw [min_eq_right hs_le_one] at hterm
    have hexp_s : m + 1 ≤ s ^ 2 + 2 * s + 1 := by nlinarith
    have hpow_id : (1 / 2 : ℝ) ^ (3 * s + 1) =
        (1 / 2 : ℝ) ^ s * ((2 : ℝ) ^ (s ^ 2) * (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s + 1)) := by
      simp only [one_div, inv_pow]
      have h1 : (2 : ℝ) ^ (s ^ 2 + 2 * s + 1) * (2 : ℝ) ^ s =
          (2 : ℝ) ^ (s ^ 2) * (2 : ℝ) ^ (3 * s + 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
      field_simp
      linarith
    calc (1 / 2 : ℝ) ^ (3 * s + 1)
        = (1 / 2 : ℝ) ^ s * ((2 : ℝ) ^ (s ^ 2) * (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s + 1)) := hpow_id
      _ ≤ (1 / 2 : ℝ) ^ s * ((2 : ℝ) ^ (s ^ 2) * (1 / 2 : ℝ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_s) (by positivity))
            (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ s * ((2 : ℝ) ^ (s ^ 2) * |f y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_ge (by positivity))
            (by positivity)
      _ ≤ g y := hterm
  have huy0 : u y = 0 := hW₁_sub hyU_r.1.1
  have hgy_upper : (g y) ^ n ≤ C * |f y| := by
    have hpt := DFunLike.congr_fun hgu y
    simp only [ContinuousMap.pow_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      huy0, add_zero] at hpt
    have hnn : 0 ≤ (g y) ^ n := pow_nonneg
      ((show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 * s + 1) by positivity).trans hgy_lower) n
    calc (g y) ^ n = |(g y) ^ n| := (abs_of_nonneg hnn).symm
      _ = |f y * q y| := by rw [hpt]
      _ = |q y| * |f y| := by rw [abs_mul, mul_comm]
      _ ≤ C * |f y| := mul_le_mul_of_nonneg_right hyU_r.1.2.le (abs_nonneg _)
  have hpow_left : (1 / 2 : ℝ) ^ (n * (3 * s + 1)) ≤ (g y) ^ n := by
    rw [mul_comm n (3 * s + 1), pow_mul]
    exact pow_le_pow_left₀ (by positivity) hgy_lower n
  have hpow_right : C * |f y| ≤ C * (1 / 2 : ℝ) ^ (s ^ 2) :=
    mul_le_mul_of_nonneg_left (hm_lt.le.trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2_le)) (by positivity)
  have hCs : C < (2 : ℝ) ^ s := by
    have hM2 : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self (n := M)
    have hMs : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ s :=
      pow_le_pow_right₀ (by norm_num) ((le_max_left M (3 * n + 2)).trans hr_le_s)
    linarith
  have hs_bound := two_pow_growth_bound hCs ((le_max_right M (3 * n + 2)).trans hr_le_s)
  linarith

/-- Example 1 (`subfit.tex:972-977`): for a completely regular space `T`, the lattice
`TopologicalSpace.CompactOpens (PrimeSpectrum C(T, ℝ))` is join-subfit if and only if `T` is a
$P$-space. -/
theorem PrimeSpectrum.isJoinSubfit_compactOpens_continuousMap_iff_isPSpace
    (T : Type*) [TopologicalSpace T] [CompletelyRegularSpace T] :
    Order.IsJoinSubfit (CompactOpens (PrimeSpectrum C(T, ℝ))) ↔ TopologicalSpace.IsPSpace T := by
  refine ⟨fun hsub ↦ ?_, fun hP ↦ ?_⟩
  · have hdense : @Dense (PrimeSpectrum C(T, ℝ)) (patchTopology (PrimeSpectrum C(T, ℝ)))
        (closedPoints (PrimeSpectrum C(T, ℝ))) :=
      isJoinSubfit_compactOpens_iff_dense_closedPoints.mp hsub
    have hcl_eq : @closure (PrimeSpectrum C(T, ℝ)) (patchTopology (PrimeSpectrum C(T, ℝ)))
        (closedPoints (PrimeSpectrum C(T, ℝ))) = Set.univ :=
      @Dense.closure_eq (PrimeSpectrum C(T, ℝ)) (patchTopology (PrimeSpectrum C(T, ℝ))) _ hdense
    have hZ_univ : {𝔭 : PrimeSpectrum C(T, ℝ) | 𝔭.asIdeal.IsZIdeal} = Set.univ := by
      refine Set.eq_univ_of_subset ?_ hcl_eq
      exact (@IsClosed.closure_subset_iff (PrimeSpectrum C(T, ℝ))
        (patchTopology (PrimeSpectrum C(T, ℝ))) _ _
        (PrimeSpectrum.isClosed_patchTopology_setOf_isZIdeal T)).mpr
        (PrimeSpectrum.closedPoints_subset_setOf_isZIdeal T)
    exact PrimeSpectrum.isPSpace_of_forall_prime_isZIdeal fun 𝔭 ↦
      (Set.ext_iff.mp hZ_univ 𝔭).mpr trivial
  · have hvnr : Ring.IsVonNeumannRegular C(T, ℝ) :=
      ((TopologicalSpace.isPSpace_tfae_of_completelyRegularSpace T).out 1 4 rfl rfl).mp hP
    have hcp_univ : closedPoints (PrimeSpectrum C(T, ℝ)) = Set.univ := by
      refine Set.eq_univ_of_forall fun 𝔭 ↦ mem_closedPoints_iff.mpr ?_
      rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
      refine Ideal.isMaximal_iff.mpr
        ⟨fun h1 ↦ 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),
          fun J a h𝔭J ha𝔭 haJ ↦ ?_⟩
      obtain ⟨x, hx⟩ := hvnr.exists_mul_self a
      have hmem : a * (x * a - 1) ∈ 𝔭.asIdeal := by
        have hzero : a * (x * a - 1) = 0 := by linear_combination hx
        rw [hzero]; exact 𝔭.asIdeal.zero_mem
      have hxa : x * a - 1 ∈ 𝔭.asIdeal := (𝔭.isPrime.mem_or_mem hmem).resolve_left ha𝔭
      have h1J : 1 - x * a ∈ J := h𝔭J (neg_sub (x * a) 1 ▸ 𝔭.asIdeal.neg_mem hxa)
      exact sub_add_cancel 1 (x * a) ▸ J.add_mem h1J (J.mul_mem_left x haJ)
    refine isJoinSubfit_compactOpens_iff_dense_closedPoints.mpr ?_
    rw [hcp_univ]
    exact fun x ↦ @subset_closure (PrimeSpectrum C(T, ℝ)) (patchTopology _) Set.univ x trivial

/-- Example 1 (`subfit.tex:972-973`): for a completely regular space `T`,
`TopologicalSpace.CompactOpens (PrimeSpectrum C(T, ℝ))` is join-subfit if and only if
`C(T, ℝ)` is von Neumann regular. -/
theorem PrimeSpectrum.isJoinSubfit_compactOpens_continuousMap_iff_isVonNeumannRegular
    (T : Type*) [TopologicalSpace T] [CompletelyRegularSpace T] :
    Order.IsJoinSubfit (CompactOpens (PrimeSpectrum C(T, ℝ))) ↔
      Ring.IsVonNeumannRegular C(T, ℝ) :=
  (PrimeSpectrum.isJoinSubfit_compactOpens_continuousMap_iff_isPSpace T).trans
    ((TopologicalSpace.isPSpace_tfae_of_completelyRegularSpace T).out 1 4 rfl rfl)

end ContinuousMapSpectrumExample

section SemialgebraicSpectrumExample

open _root_.TopologicalSpace
open Papers.arxiv_2404_06071.TopologicalSpace

/-- Every compact open subset `U` of `PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n)` is
equal to a single principal basic open `PrimeSpectrum.basicOpen h` (`subfit.tex:982-983`). -/
theorem ContinuousMap.exists_basicOpen_eq_compactOpens_semialgebraic (n : ℕ)
    (U : CompactOpens (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n))) :
    ∃ h : ↥(ContinuousMap.semialgebraicSubring n),
      (U : Set (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n))) =
        (PrimeSpectrum.basicOpen h :
          Set (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n))) := by
  classical
  let R := ↥(ContinuousMap.semialgebraicSubring n)
  have hex : ∀ 𝔭 : ↥(U : Set (PrimeSpectrum R)),
      ∃ f : R, 𝔭.1 ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ∧
        (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) ⊆ (U : Set (PrimeSpectrum R)) :=
    fun 𝔭 ↦ by
      obtain ⟨S, hS, h𝔭S, hSU⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open 𝔭.2 U.isOpen
      rcases hS with ⟨f, rfl⟩
      exact ⟨f, h𝔭S, hSU⟩
  choose f_p hpf hfU using hex
  obtain ⟨s, hs⟩ := U.isCompact.elim_finite_subcover
    (fun 𝔭 : ↥(U : Set (PrimeSpectrum R)) ↦
      (PrimeSpectrum.basicOpen (f_p 𝔭) : Set (PrimeSpectrum R)))
    (fun _ ↦ PrimeSpectrum.isOpen_basicOpen)
    (fun 𝔭 h𝔭U ↦ Set.mem_iUnion.mpr ⟨⟨𝔭, h𝔭U⟩, hpf ⟨𝔭, h𝔭U⟩⟩)
  let I : Ideal R := Ideal.span (Set.range (fun 𝔭 : ↥s ↦ f_p 𝔭.1))
  have hIFG : I.FG := ⟨Finset.univ.image (fun 𝔭 : ↥s ↦ f_p 𝔭.1), by
    simp [I, Finset.coe_image, Set.image_univ]⟩
  obtain ⟨h, hrad⟩ := ContinuousMap.exists_radical_eq_radical_span_singleton hIFG
  refine ⟨h, Set.Subset.antisymm (fun 𝔭 h𝔭U ↦ ?_) (fun 𝔭 h𝔭h ↦ ?_)⟩
  · have hmem_union := hs h𝔭U
    simp only [Set.mem_iUnion] at hmem_union
    obtain ⟨q, hqs, h𝔭q⟩ := hmem_union
    change 𝔭 ∈ PrimeSpectrum.basicOpen (f_p q) at h𝔭q
    change 𝔭 ∈ PrimeSpectrum.basicOpen h
    rw [PrimeSpectrum.mem_basicOpen] at h𝔭q ⊢
    intro hh𝔭
    have hmem_rad : f_p q ∈ (Ideal.span ({h} : Set R)).radical := by
      rw [← hrad]
      exact Ideal.le_radical (Ideal.subset_span ⟨⟨q, hqs⟩, rfl⟩)
    obtain ⟨k, hfk⟩ := hmem_rad
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hfk
    have hpow_mem : f_p q ^ k ∈ 𝔭.asIdeal := hr ▸ Ideal.mul_mem_right r 𝔭.asIdeal hh𝔭
    exact h𝔭q (𝔭.isPrime.mem_of_pow_mem k hpow_mem)
  · change 𝔭 ∈ PrimeSpectrum.basicOpen h at h𝔭h
    rw [PrimeSpectrum.mem_basicOpen] at h𝔭h
    have hnot_I : ¬ I ≤ 𝔭.asIdeal := fun hI𝔭 ↦ by
      have hrad_le : I.radical ≤ 𝔭.asIdeal := 𝔭.isPrime.isRadical.radical_le_iff.mpr hI𝔭
      rw [hrad] at hrad_le
      exact h𝔭h (hrad_le (Ideal.le_radical (Ideal.subset_span rfl)))
    rw [Ideal.span_le, Set.not_subset] at hnot_I
    obtain ⟨_, ⟨⟨q, hqs⟩, rfl⟩, hfq_not⟩ := hnot_I
    exact hfU q ((PrimeSpectrum.mem_basicOpen (f_p q) 𝔭).mpr hfq_not)

/-- Example 2 (`subfit.tex:980-987`): in `PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n)`,
the closed points are dense for the patch topology. -/
theorem ContinuousMap.dense_patchTopology_closedPoints_primeSpectrum_semialgebraic (n : ℕ) :
    @Dense (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n))
      (patchTopology (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n)))
      (closedPoints (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n))) := by
  rw [dense_patchTopology_iff_forall_compactOpens_sdiff]
  intro U V ⟨𝔭, h𝔭U, h𝔭V⟩
  obtain ⟨g, hUg⟩ := ContinuousMap.exists_basicOpen_eq_compactOpens_semialgebraic n U
  obtain ⟨f, hVf⟩ := ContinuousMap.exists_basicOpen_eq_compactOpens_semialgebraic n V
  rw [hUg] at h𝔭U
  rw [hVf] at h𝔭V
  change 𝔭 ∈ PrimeSpectrum.basicOpen g at h𝔭U
  change 𝔭 ∉ PrimeSpectrum.basicOpen f at h𝔭V
  rw [PrimeSpectrum.mem_basicOpen] at h𝔭U h𝔭V
  push Not at h𝔭V
  obtain ⟨a, ha_cl, hfa, hga⟩ :=
    ContinuousMap.exists_semialgebraicPointPrime_of_mem_notMem h𝔭V h𝔭U
  refine ⟨ContinuousMap.semialgebraicPointPrime a, ⟨?_, ?_⟩, ha_cl⟩
  · rw [hUg]
    exact (PrimeSpectrum.mem_basicOpen g _).mpr hga
  · rw [hVf]
    exact fun hnot ↦ ((PrimeSpectrum.mem_basicOpen f _).mp hnot) hfa

/-- Example 2 (`subfit.tex:980-981`): for every `n : ℕ`, the lattice of compact open subsets of
`PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n)` is join-subfit. -/
theorem ContinuousMap.isJoinSubfit_compactOpens_primeSpectrum_semialgebraic (n : ℕ) :
    Order.IsJoinSubfit
      (CompactOpens (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n))) :=
  isJoinSubfit_compactOpens_iff_dense_closedPoints.mpr
    (ContinuousMap.dense_patchTopology_closedPoints_primeSpectrum_semialgebraic n)

/-- Example 2 on `EuclideanSpace ℝ (Fin n)`: the lattice of compact open subsets of
`PrimeSpectrum ↥(ContinuousMap.semialgebraicEuclideanSubring n)` is join-subfit. -/
theorem ContinuousMap.isJoinSubfit_compactOpens_primeSpectrum_semialgebraicEuclidean (n : ℕ) :
    Order.IsJoinSubfit
      (CompactOpens (PrimeSpectrum ↥(ContinuousMap.semialgebraicEuclideanSubring n))) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (ContinuousMap.semialgebraicEuclideanRingEquiv n)
  let iso : CompactOpens (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n)) ≃o
      CompactOpens (PrimeSpectrum ↥(ContinuousMap.semialgebraicEuclideanSubring n)) :=
    { toFun := fun U ↦ U.map e e.continuous e.isOpenMap
      invFun := fun W ↦ W.map e.symm e.symm.continuous e.symm.isOpenMap
      left_inv := fun U ↦ CompactOpens.ext (by ext x; simp [e])
      right_inv := fun W ↦ CompactOpens.ext (by ext y; simp [e])
      map_rel_iff' := fun {U W} ↦ by
        change (e '' (U : Set (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n)))) ⊆
            (e '' (W : Set (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n)))) ↔
          (U : Set (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n))) ⊆
            (W : Set (PrimeSpectrum ↥(ContinuousMap.semialgebraicSubring n)))
        exact Set.image_subset_image_iff e.injective }
  exact (PaperLib.OrderIso.isJoinSubfit_iff iso).mp
    (ContinuousMap.isJoinSubfit_compactOpens_primeSpectrum_semialgebraic n)

end SemialgebraicSpectrumExample

/-! ### 4. Topological perspective on Theorem 2.1 -/

namespace TopologicalSpace

open _root_.TopologicalSpace

section SubspaceCompactOpensAndPropertyStar

variable {X : Type*} [TopologicalSpace X]

instance CompactOpens.instT0Space [T0Space X] (O : CompactOpens X) : T0Space (O : Set X) :=
  Subtype.t0Space

instance CompactOpens.instCompactSpace (O : CompactOpens X) : CompactSpace (O : Set X) :=
  isCompact_iff_compactSpace.mp O.isCompact

/-- Restriction of a compact open `B ⊆ O` to a compact open of the subspace `(O : Set X)`. -/
def compactOpensSubtypeOfSubset {O : CompactOpens X} {B : CompactOpens X}
    (hBO : (B : Set X) ⊆ (O : Set X)) : CompactOpens (O : Set X) :=
  ⟨⟨Subtype.val ⁻¹' (B : Set X),
    (O.isOpen.isOpenEmbedding_subtypeVal.isCompact_preimage_iff
      (by simpa [Subtype.range_coe_subtype] using hBO)).mpr
      (by simpa [Set.inter_eq_right.mpr hBO] using B.isCompact)⟩,
    B.isOpen.preimage continuous_subtype_val⟩

/-- Every compact open subset `O : CompactOpens X` of a compactly based space `X` is itself
compactly based in the subspace topology. -/
instance CompactOpens.instIsCompactlyBasedSpace [IsCompactlyBasedSpace X] (O : CompactOpens X) :
    IsCompactlyBasedSpace (O : Set X) := by
  refine IsCompactlyBasedSpace.mk
    (isTopologicalBasis_of_isOpen_of_nhds
      (fun _ ⟨K, hK⟩ ↦ hK ▸ @CompactOpens.isOpen (O : Set X) _ K) fun x U hxU hUo ↦ ?_)
  have hval_open : IsOpen (Subtype.val '' U) :=
    O.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U hUo
  obtain ⟨B, hxB, hBU⟩ :=
    IsCompactlyBasedSpace.exists_compactOpens_subset_of_mem_open
      (⟨x, hxU, rfl⟩ : x.1 ∈ Subtype.val '' U) hval_open
  have hBO : (B : Set X) ⊆ (O : Set X) := hBU.trans (Subtype.coe_image_subset (O : Set X) U)
  let K : CompactOpens (O : Set X) := compactOpensSubtypeOfSubset hBO
  refine ⟨(K : Set (O : Set X)), ⟨K, rfl⟩, hxB, fun y hy ↦ ?_⟩
  obtain ⟨z, hzU, hzy⟩ := hBU hy
  exact Subtype.ext hzy ▸ hzU

/-- Canonical order isomorphism `CompactOpens (O : Set X) ≃o Set.Iic O` for `O : CompactOpens X`. -/
def compactOpensSubtypeOrderIsoIic (O : CompactOpens X) :
    CompactOpens (O : Set X) ≃o Set.Iic O where
  toFun K :=
    ⟨K.map Subtype.val continuous_subtype_val O.isOpen.isOpenEmbedding_subtypeVal.isOpenMap,
      Subtype.coe_image_subset (O : Set X) K⟩
  invFun L := compactOpensSubtypeOfSubset L.2
  left_inv K := CompactOpens.ext (Set.preimage_image_eq _ Subtype.val_injective)
  right_inv L := by
    have hsub_range : ((L.1 : CompactOpens X) : Set X) ⊆ Set.range ((↑) : ↥(O : Set X) → X) := by
      rw [Subtype.range_coe_subtype]
      exact L.2
    exact Subtype.ext (CompactOpens.ext (Set.image_preimage_eq_of_subset hsub_range))
  map_rel_iff' {K₁ K₂} := by
    change (Subtype.val '' (K₁ : Set (O : Set X))) ⊆ (Subtype.val '' (K₂ : Set (O : Set X))) ↔
      (K₁ : Set (O : Set X)) ⊆ (K₂ : Set (O : Set X))
    exact Set.image_subset_image_iff Subtype.val_injective

/-- Unfolding equation for `TopologicalSpace.compactOpensSubtypeOrderIsoIic`. -/
lemma compactOpensSubtypeOrderIsoIic_def (O : CompactOpens X) (K : CompactOpens (O : Set X)) :
    ((compactOpensSubtypeOrderIsoIic O K : Set.Iic O).1 : Set X) =
      Subtype.val '' (K : Set (O : Set X)) := by
  unfold compactOpensSubtypeOrderIsoIic
  rfl

theorem coe_compactOpensSubtypeOrderIsoIic_apply (O : CompactOpens X)
    (K : CompactOpens (O : Set X)) :
    ((compactOpensSubtypeOrderIsoIic O K : Set.Iic O).1 : Set X) =
      Subtype.val '' (K : Set (O : Set X)) := by
  unfold compactOpensSubtypeOrderIsoIic
  rfl

/-- An element `O : CompactOpens X` of a compactly based $T_0$-space `X` is join-subfit in
`CompactOpens X` if and only if `closedPoints (O : Set X)` is patch-dense in `(O : Set X)`. -/
theorem isJoinSubfitElem_compactOpens_iff_dense_closedPoints [T0Space X]
    [IsCompactlyBasedSpace X] (O : CompactOpens X) :
    Order.IsJoinSubfitElem O ↔ @Dense (O : Set X) (patchTopology (O : Set X))
      (closedPoints (O : Set X)) := by
  rw [Order.isJoinSubfitElem_iff_isJoinSubfit_Iic,
    ← PaperLib.OrderIso.isJoinSubfit_iff (compactOpensSubtypeOrderIsoIic O),
    isJoinSubfit_compactOpens_iff_dense_closedPoints]

variable (X) in
/-- Property `(*)` (`subfit.tex:1002-1003`): whenever `O₁ ≤ O₂` in `CompactOpens X`, for every
patch-open subset `C` of `O₂`, `C ∩ O₁` is either empty or has nonempty interior in the patch
topology of `O₁`. -/
@[expose] def HasPatchSubspaceOpenCondition : Prop :=
  ∀ ⦃O₁ O₂ : CompactOpens X⦄ (hO : O₁ ≤ O₂) ⦃C : Set (O₂ : Set X)⦄,
    @IsOpen (O₂ : Set X) (patchTopology (O₂ : Set X)) C →
      let C₁ : Set (O₁ : Set X) := {x | ⟨x.1, hO x.2⟩ ∈ C}
      C₁ = ∅ ∨ (@interior (O₁ : Set X) (patchTopology (O₁ : Set X)) C₁).Nonempty

variable (X) in
/-- Unfolding equation for `TopologicalSpace.HasPatchSubspaceOpenCondition`. -/
lemma hasPatchSubspaceOpenCondition_def :
    HasPatchSubspaceOpenCondition X =
      (∀ ⦃O₁ O₂ : CompactOpens X⦄ (hO : O₁ ≤ O₂) ⦃C : Set (O₂ : Set X)⦄,
        @IsOpen (O₂ : Set X) (patchTopology (O₂ : Set X)) C →
          let C₁ : Set (O₁ : Set X) := {x | ⟨x.1, hO x.2⟩ ∈ C}
          C₁ = ∅ ∨ (@interior (O₁ : Set X) (patchTopology (O₁ : Set X)) C₁).Nonempty) := rfl

@[grind =] theorem hasPatchSubspaceOpenCondition_iff :
    HasPatchSubspaceOpenCondition X ↔
      ∀ ⦃O₁ O₂ : CompactOpens X⦄ (hO : O₁ ≤ O₂) ⦃C : Set (O₂ : Set X)⦄,
        @IsOpen (O₂ : Set X) (patchTopology (O₂ : Set X)) C →
          let C₁ : Set (O₁ : Set X) := {x | ⟨x.1, hO x.2⟩ ∈ C}
          C₁ = ∅ ∨ (@interior (O₁ : Set X) (patchTopology (O₁ : Set X)) C₁).Nonempty := Iff.rfl

/-- Every quasi-separated space `X` (in particular every spectral space `X`) satisfies property
`(*)` (`TopologicalSpace.HasPatchSubspaceOpenCondition X`), because the inclusion `(O₁ : Set X) →
(O₂ : Set X)` is continuous for the patch topologies. -/
theorem hasPatchSubspaceOpenCondition_of_quasiSeparatedSpace [QuasiSeparatedSpace X] :
    HasPatchSubspaceOpenCondition X := by
  intro O₁ O₂ hO C hCo
  let ι : ↥(O₁ : Set X) → ↥(O₂ : Set X) := fun x ↦ ⟨Subtype.val x, hO (Subtype.property x)⟩
  have hι_cont : @Continuous ↥(O₁ : Set X) ↥(O₂ : Set X)
      (patchTopology ↥(O₁ : Set X)) (patchTopology ↥(O₂ : Set X)) ι := by
    rw [@patchTopology_def ↥(O₂ : Set X) _]
    refine (@continuous_generateFrom_iff (α := ↥(O₁ : Set X)) (β := ↥(O₂ : Set X))
      (t := patchTopology ↥(O₁ : Set X)) (b := patchSubbasis ↥(O₂ : Set X)) (f := ι)).mpr ?_
    rintro _ ⟨A, B, rfl⟩
    let A₂ : CompactOpens X := (compactOpensSubtypeOrderIsoIic O₂ A).1
    let B₂ : CompactOpens X := (compactOpensSubtypeOrderIsoIic O₂ B).1
    let A₁ : CompactOpens ↥(O₁ : Set X) :=
      (compactOpensSubtypeOrderIsoIic O₁).symm ⟨O₁ ⊓ A₂, (inf_le_left : O₁ ⊓ A₂ ≤ O₁)⟩
    let B₁ : CompactOpens ↥(O₁ : Set X) :=
      (compactOpensSubtypeOrderIsoIic O₁).symm ⟨O₁ ⊓ B₂, (inf_le_left : O₁ ⊓ B₂ ≤ O₁)⟩
    have hpre : ι ⁻¹' ((A : Set ↥(O₂ : Set X)) \ (B : Set ↥(O₂ : Set X))) =
        (A₁ : Set ↥(O₁ : Set X)) \ (B₁ : Set ↥(O₁ : Set X)) := by
      ext x
      have hA_iff : x ∈ (A₁ : Set ↥(O₁ : Set X)) ↔ ι x ∈ (A : Set ↥(O₂ : Set X)) := by
        change Subtype.val x ∈ (O₁ : Set X) ∩ (Subtype.val '' (A : Set ↥(O₂ : Set X))) ↔ _
        simp only [Set.mem_inter_iff, Subtype.property x, true_and, Set.mem_image, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hA⟩ ↦ hA, fun hA ↦ ⟨Subtype.property (ι x), hA⟩⟩
      have hB_iff : x ∈ (B₁ : Set ↥(O₁ : Set X)) ↔ ι x ∈ (B : Set ↥(O₂ : Set X)) := by
        change Subtype.val x ∈ (O₁ : Set X) ∩ (Subtype.val '' (B : Set ↥(O₂ : Set X))) ↔ _
        simp only [Set.mem_inter_iff, Subtype.property x, true_and, Set.mem_image, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hB⟩ ↦ hB, fun hB ↦ ⟨Subtype.property (ι x), hB⟩⟩
      simp [hA_iff, hB_iff]
    rw [hpre]
    exact isOpen_patchTopology_sdiff A₁ B₁
  have hC₁_open : @IsOpen ↥(O₁ : Set X) (patchTopology ↥(O₁ : Set X)) (ι ⁻¹' C) :=
    @Continuous.isOpen_preimage ↥(O₁ : Set X) ↥(O₂ : Set X)
      (patchTopology ↥(O₁ : Set X)) (patchTopology ↥(O₂ : Set X)) ι hι_cont C hCo
  have hC₁_eq : ({x : ↥(O₁ : Set X) | ⟨x.1, hO x.2⟩ ∈ C} : Set ↥(O₁ : Set X)) = ι ⁻¹' C := rfl
  dsimp only
  rw [hC₁_eq, @IsOpen.interior_eq ↥(O₁ : Set X) (patchTopology ↥(O₁ : Set X)) (ι ⁻¹' C) hC₁_open]
  exact Set.eq_empty_or_nonempty (ι ⁻¹' C)

/-- Every spectral space `X` satisfies property `(*)`. -/
theorem hasPatchSubspaceOpenCondition_of_spectralSpace [SpectralSpace X] :
    HasPatchSubspaceOpenCondition X :=
  hasPatchSubspaceOpenCondition_of_quasiSeparatedSpace

end SubspaceCompactOpensAndPropertyStar

section TopologicalProofTheorem21

variable {X : Type*} [TopologicalSpace X]

private lemma mem_closedPoints_sup_of_notMem_left {U V : CompactOpens X}
    {v : (V : Set X)} (hv : v ∈ closedPoints (V : Set X)) (hvU : v.1 ∉ (U : Set X)) :
    (⟨v.1, Or.inr v.2⟩ : ((U ⊔ V : CompactOpens X) : Set X)) ∈
      closedPoints ((U ⊔ V : CompactOpens X) : Set X) := by
  rw [mem_closedPoints_iff] at hv ⊢
  obtain ⟨F, hFcl, hFv⟩ := isClosed_induced_iff.mp hv
  rw [isClosed_induced_iff]
  refine ⟨F ∩ (U : Set X)ᶜ, hFcl.inter U.isOpen.isClosed_compl, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hyF, hyU⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hyV : y.1 ∈ (V : Set X) := (y.2).resolve_left hyU
    have hy_eq : (⟨y.1, hyV⟩ : (V : Set X)) = v := by
      rw [← Set.mem_singleton_iff, ← hFv]
      exact hyF
    exact Subtype.ext (show y.1 = v.1 from congrArg Subtype.val hy_eq)
  · subst hy
    have hvF : v ∈ Subtype.val ⁻¹' F := hFv.symm ▸ Set.mem_singleton v
    exact ⟨hvF, hvU⟩

private lemma mem_closedPoints_sup_of_notMem_right {U V : CompactOpens X}
    {u : (U : Set X)} (hu : u ∈ closedPoints (U : Set X)) (huV : u.1 ∉ (V : Set X)) :
    (⟨u.1, Or.inl u.2⟩ : ((U ⊔ V : CompactOpens X) : Set X)) ∈
      closedPoints ((U ⊔ V : CompactOpens X) : Set X) := by
  rw [mem_closedPoints_iff] at hu ⊢
  obtain ⟨F, hFcl, hFu⟩ := isClosed_induced_iff.mp hu
  rw [isClosed_induced_iff]
  refine ⟨F ∩ (V : Set X)ᶜ, hFcl.inter V.isOpen.isClosed_compl, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hyF, hyV⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hyU : y.1 ∈ (U : Set X) := (y.2).resolve_right hyV
    have hy_eq : (⟨y.1, hyU⟩ : (U : Set X)) = u := by
      rw [← Set.mem_singleton_iff, ← hFu]
      exact hyF
    exact Subtype.ext (show y.1 = u.1 from congrArg Subtype.val hy_eq)
  · subst hy
    have huF : u ∈ Subtype.val ⁻¹' F := hFu.symm ▸ Set.mem_singleton u
    exact ⟨huF, huV⟩

private lemma mem_closedPoints_sup_of_mem_both {U V : CompactOpens X}
    {u : (U : Set X)} (huU : u ∈ closedPoints (U : Set X))
    {huV_mem : u.1 ∈ (V : Set X)}
    (huV : (⟨u.1, huV_mem⟩ : (V : Set X)) ∈ closedPoints (V : Set X)) :
    (⟨u.1, Or.inl u.2⟩ : ((U ⊔ V : CompactOpens X) : Set X)) ∈
      closedPoints ((U ⊔ V : CompactOpens X) : Set X) := by
  rw [mem_closedPoints_iff] at huU huV ⊢
  obtain ⟨FU, hFUcl, hFUu⟩ := isClosed_induced_iff.mp huU
  obtain ⟨FV, hFVcl, hFVv⟩ := isClosed_induced_iff.mp huV
  rw [isClosed_induced_iff]
  refine ⟨(FU ∪ (U : Set X)ᶜ) ∩ (FV ∪ (V : Set X)ᶜ),
    (hFUcl.union U.isOpen.isClosed_compl).inter (hFVcl.union V.isOpen.isClosed_compl), ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hy1, hy2⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rcases y.2 with hyU | hyV
    · have hyFU : y.1 ∈ FU := hy1.resolve_right fun h ↦ h hyU
      have hy_eq : (⟨y.1, hyU⟩ : (U : Set X)) = u := by
        rw [← Set.mem_singleton_iff, ← hFUu]
        exact hyFU
      exact Subtype.ext (show y.1 = u.1 from congrArg Subtype.val hy_eq)
    · have hyFV : y.1 ∈ FV := hy2.resolve_right fun h ↦ h hyV
      have hy_eq : (⟨y.1, hyV⟩ : (V : Set X)) = ⟨u.1, huV_mem⟩ := by
        rw [← Set.mem_singleton_iff, ← hFVv]
        exact hyFV
      exact Subtype.ext (show y.1 = u.1 from congrArg Subtype.val hy_eq)
  · subst hy
    have huFU : u ∈ Subtype.val ⁻¹' FU := hFUu.symm ▸ Set.mem_singleton u
    have huFV : (⟨u.1, huV_mem⟩ : (V : Set X)) ∈ Subtype.val ⁻¹' FV :=
      hFVv.symm ▸ Set.mem_singleton _
    exact ⟨Or.inl huFU, Or.inl huFV⟩

private lemma dense_patchTopology_closedPoints_sup_aux [T0Space X]
    [IsCompactlyBasedSpace X]
    (hstar : HasPatchSubspaceOpenCondition X) {U V : CompactOpens X}
    (hU : @Dense (U : Set X) (patchTopology (U : Set X)) (closedPoints (U : Set X)))
    (hV : @Dense (V : Set X) (patchTopology (V : Set X)) (closedPoints (V : Set X)))
    {C : Set ((U ⊔ V : CompactOpens X) : Set X)}
    (hCo : @IsOpen ((U ⊔ V : CompactOpens X) : Set X)
      (patchTopology ((U ⊔ V : CompactOpens X) : Set X)) C)
    (hCV_ne : ({x : (V : Set X) | ⟨x.1, Or.inr x.2⟩ ∈ C}).Nonempty) :
    (C ∩ closedPoints ((U ⊔ V : CompactOpens X) : Set X)).Nonempty := by
  classical
  rw [hasPatchSubspaceOpenCondition_iff] at hstar
  let UV : CompactOpens X := U ⊔ V
  let CV : Set (V : Set X) := {x : (V : Set X) | ⟨x.1, Or.inr x.2⟩ ∈ C}
  have hIV_ne : (@interior (V : Set X) (patchTopology (V : Set X)) CV).Nonempty := by
    rcases hstar (le_sup_right : V ≤ UV) (C := C) hCo with hempty | hne
    · exact False.elim (hCV_ne.ne_empty hempty)
    · exact hne
  obtain ⟨v, hv_int, hv_cp⟩ :=
    @Dense.inter_open_nonempty (V : Set X) (patchTopology (V : Set X)) _ hV
      (@interior (V : Set X) (patchTopology (V : Set X)) CV)
      (@isOpen_interior _ (patchTopology _) CV) hIV_ne
  have hvC : (⟨v.1, Or.inr v.2⟩ : (UV : Set X)) ∈ C :=
    @interior_subset (V : Set X) (patchTopology (V : Set X)) CV v hv_int
  by_cases hvU : v.1 ∈ (U : Set X)
  · let ιV : ↥(V : Set X) → ↥(UV : Set X) := fun x ↦ ⟨x.1, Or.inr x.2⟩
    let K_V : Set (V : Set X) := closedPoints (V : Set X) \ {x : (V : Set X) | x.1 ∈ (U : Set X)}
    have hK_Vcomp : IsCompact K_V :=
      (isCompact_iff_compactSpace.mpr compactSpace_closedPoints).diff
        (U.isOpen.preimage continuous_subtype_val)
    let K_UV : Set (UV : Set X) := ιV '' K_V
    have hK_UVcomp : IsCompact K_UV := hK_Vcomp.image (continuous_subtype_val.subtype_mk _)
    let O_UV : Set (UV : Set X) := Subtype.val ⁻¹' (closure ({v.1} : Set X))ᶜ
    have hO_UVo : IsOpen O_UV := isClosed_closure.isOpen_compl.preimage continuous_subtype_val
    have hK_UV_sub : K_UV ⊆ O_UV := by
      rintro _ ⟨y', ⟨hy'_cp, hy'_notU⟩, rfl⟩ hy_cl
      have hv_spec : v.1 ⤳ y'.1 := specializes_iff_mem_closure.mpr hy_cl
      have hv_spec_V : v ⤳ y' := (Topology.IsInducing.subtypeVal.specializes_iff).mp hv_spec
      have hy'_cl_V : y' ∈ closure ({v} : Set (V : Set X)) :=
        specializes_iff_mem_closure.mp hv_spec_V
      have hv_cl_V : IsClosed ({v} : Set (V : Set X)) := mem_closedPoints_iff.mp hv_cp
      rw [hv_cl_V.closure_eq, Set.mem_singleton_iff] at hy'_cl_V
      exact hy'_notU (hy'_cl_V ▸ hvU)
    have hexW : ∀ y : ↥K_UV,
        ∃ W : CompactOpens (UV : Set X), y.1 ∈ W ∧ (W : Set (UV : Set X)) ⊆ O_UV :=
      fun y ↦ IsCompactlyBasedSpace.exists_compactOpens_subset_of_mem_open (hK_UV_sub y.2) hO_UVo
    choose W_y hyWy hWy_sub using hexW
    obtain ⟨s, hs⟩ := hK_UVcomp.elim_finite_subcover
      (fun y : ↥K_UV ↦ (W_y y : Set (UV : Set X)))
      (fun y ↦ (W_y y).isOpen) (fun y hyK ↦ Set.mem_iUnion.mpr ⟨⟨y, hyK⟩, hyWy ⟨y, hyK⟩⟩)
    let W_UV : CompactOpens (UV : Set X) := s.sup W_y
    have hKW_UV : K_UV ⊆ (W_UV : Set (UV : Set X)) := fun y hyK ↦ by
      have hyU := hs hyK
      simp only [W_UV, CompactOpens.coe_finsetSup]
      exact hyU
    have hW_UV_sub : (W_UV : Set (UV : Set X)) ⊆ O_UV := by
      intro y hyW
      simp only [W_UV, CompactOpens.coe_finsetSup, Set.mem_iUnion] at hyW
      obtain ⟨z, _, hyWz⟩ := hyW
      exact hWy_sub z hyWz
    have hv_notW : (⟨v.1, Or.inr v.2⟩ : (UV : Set X)) ∉ (W_UV : Set (UV : Set X)) :=
      fun hvW ↦ hW_UV_sub hvW (subset_closure (Set.mem_singleton v.1))
    let C' : Set (UV : Set X) := C \ (W_UV : Set (UV : Set X))
    have hC'o : @IsOpen (UV : Set X) (patchTopology (UV : Set X)) C' := by
      have hcompl_eq : (W_UV : Set (UV : Set X))ᶜ =
          ((⊤ : CompactOpens (UV : Set X)) : Set (UV : Set X)) \ (W_UV : Set (UV : Set X)) := by
        ext z; simp
      have hWc_open :
          @IsOpen (UV : Set X) (patchTopology (UV : Set X)) (W_UV : Set (UV : Set X))ᶜ :=
        hcompl_eq ▸ isOpen_patchTopology_sdiff ⊤ W_UV
      exact @IsOpen.inter (UV : Set X) (patchTopology (UV : Set X)) C (W_UV : Set (UV : Set X))ᶜ
        hCo hWc_open
    let C'_U : Set (U : Set X) := {x : (U : Set X) | ⟨x.1, Or.inl x.2⟩ ∈ C'}
    have hC'_Une : C'_U.Nonempty := ⟨⟨v.1, hvU⟩, hvC, hv_notW⟩
    have hIU_ne : (@interior (U : Set X) (patchTopology (U : Set X)) C'_U).Nonempty := by
      rcases hstar (le_sup_left : U ≤ UV) (C := C') hC'o with hempty | hne
      · exact False.elim (hC'_Une.ne_empty hempty)
      · exact hne
    obtain ⟨u, hu_int, hu_cp⟩ :=
      @Dense.inter_open_nonempty (U : Set X) (patchTopology (U : Set X)) _ hU
        (@interior (U : Set X) (patchTopology (U : Set X)) C'_U)
        (@isOpen_interior _ (patchTopology _) C'_U) hIU_ne
    have huC' : (⟨u.1, Or.inl u.2⟩ : (UV : Set X)) ∈ C' :=
      @interior_subset (U : Set X) (patchTopology (U : Set X)) C'_U u hu_int
    have huC : (⟨u.1, Or.inl u.2⟩ : (UV : Set X)) ∈ C := huC'.1
    have hu_notW : (⟨u.1, Or.inl u.2⟩ : (UV : Set X)) ∉ (W_UV : Set (UV : Set X)) := huC'.2
    by_cases huV : u.1 ∈ (V : Set X)
    · let u_V : (V : Set X) := ⟨u.1, huV⟩
      by_cases huV_cp : u_V ∈ closedPoints (V : Set X)
      · exact ⟨⟨u.1, Or.inl u.2⟩, huC, mem_closedPoints_sup_of_mem_both hu_cp huV_cp⟩
      · obtain ⟨w, hw_cl, hw_cp⟩ :=
          nonempty_inter_closedPoints_of_isClosed
            (isClosed_closure (s := ({u_V} : Set (V : Set X))))
            ⟨u_V, subset_closure (Set.mem_singleton u_V)⟩
        have hwu : w ≠ u_V := fun hweq ↦ huV_cp (hweq ▸ hw_cp)
        have huw_spec_V : u_V ⤳ w := specializes_iff_mem_closure.mpr hw_cl
        have huw_spec : (u : X) ⤳ (w : X) :=
          specializes_iff_mem_closure.mpr (by
            have hw_cl_X : (w : X) ∈ Subtype.val '' closure ({u_V} : Set (V : Set X)) :=
              ⟨w, hw_cl, rfl⟩
            simpa [u_V] using image_closure_subset_closure_image continuous_subtype_val hw_cl_X)
        have hw_notU : w.1 ∉ (U : Set X) := by
          intro hwU
          let w_U : (U : Set X) := ⟨w.1, hwU⟩
          have huw_spec_U : u ⤳ w_U :=
            specializes_iff_mem_closure.mpr (by
              rw [closure_subtype, Set.image_singleton]
              exact specializes_iff_mem_closure.mp huw_spec)
          have hw_cl_U : w_U ∈ closure ({u} : Set (U : Set X)) :=
            specializes_iff_mem_closure.mp huw_spec_U
          have hu_cl_U : IsClosed ({u} : Set (U : Set X)) := mem_closedPoints_iff.mp hu_cp
          rw [hu_cl_U.closure_eq, Set.mem_singleton_iff] at hw_cl_U
          exact hwu (Subtype.ext (show w.1 = u.1 from congrArg Subtype.val hw_cl_U))
        have hwW : (⟨w.1, Or.inr w.2⟩ : (UV : Set X)) ∈ (W_UV : Set (UV : Set X)) :=
          hKW_UV ⟨w, ⟨hw_cp, hw_notU⟩, rfl⟩
        have huw_spec_UV :
            (⟨u.1, Or.inl u.2⟩ : (UV : Set X)) ⤳ (⟨w.1, Or.inr w.2⟩ : (UV : Set X)) :=
          (Topology.IsInducing.subtypeVal.specializes_iff).mp huw_spec
        have huW : (⟨u.1, Or.inl u.2⟩ : (UV : Set X)) ∈ (W_UV : Set (UV : Set X)) :=
          huw_spec_UV.mem_open W_UV.isOpen hwW
        exact False.elim (hu_notW huW)
    · exact ⟨⟨u.1, Or.inl u.2⟩, huC, mem_closedPoints_sup_of_notMem_right hu_cp huV⟩
  · exact ⟨⟨v.1, Or.inr v.2⟩, hvC, mem_closedPoints_sup_of_notMem_left hv_cp hvU⟩

/-- Direct topological proof (`subfit.tex:1007-1023`, Footnote 10): in a compactly based
$T_0$-space `X` satisfying `(*)`, if `U, V : CompactOpens X` have `closedPoints U` patch-dense
in `U` and `closedPoints V` patch-dense in `V`, then `closedPoints (U ⊔ V)` is patch-dense in
`U ⊔ V`. -/
theorem dense_patchTopology_closedPoints_sup [T0Space X]
    [IsCompactlyBasedSpace X]
    (hstar : HasPatchSubspaceOpenCondition X) {U V : CompactOpens X}
    (hU : @Dense (U : Set X) (patchTopology (U : Set X)) (closedPoints (U : Set X)))
    (hV : @Dense (V : Set X) (patchTopology (V : Set X)) (closedPoints (V : Set X))) :
    @Dense ((U ⊔ V : CompactOpens X) : Set X)
      (patchTopology ((U ⊔ V : CompactOpens X) : Set X))
      (closedPoints ((U ⊔ V : CompactOpens X) : Set X)) := by
  refine (@dense_iff_inter_open ((U ⊔ V : CompactOpens X) : Set X)
    (patchTopology ((U ⊔ V : CompactOpens X) : Set X))
    (closedPoints ((U ⊔ V : CompactOpens X) : Set X))).mpr fun C hCo ⟨x, hxC⟩ ↦ ?_
  rcases x.2 with hxU | hxV
  · have hCU_ne : ({y : (U : Set X) | ⟨y.1, Or.inl y.2⟩ ∈ C}).Nonempty := ⟨⟨x.1, hxU⟩, hxC⟩
    let e : ((V ⊔ U : CompactOpens X) : Set X) ≃ₜ ((U ⊔ V : CompactOpens X) : Set X) :=
      Homeomorph.setCongr (by rw [sup_comm])
    have he_cont : @Continuous ((V ⊔ U : CompactOpens X) : Set X)
        ((U ⊔ V : CompactOpens X) : Set X)
        (patchTopology ((V ⊔ U : CompactOpens X) : Set X))
        (patchTopology ((U ⊔ V : CompactOpens X) : Set X)) e := by
      rw [@patchTopology_def ((U ⊔ V : CompactOpens X) : Set X) _]
      refine (@continuous_generateFrom_iff (f := e)).mpr ?_
      rintro _ ⟨A, B, rfl⟩
      let A' : CompactOpens ((V ⊔ U : CompactOpens X) : Set X) :=
        A.map e.symm e.symm.continuous e.symm.isOpenMap
      let B' : CompactOpens ((V ⊔ U : CompactOpens X) : Set X) :=
        B.map e.symm e.symm.continuous e.symm.isOpenMap
      have hpre : e ⁻¹' ((A : Set _) \ (B : Set _)) = (A' : Set _) \ (B' : Set _) := by
        ext z
        simp only [A', B', Set.mem_preimage, Set.mem_sdiff, CompactOpens.coe_map, Set.mem_image,
          e.symm_apply_eq, exists_eq_right]
      rw [hpre]
      exact isOpen_patchTopology_sdiff A' B'
    have heCo : @IsOpen ((V ⊔ U : CompactOpens X) : Set X)
        (patchTopology ((V ⊔ U : CompactOpens X) : Set X)) (e ⁻¹' C) :=
      @Continuous.isOpen_preimage ((V ⊔ U : CompactOpens X) : Set X)
        ((U ⊔ V : CompactOpens X) : Set X)
        (patchTopology ((V ⊔ U : CompactOpens X) : Set X))
        (patchTopology ((U ⊔ V : CompactOpens X) : Set X)) e he_cont C hCo
    obtain ⟨y, hyC, hy_cp⟩ := dense_patchTopology_closedPoints_sup_aux hstar hV hU heCo hCU_ne
    refine ⟨e y, hyC, ?_⟩
    rw [mem_closedPoints_iff] at hy_cp ⊢
    simpa using e.isClosed_image.mpr hy_cp
  · exact dense_patchTopology_closedPoints_sup_aux hstar hU hV hCo ⟨⟨x.1, hxV⟩, hxC⟩

/-- In every spectral space `X`, the join `U ⊔ V` of two join-subfit compact opens is
join-subfit (`subfit.tex:991-993`). -/
theorem SpectralSpace.isJoinSubfitElem_sup_compactOpens [SpectralSpace X]
    {U V : CompactOpens X} (hU : Order.IsJoinSubfitElem U) (hV : Order.IsJoinSubfitElem V) :
    Order.IsJoinSubfitElem (U ⊔ V) := by
  rw [isJoinSubfitElem_compactOpens_iff_dense_closedPoints] at hU hV ⊢
  exact dense_patchTopology_closedPoints_sup
    hasPatchSubspaceOpenCondition_of_spectralSpace hU hV

/-- Topological proof of Theorem 2.1 for compact open lattices (`subfit.tex:991-993`): in every
spectral space `X`, `{U : CompactOpens X | Order.IsJoinSubfitElem U}` is an order ideal of
`TopologicalSpace.CompactOpens X`. -/
theorem SpectralSpace.isIdeal_setOf_isJoinSubfitElem_compactOpens [SpectralSpace X] :
    Order.IsIdeal {U : CompactOpens X | Order.IsJoinSubfitElem U} where
  IsLowerSet :=
    have : Order.IsDistribSup (CompactOpens X) :=
      { exists_sup_eq_of_le_sup := fun {a b c} hcab ↦
          ⟨c ⊓ a, c ⊓ b, inf_le_right, inf_le_right,
            CompactOpens.ext (Set.ext fun _ ↦
              ⟨fun hx ↦ (hcab hx).elim (fun ha ↦ Or.inl ⟨hx, ha⟩) (fun hb ↦ Or.inr ⟨hx, hb⟩),
               fun hx ↦ hx.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩)⟩ }
    Order.isLowerSet_isJoinSubfitElem (CompactOpens X)
  Nonempty := ⟨⊥, Order.isJoinSubfitElem_bot⟩
  Directed _ hU _ hV :=
    ⟨_, SpectralSpace.isJoinSubfitElem_sup_compactOpens hU hV, le_sup_left, le_sup_right⟩

end TopologicalProofTheorem21

end TopologicalSpace

section GratzerStoneTheorem21

open _root_.TopologicalSpace
open Papers.arxiv_2404_06071.TopologicalSpace

/-- For any bounded distributive lattice `A`, `Order.GratzerStoneSpace A` is quasi-separated. -/
instance Order.GratzerStoneSpace.instQuasiSeparatedSpace (A : Type*) [DistribLattice A]
    [BoundedOrder A] : QuasiSeparatedSpace (Order.GratzerStoneSpace A) := by
  refine QuasiSeparatedSpace.of_isTopologicalBasis
    (b := fun a : A ↦ ((Order.gratzerStoneCompactOpensIso A a :
      CompactOpens (Order.GratzerStoneSpace A)) : Set (Order.GratzerStoneSpace A))) ?_ ?_
  · have hrange :
        Set.range (fun a : A ↦ ((Order.gratzerStoneCompactOpensIso A a :
          CompactOpens (Order.GratzerStoneSpace A)) : Set (Order.GratzerStoneSpace A))) =
          Set.range ((↑) : CompactOpens (Order.GratzerStoneSpace A) →
            Set (Order.GratzerStoneSpace A)) := by
      ext S
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨Order.gratzerStoneCompactOpensIso A a, ha⟩, fun ⟨U, hU⟩ ↦ ?_⟩
      obtain ⟨a, rfl⟩ := (Order.gratzerStoneCompactOpensIso A).surjective U
      exact ⟨a, hU⟩
    rw [hrange]
    exact IsCompactlyBasedSpace.isTopologicalBasis_compactOpens
  · intro a b
    have hinter :
        ((Order.gratzerStoneCompactOpensIso A a :
            CompactOpens (Order.GratzerStoneSpace A)) : Set (Order.GratzerStoneSpace A)) ∩
          ((Order.gratzerStoneCompactOpensIso A b :
            CompactOpens (Order.GratzerStoneSpace A)) : Set (Order.GratzerStoneSpace A)) =
          ((Order.gratzerStoneCompactOpensIso A (a ⊓ b) :
            CompactOpens (Order.GratzerStoneSpace A)) : Set (Order.GratzerStoneSpace A)) := by
      ext ξ
      simp only [Set.mem_inter_iff]
      have hprin : Order.Ideal.principal (a ⊓ b) =
          Order.Ideal.principal a ⊓ Order.Ideal.principal b := by
        ext x
        simp
      change (ξ (Order.Ideal.principal a) ∧ ξ (Order.Ideal.principal b)) ↔
        ξ (Order.Ideal.principal (a ⊓ b))
      rw [hprin, map_inf]
      rfl
    rw [hinter]
    exact (Order.gratzerStoneCompactOpensIso A (a ⊓ b)).isCompact

/-- For any bounded distributive lattice `A`, `Order.GratzerStoneSpace A` is a spectral space. -/
instance Order.GratzerStoneSpace.instSpectralSpace (A : Type*) [DistribLattice A]
    [BoundedOrder A] : SpectralSpace (Order.GratzerStoneSpace A) where

/-- Stone / Grätzer--Stone deduction of Theorem 2.1 (`subfit.tex:992-993`): for any bounded
distributive lattice `A`, `{a : A | Order.IsJoinSubfitElem a}` is an `Order.Ideal A`, obtained
from the topological proof on `Order.GratzerStoneSpace A` via `Order.gratzerStoneCompactOpensIso A`.
-/
theorem Order.isIdeal_setOf_isJoinSubfitElem_of_boundedOrder_via_gratzerStone
    (A : Type*) [DistribLattice A] [BoundedOrder A] :
    Order.IsIdeal {a : A | Order.IsJoinSubfitElem a} := by
  let e := Order.gratzerStoneCompactOpensIso A
  have hideal := SpectralSpace.isIdeal_setOf_isJoinSubfitElem_compactOpens
    (X := Order.GratzerStoneSpace A)
  have hpre : (Order.Ideal.comapOrderIso e hideal.toIdeal : Set A) =
      {a : A | Order.IsJoinSubfitElem a} := by
    ext a
    simp [Order.Ideal.mem_comapOrderIso_iff]
  rw [← hpre]
  exact (Order.Ideal.comapOrderIso e hideal.toIdeal).isIdeal

end GratzerStoneTheorem21

end Papers.arxiv_2404_06071
