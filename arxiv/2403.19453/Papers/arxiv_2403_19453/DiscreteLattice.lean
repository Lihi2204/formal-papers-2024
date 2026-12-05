module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gukyeong Bang, "The submodularity of the
   covolume function in global function fields", arXiv:2403.19453,
   https://arxiv.org/abs/2403.19453. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2403_19453.Basic

/-!
# Discreteness Criteria and Coordinate Projections for Function-Field Lattices

Discreteness characterizations and coordinate-basis projections for `R_ν`-submodules of `K_ν^n`,
proved under standard Lean axioms.

## Main declarations

- `firstMinimum`, `HasShortestNonzeroVector`, `tfae_discrete_submodule`,
  `discreteTopology_iff_forall_isBounded_inter_finite`: four-way equivalence characterizing
  discrete `R_ν`-submodules of `K_ν^n`.
- `projAlong`, `ker_projAlong`, `range_projAlong`, `map_inf_of_ker_le`,
  `map_inf_eq_bot_of_ker_eq_inf`, `discreteTopology_map_projAlong`: projection `π_{α,β}` along a
  basis subset and preservation of discreteness under projections along lattice vectors.

## Source correspondence

Formalizes Section 3 (discreteness and projection lemmas) of Gukyeong Bang, *The submodularity of
the covolume function in global function fields* (`arXiv:2403.19453`):
- Lemma 3.2: `tfae_discrete_submodule`
- Remark 3.3 & Section 3 projection `π_{α,β}`: `projAlong`
- Lemma 3.4: `discreteTopology_map_projAlong`

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators NNReal Topology
open Set TauCeti

namespace Papers.arxiv_2403_19453

/-! ### 1. First successive minimum and discreteness equivalence -/

section Discreteness

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The first successive minimum `inf {‖x‖ | x ∈ Λ \ {0}}` of an `R_ν`-submodule `Λ ⊆ K_ν^n`. -/
def firstMinimum (ν : Place k K) {n : ℕ}
    (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : ℝ :=
  sInf ((fun x : Fin n → ν.Completion ↦ ‖x‖) '' ((Λ : Set (Fin n → ν.Completion)) \ {0}))

theorem firstMinimum_def (ν : Place k K) {n : ℕ}
    (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
    firstMinimum ν Λ = sInf ((fun x : Fin n → ν.Completion ↦ ‖x‖) ''
      ((Λ : Set (Fin n → ν.Completion)) \ {0})) := by
  rfl

theorem firstMinimum_nonneg (ν : Place k K) {n : ℕ}
    (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
    0 ≤ firstMinimum ν Λ :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

theorem firstMinimum_le_norm (ν : Place k K) {n : ℕ}
    {Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    {x : Fin n → ν.Completion} (hx : x ∈ Λ) (hx0 : x ≠ 0) :
    firstMinimum ν Λ ≤ ‖x‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨x, ⟨hx, hx0⟩, rfl⟩

private lemma exists_mem_ne_zero_of_ne_bot {ν : Place k K} {n : ℕ}
    {Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΛ : Λ ≠ ⊥) :
    ∃ x ∈ Λ, x ≠ 0 := by
  by_contra h
  push Not at h
  exact hΛ (eq_bot_iff.mpr fun x hx ↦ h x hx)

theorem le_firstMinimum (ν : Place k K) {n : ℕ}
    {Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΛ : Λ ≠ ⊥) {r : ℝ}
    (hr : ∀ x ∈ Λ, x ≠ 0 → r ≤ ‖x‖) : r ≤ firstMinimum ν Λ := by
  obtain ⟨x, hx, hx0⟩ := exists_mem_ne_zero_of_ne_bot hΛ
  exact le_csInf ⟨‖x‖, x, ⟨hx, hx0⟩, rfl⟩ fun _ ⟨y, ⟨hy, hy0⟩, hEq⟩ ↦ hEq ▸ hr y hy hy0

/-- Predicate asserting that an `R_ν`-submodule `Λ ⊆ K_ν^n` attains a shortest nonzero vector. -/
def HasShortestNonzeroVector (ν : Place k K) {n : ℕ}
    (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : Prop :=
  ∃ v ∈ Λ, v ≠ 0 ∧ ∀ x ∈ Λ, x ≠ 0 → ‖v‖ ≤ ‖x‖

theorem hasShortestNonzeroVector_iff (ν : Place k K) {n : ℕ}
    (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
    HasShortestNonzeroVector ν Λ ↔ ∃ v ∈ Λ, v ≠ 0 ∧ ∀ x ∈ Λ, x ≠ 0 → ‖v‖ ≤ ‖x‖ :=
  Iff.rfl

theorem HasShortestNonzeroVector.firstMinimum_eq (ν : Place k K) {n : ℕ}
    {Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} {v : Fin n → ν.Completion}
    (hv : v ∈ Λ) (hv0 : v ≠ 0) (hmin : ∀ x ∈ Λ, x ≠ 0 → ‖v‖ ≤ ‖x‖) :
    firstMinimum ν Λ = ‖v‖ :=
  le_antisymm (firstMinimum_le_norm ν hv hv0)
    (le_firstMinimum ν (fun h ↦ hv0 (by simpa [h] using hv)) hmin)

/-- Equivalent characterizations of discreteness for a nontrivial `R_ν`-submodule of `K_ν^n`:
discrete subspace topology, strictly positive first minimum, finite intersection with every
bounded set, and existence of a shortest nonzero vector. -/
theorem tfae_discrete_submodule [Finite k] (hK : IsFunctionField k K) (ν : Place k K) {n : ℕ}
    {Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΛ : Λ ≠ ⊥) :
    List.TFAE [
      DiscreteTopology Λ,
      0 < firstMinimum ν Λ,
      ∀ S : Set (Fin n → ν.Completion), Bornology.IsBounded S →
        ((Λ : Set (Fin n → ν.Completion)) ∩ S).Finite,
      HasShortestNonzeroVector ν Λ
    ] := by
  have _ := properSpace_pi_completion hK ν n
  tfae_have 1 → 2 := fun hdisc ↦ by
    have hopen : IsOpen ({(0 : Λ)} : Set Λ) := discreteTopology_iff_isOpen_singleton_zero.mp hdisc
    obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hopen
    have h0U : (0 : Fin n → ν.Completion) ∈ U := by
      change (0 : Λ) ∈ Subtype.val ⁻¹' U
      rw [hU_pre]; rfl
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    refine hr_pos.trans_le (le_firstMinimum ν hΛ fun x hx hx0 ↦ ?_)
    by_contra hlt
    have hxU : x ∈ U := hr_sub (by simpa [Metric.mem_ball, dist_zero_right] using not_le.mp hlt)
    have hx_mem : (⟨x, hx⟩ : Λ) ∈ Subtype.val ⁻¹' U := hxU
    rw [hU_pre, Set.mem_singleton_iff, Subtype.ext_iff] at hx_mem
    exact hx0 hx_mem
  tfae_have 2 → 3 := fun hpos S hS ↦ by
    obtain ⟨R, hSR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ν.Completion)).mp hS
    suffices hfin : ((Λ : Set (Fin n → ν.Completion)) ∩
        Metric.closedBall (0 : Fin n → ν.Completion) R).Finite from
      hfin.subset (Set.inter_subset_inter_right _ hSR)
    by_contra hinf
    have hInf : ((Λ : Set (Fin n → ν.Completion)) ∩
        Metric.closedBall (0 : Fin n → ν.Completion) R).Infinite := hinf
    let e := hInf.natEmbedding
    let u : ℕ → Fin n → ν.Completion := fun m ↦ (e m).1
    have hu_inj : Function.Injective u := Subtype.val_injective.comp e.injective
    have hu_mem : ∀ m, u m ∈ Λ := fun m ↦ (e m).2.1
    have hu_ball : ∀ m, u m ∈ Metric.closedBall (0 : Fin n → ν.Completion) R := fun m ↦ (e m).2.2
    obtain ⟨a, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : Fin n → ν.Completion) R).tendsto_subseq hu_ball
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (firstMinimum ν Λ) hpos
    have hdist : dist (u (φ N)) (u (φ (N + 1))) < firstMinimum ν Λ :=
      hN N le_rfl (N + 1) (Nat.le_succ N)
    have hne : u (φ N) - u (φ (N + 1)) ≠ 0 :=
      sub_ne_zero.mpr fun hEq ↦ (Nat.lt_succ_self N).ne (hφ_mono.injective (hu_inj hEq))
    have hmem : u (φ N) - u (φ (N + 1)) ∈ Λ := Λ.sub_mem (hu_mem _) (hu_mem _)
    have hle : firstMinimum ν Λ ≤ ‖u (φ N) - u (φ (N + 1))‖ :=
      firstMinimum_le_norm ν hmem hne
    rw [dist_eq_norm] at hdist
    exact hle.not_gt hdist
  tfae_have 3 → 4 := fun hfin ↦ by
    obtain ⟨y, hy, hy0⟩ := exists_mem_ne_zero_of_ne_bot hΛ
    let T : Set (Fin n → ν.Completion) :=
      ((Λ : Set (Fin n → ν.Completion)) ∩ Metric.closedBall (0 : Fin n → ν.Completion) ‖y‖) \ {0}
    have hT_fin : T.Finite := (hfin _ Metric.isBounded_closedBall).sdiff
    have hyT : y ∈ T :=
      ⟨⟨hy, by simp [Metric.mem_closedBall, dist_zero_right]⟩, by simpa using hy0⟩
    obtain ⟨v, hvT, hv_min⟩ := Set.exists_min_image T (fun x ↦ ‖x‖) hT_fin ⟨y, hyT⟩
    refine ⟨v, hvT.1.1, by simpa using hvT.2, fun x hx hx0 ↦ ?_⟩
    by_cases hxy : ‖x‖ ≤ ‖y‖
    · exact hv_min x ⟨⟨hx, by simpa [Metric.mem_closedBall, dist_zero_right] using hxy⟩,
        by simpa using hx0⟩
    · have hvy : ‖v‖ ≤ ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hvT.1.2
      exact hvy.trans (not_le.mp hxy).le
  tfae_have 4 → 1 := fun ⟨v, _, hv0, hmin⟩ ↦ by
    rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_induced_iff]
    refine ⟨Metric.ball (0 : Fin n → ν.Completion) ‖v‖, Metric.isOpen_ball, ?_⟩
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
      Subtype.ext_iff]
    refine ⟨fun hlt ↦ ?_, fun hx0 ↦ by simpa [hx0] using norm_pos_iff.mpr hv0⟩
    by_contra hx0
    exact (hmin x hx hx0).not_gt hlt
  tfae_finish

/-- An arbitrary (possibly trivial) `R_ν`-submodule `Λ ⊆ K_ν^n` is discrete if and only if its
intersection with every bounded subset of `K_ν^n` is finite. -/
theorem discreteTopology_iff_forall_isBounded_inter_finite [Finite k] (hK : IsFunctionField k K)
    (ν : Place k K) {n : ℕ} (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
    DiscreteTopology Λ ↔ ∀ S : Set (Fin n → ν.Completion), Bornology.IsBounded S →
      ((Λ : Set (Fin n → ν.Completion)) ∩ S).Finite := by
  by_cases hΛ : Λ = ⊥
  · subst hΛ
    refine ⟨fun _ S _ ↦ (Set.finite_singleton (0 : Fin n → ν.Completion)).subset
      fun x hx ↦ hx.1, fun _ ↦ inferInstance⟩
  · exact (tfae_discrete_submodule hK ν hΛ).out 1 3

end Discreteness

/-! ### 2. Projections along a basis subset and preservation of discreteness -/

section Projections

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Projection of `K_ν^n` along `span_{K_ν} {β j | j ∈ S}` onto `span_{K_ν} {β j | j ∉ S}`. -/
def projAlong (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n)) :
    (Fin n → ν.Completion) →ₗ[ν.Completion] (Fin n → ν.Completion) :=
  ∑ j ∈ Sᶜ, (β.coord j).smulRight (β j)

theorem projAlong_def (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n)) :
    projAlong ν β S = ∑ j ∈ Sᶜ, (β.coord j).smulRight (β j) := by
  rfl

theorem projAlong_apply (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    (x : Fin n → ν.Completion) :
    projAlong ν β S x = ∑ j ∈ Sᶜ, β.repr x j • β j := by
  simp [projAlong, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem repr_projAlong (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    (x : Fin n → ν.Completion) (j : Fin n) :
    β.repr (projAlong ν β S x) j = if j ∈ S then 0 else β.repr x j := by
  rw [projAlong_apply, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.applyAddHom_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs with hj
  · refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hne : l ≠ j := fun h ↦ (Finset.mem_compl.mp hl) (h ▸ hj)
    simp [hne]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_compl.mpr hj) hnot

theorem projAlong_basis_of_mem (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    {j : Fin n} (hj : j ∈ S) :
    projAlong ν β S (β j) = 0 := by
  rw [projAlong_apply]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hne : j ≠ l := fun h ↦ (Finset.mem_compl.mp hl) (h ▸ hj)
  simp [Module.Basis.repr_self, hne]

theorem projAlong_basis_of_notMem (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    {j : Fin n} (hj : j ∉ S) :
    projAlong ν β S (β j) = β j := by
  rw [projAlong_apply, Finset.sum_eq_single j]
  · simp [Module.Basis.repr_self]
  · intro l _ hne; simp [Module.Basis.repr_self, hne.symm]
  · intro hnot; exact absurd (Finset.mem_compl.mpr hj) hnot

@[simp]
theorem projAlong_projAlong (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    (x : Fin n → ν.Completion) :
    projAlong ν β S (projAlong ν β S x) = projAlong ν β S x := by
  conv_lhs => rw [projAlong_apply]
  conv_rhs => rw [projAlong_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [repr_projAlong, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_compl.mp hj)]

@[simp]
theorem projAlong_comp_projAlong (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n)) :
    (projAlong ν β S).comp (projAlong ν β S) = projAlong ν β S :=
  LinearMap.ext fun x ↦ projAlong_projAlong ν β S x

theorem ker_projAlong (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n)) :
    LinearMap.ker (projAlong ν β S) = Submodule.span ν.Completion (β '' (S : Set (Fin n))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hzero : ∀ j ∈ Finset.univ, j ∉ S → β.repr x j • β j = 0 := fun j _ hj ↦ by
      have hcoord : β.repr (projAlong ν β S x) j = 0 := by rw [hx, map_zero]; rfl
      rw [repr_projAlong, ite_eq_right_iff.mpr fun h ↦ absurd h hj] at hcoord
      simp [hcoord]
    have hx_sum : x = ∑ j ∈ S, β.repr x j • β j := by
      conv_lhs => rw [← β.sum_repr x]
      exact (Finset.sum_subset (Finset.subset_univ S) hzero).symm
    rw [hx_sum]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩)
  · rintro y ⟨j, hj, rfl⟩
    exact LinearMap.mem_ker.mpr (projAlong_basis_of_mem ν β S (Finset.mem_coe.mp hj))

theorem range_projAlong (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n)) :
    LinearMap.range (projAlong ν β S) =
      Submodule.span ν.Completion (β '' ((Sᶜ : Finset (Fin n)) : Set (Fin n))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, rfl⟩
    rw [projAlong_apply]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩)
  · rintro y ⟨j, hj, rfl⟩
    exact ⟨β j, projAlong_basis_of_notMem ν β S (Finset.mem_compl.mp (Finset.mem_coe.mp hj))⟩

theorem sub_projAlong_mem_ker (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    (x : Fin n → ν.Completion) :
    x - projAlong ν β S x ∈ LinearMap.ker (projAlong ν β S) := by
  rw [LinearMap.mem_ker, map_sub, projAlong_projAlong, sub_self]

theorem projAlong_eq_self_of_mem_range (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    {x : Fin n → ν.Completion} (hx : x ∈ LinearMap.range (projAlong ν β S)) :
    projAlong ν β S x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact projAlong_projAlong ν β S y

/-- When `H` contains `ker (projAlong ν β S)`, projection commutes with intersection with `H`:
`π(Δ) ∩ π(H) = π(Δ ∩ H)`. -/
theorem map_inf_of_ker_le (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    {H : Submodule ν.Completion (Fin n → ν.Completion)}
    (hH : LinearMap.ker (projAlong ν β S) ≤ H)
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
    (Δ.map ((projAlong ν β S).restrictScalars ↥(affineRing ν))) ⊓
        (H.map (projAlong ν β S)).restrictScalars ↥(affineRing ν) =
      (Δ ⊓ H.restrictScalars ↥(affineRing ν)).map
        ((projAlong ν β S).restrictScalars ↥(affineRing ν)) := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨⟨d, hd, hdy⟩, ⟨h, hh, hhy⟩⟩
    have hdiff : d - h ∈ LinearMap.ker (projAlong ν β S) := by
      rw [LinearMap.mem_ker, map_sub, show projAlong ν β S d = y from hdy, hhy, sub_self]
    have hdH : d ∈ H := by
      have := H.add_mem (hH hdiff) hh
      simpa using this
    exact ⟨d, ⟨hd, hdH⟩, hdy⟩
  · rintro y ⟨d, ⟨hd, hdH⟩, hdy⟩
    exact ⟨⟨d, hd, hdy⟩, ⟨d, hdH, hdy⟩⟩

/-- When `ker (projAlong ν β S) = L ⊓ M`, the projected subspaces `π(L)` and `π(M)` intersect
trivially. -/
theorem map_inf_eq_bot_of_ker_eq_inf (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    {L M : Submodule ν.Completion (Fin n → ν.Completion)}
    (hker : LinearMap.ker (projAlong ν β S) = L ⊓ M) :
    L.map (projAlong ν β S) ⊓ M.map (projAlong ν β S) = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨⟨l, hl, hly⟩, ⟨m, hm, hmy⟩⟩
  have hdiff : l - m ∈ L ⊓ M := by
    rw [← hker, LinearMap.mem_ker, map_sub, hly, hmy, sub_self]
  have hmL : m ∈ L := by
    have := L.sub_mem hl hdiff.1
    simpa using this
  have hm_ker : m ∈ LinearMap.ker (projAlong ν β S) := hker.symm ▸ ⟨hmL, hm⟩
  rw [Submodule.mem_bot, ← hmy, LinearMap.mem_ker.mp hm_ker]

private lemma norm_sum_le_of_forall_le {ι E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (s : Finset ι) (g : ι → E) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ j ∈ s, ‖g j‖ ≤ C) :
    ‖∑ j ∈ s, g j‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.isNonarchimedean_norm (g a) (∑ j ∈ t, g j)).trans (max_le ?_ ?_)
    · exact hg a (Finset.mem_insert_self a t)
    · exact ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)

/-- Projecting a discrete `R_ν`-submodule `Λ ⊆ K_ν^n` along a `K_ν`-subspace spanned by vectors
in `Λ` yields a discrete `R_ν`-submodule of `K_ν^n`. -/
theorem discreteTopology_map_projAlong [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    {n i : ℕ} {Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    (hΛ : DiscreteTopology Λ) {v : Fin i → Fin n → ν.Completion}
    (hv_mem : ∀ j, v j ∈ Λ)
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion))
    (S : Finset (Fin n))
    (hS : Submodule.span ν.Completion (β '' (S : Set (Fin n))) =
      Submodule.span ν.Completion (Set.range v)) :
    DiscreteTopology (Λ.map ((projAlong ν β S).restrictScalars ↥(affineRing ν))) := by
  classical
  let π := projAlong ν β S
  let πR := π.restrictScalars ↥(affineRing ν)
  have hker : LinearMap.ker π = Submodule.span ν.Completion (Set.range v) := by
    change LinearMap.ker (projAlong ν β S) = _
    rw [ker_projAlong, hS]
  have hv_ker : ∀ j : Fin i, π (v j) = 0 := fun j ↦
    LinearMap.mem_ker.mp (hker.symm ▸ Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨H, hH⟩ := exists_finset_decomp_completion hK ν
  let MH : ℝ≥0 := max (H.sup fun h ↦ ‖h‖₊) 1
  let Mv : ℝ≥0 := Finset.univ.sup fun j : Fin i ↦ ‖v j‖₊
  let C : ℝ := ((MH * Mv : ℝ≥0) : ℝ)
  have hC_nonneg : 0 ≤ C := NNReal.coe_nonneg _
  have hlift : ∀ x : ↥(Λ.map πR),
      ∃ y : Fin n → ν.Completion, y ∈ Λ ∧ π y = (x : Fin n → ν.Completion) ∧
        ‖y - (x : Fin n → ν.Completion)‖ ≤ C := fun x ↦ by
    obtain ⟨x_hat, hx_hat, hx_eq⟩ := Submodule.mem_map.mp x.2
    have hdiff_ker : x_hat - (x : Fin n → ν.Completion) ∈ LinearMap.ker π := by
      change x_hat - (x : Fin n → ν.Completion) ∈ LinearMap.ker (projAlong ν β S)
      rw [← hx_eq]; exact sub_projAlong_mem_ker ν β S x_hat
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ν.Completion).mp (hker ▸ hdiff_ker)
    have hdecomp : ∀ j : Fin i, ∃ y_h ∈ H, ∃ y_r ∈ affineRing ν,
        ∃ y_o ∈ ν.completionPlace.integers, a j = y_h + y_r + y_o := fun j ↦ hH (a j)
    choose ah hah ar har ao hao hsum using hdecomp
    let y : Fin n → ν.Completion := (x : Fin n → ν.Completion) + ∑ j : Fin i, (ah j + ao j) • v j
    refine ⟨y, ?_, ?_, ?_⟩
    · have hy_eq : y = x_hat - ∑ j : Fin i, (⟨ar j, har j⟩ : ↥(affineRing ν)) • v j := by
        have hhat : x_hat = (x : Fin n → ν.Completion) + ∑ j : Fin i, a j • v j := by
          rw [ha, add_sub_cancel]
        dsimp only [y]
        rw [hhat, add_sub_assoc]
        congr 1
        symm
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change a j • v j - ar j • v j = (ah j + ao j) • v j
        rw [← sub_smul, hsum j]
        congr 1
        ring
      rw [hy_eq]
      exact Λ.sub_mem hx_hat (Λ.sum_mem fun j _ ↦ Λ.smul_mem _ (hv_mem j))
    · have hπx : π (x : Fin n → ν.Completion) = (x : Fin n → ν.Completion) := by
        change projAlong ν β S (x : Fin n → ν.Completion) = _
        rw [← hx_eq]
        exact projAlong_projAlong ν β S x_hat
      simp only [y, map_add, map_sum, map_smul, hv_ker, smul_zero, Finset.sum_const_zero,
        add_zero, hπx]
    · have hy_sub : y - (x : Fin n → ν.Completion) = ∑ j : Fin i, (ah j + ao j) • v j := by
        simp [y]
      rw [hy_sub]
      refine norm_sum_le_of_forall_le Finset.univ _ hC_nonneg fun j _ ↦ ?_
      rw [norm_smul]
      have hah_le : ‖ah j‖ ≤ (MH : ℝ) := by
        have h1 : ‖ah j‖₊ ≤ H.sup fun h ↦ ‖h‖₊ := Finset.le_sup (f := fun h ↦ ‖h‖₊) (hah j)
        exact_mod_cast h1.trans (le_max_left _ _)
      have hao_le : ‖ao j‖ ≤ (MH : ℝ) := by
        have h1 : ‖ao j‖ ≤ 1 := (mem_completionIntegers_iff_norm_le_one ν (ao j)).mp (hao j)
        exact h1.trans (by exact_mod_cast le_max_right (H.sup fun h ↦ ‖h‖₊) 1)
      have hcoeff_le : ‖ah j + ao j‖ ≤ (MH : ℝ) :=
        (IsUltrametricDist.isNonarchimedean_norm (ah j) (ao j)).trans (max_le hah_le hao_le)
      have hv_le : ‖v j‖ ≤ (Mv : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun l : Fin i ↦ ‖v l‖₊) (Finset.mem_univ j)
      exact (mul_le_mul hcoeff_le hv_le (norm_nonneg _) (NNReal.coe_nonneg _)).trans_eq
        (NNReal.coe_mul MH Mv).symm
  choose f hf_mem hf_proj hf_norm using hlift
  have hf_inj : Function.Injective f := fun x₁ x₂ hEq ↦
    Subtype.ext (by rw [← hf_proj x₁, hEq, hf_proj x₂])
  rw [discreteTopology_iff_forall_isBounded_inter_finite hK ν]
  intro S₀ hS₀
  obtain ⟨R, hS₀R⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ν.Completion)).mp hS₀
  let T₀ : Set ↥(Λ.map πR) := Subtype.val ⁻¹' S₀
  have himg_eq : Subtype.val '' T₀ =
      ((Λ.map πR : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
        Set (Fin n → ν.Completion)) ∩ S₀ := by
    ext z
    simp [T₀, and_comm]
  rw [← himg_eq]
  have hfT_sub : f '' T₀ ⊆ (Λ : Set (Fin n → ν.Completion)) ∩
      Metric.closedBall (0 : Fin n → ν.Completion) (C + R) := by
    rintro _ ⟨x, hxT, rfl⟩
    refine ⟨hf_mem x, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxR : ‖(x : Fin n → ν.Completion)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS₀R hxT
    calc ‖f x‖ = ‖(f x - (x : Fin n → ν.Completion)) + (x : Fin n → ν.Completion)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖f x - (x : Fin n → ν.Completion)‖ + ‖(x : Fin n → ν.Completion)‖ := norm_add_le _ _
      _ ≤ C + R := add_le_add (hf_norm x) hxR
  have hfin_big : ((Λ : Set (Fin n → ν.Completion)) ∩
      Metric.closedBall (0 : Fin n → ν.Completion) (C + R)).Finite :=
    (discreteTopology_iff_forall_isBounded_inter_finite hK ν Λ).mp hΛ _
      Metric.isBounded_closedBall
  have hT₀_fin : T₀.Finite := Set.Finite.of_finite_image (hfin_big.subset hfT_sub) hf_inj.injOn
  exact hT₀_fin.image Subtype.val

end Projections

end Papers.arxiv_2403_19453
