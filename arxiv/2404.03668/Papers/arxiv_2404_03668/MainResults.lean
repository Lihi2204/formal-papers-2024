module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Khabaoui, K. El Fahri, J. H'michane, "A
   Note on the Ideals E^a Which Are Discrete", arXiv:2404.03668,
   https://arxiv.org/abs/2404.03668v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_03668/README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import Papers.arxiv_2404_03668.AMCompactDominated
public import Papers.arxiv_2404_03668.WicksteadConstruction

import PaperLib.Analysis.BanachLattice.Operators.PhillipsLemma

/-!
# Main Theorems of Khabaoui–El Fahri–H'michane (`arXiv:2404.03668v1`)

This module proves the two main theorems of H. Khabaoui, K. El Fahri, and J. H'michane,
*"A note on the ideals $E^a$ which are discrete"* (`arXiv:2404.03668v1`):

- `Papers.arxiv_2404_03668.theorem_1_1_duarecip`: **Theorem 1.1** — for real
  Banach lattices `E` and `F` with order-continuous dual `OrderedDual F`, every regular operator
  `T : E →L[ℝ] F` whose adjoint `OrderedDual.dualMap T` is `Lwcc` is itself `Lwcc` if and only if
  `F` has order-continuous norm or the order-continuous ideal `E^a` is discrete.
- `Papers.arxiv_2404_03668.theorem_1_2_Ae`: **Theorem 1.2** — for real Banach
  lattices `E` and `F`, every operator `S : E →L[ℝ] F` dominated by an `Lwcc` operator `T`
  (`0 ≤ S ≤ T`) is `Lwcc` if and only if the order-continuous ideal `E^a` is discrete or `F` has
  order-continuous norm.
- `Papers.arxiv_2404_03668.hasOrderContinuousNorm_orderedDual_c0_nat`,
  `Papers.arxiv_2404_03668.nonvacuous_theorem_1_1_c0_nat`, and
  `Papers.arxiv_2404_03668.nonvacuous_theorem_1_2_c0_nat`: non-vacuity witnesses instantiating
  both theorems on the infinite-dimensional real Banach lattice `C₀(ℕ, ℝ)`.
-/

public section

open BanachLattice Filter NormedSpace OrderedDual PaperLib PaperLib.NormedSpace Set Topology
open scoped ZeroAtInfty

namespace Papers.arxiv_2404_03668

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1** of Khabaoui–El Fahri–H'michane (`arXiv:2404.03668v1`):
let `E` and `F` be real Banach lattices such that the dual `OrderedDual F` has order-continuous
norm. Then the following are equivalent:
1. Every regular operator `T : E →L[ℝ] F` is `Lwcc` whenever its adjoint `OrderedDual.dualMap T`
   is `Lwcc`.
2. Either `F` has order-continuous norm, or the order-continuous ideal
   `E^a = NormedSpace.orderContinuousPart E` is discrete (`VectorLattice.IsAtomic`). -/
theorem theorem_1_1_duarecip
    (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    [HasOrderContinuousNorm (OrderedDual F)] :
    (∀ T : E →L[ℝ] F, T.IsRegularOp → IsLwccOp (OrderedDual.dualMap T) → IsLwccOp T) ↔
      (HasOrderContinuousNorm F ∨ VectorLattice.IsAtomic (NormedSpace.orderContinuousPart E)) := by
  constructor
  · intro h1
    by_contra hnot
    push Not at hnot
    obtain ⟨hF_not_oc, hE_not_atom⟩ := hnot
    obtain ⟨y, ySeq, hy0, hySeq, hdisj, hynorm⟩ :=
      exists_disjoint_norm_one_le_of_not_hasOrderContinuousNorm hF_not_oc
    obtain ⟨x, h, g, gSeq, ε, hx_lwc, hx_weak, hh, hg, hgSeq, hwstar, hε, hsep⟩ :=
      exists_lwc_weakNull_and_weakStar_of_not_isAtomic_orderContinuousPart hE_not_atom
    let T : E →L[ℝ] F :=
      (disjointSeriesC0Op y ySeq hy0 hySeq hdisj).comp (wicksteadC0Op h g gSeq hg hgSeq hwstar)
    have hT_reg : T.IsRegularOp :=
      (wicksteadComposite_bounds_and_isRegularOp h g gSeq hh hg hgSeq hwstar y ySeq hy0 hySeq
        hdisj).2
    have hT_dual_lwcc : IsLwccOp (OrderedDual.dualMap T) :=
      (isDunfordPettis_and_isLwccOp_dualMap_wicksteadComposite h g gSeq hg hgSeq hwstar y ySeq hy0
        hySeq hdisj).2
    have hT_lwcc : IsLwccOp T := h1 T hT_reg hT_dual_lwcc
    exact (not_isLwccOp_wicksteadComposite hx_lwc hx_weak h g gSeq hg hgSeq hwstar hε hsep y ySeq
      hy0 hySeq hdisj hynorm).1 hT_lwcc
  · rintro (hF_oc | hEa_atom)
    · intro T hT_reg hT_dual_lwcc
      have hT_dual_am : IsAMCompactOp (OrderedDual.dualMap T) :=
        (isLwccOp_iff_isAMCompactOp_of_hasOrderContinuousNorm (OrderedDual.dualMap T)).mp
          hT_dual_lwcc
      have : HasOrderContinuousNorm F := hF_oc
      have hT_am : IsAMCompactOp T :=
        isAMCompactOp_of_isRegularOp_of_isAMCompactOp_dualMap hT_reg hT_dual_am
      exact isLwccOp_of_isAMCompactOp hT_am
    · intro T _ _
      exact isLwccOp_of_isAtomic_orderContinuousPart hEa_atom T

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2** of Khabaoui–El Fahri–H'michane (`arXiv:2404.03668v1`):
let `E` and `F` be real Banach lattices. Then the following are equivalent:
1. For all continuous linear operators `S, T : E →L[ℝ] F` with `0 ≤ S ≤ T` on the positive cone of
   `E`, if `T` is `Lwcc`, then `S` is `Lwcc`.
2. Either the order-continuous ideal `E^a = NormedSpace.orderContinuousPart E` is discrete
   (`VectorLattice.IsAtomic`), or `F` has order-continuous norm. -/
theorem theorem_1_2_Ae
    (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    (∀ S T : E →L[ℝ] F, (∀ x : E, 0 ≤ x → 0 ≤ S x ∧ S x ≤ T x) → IsLwccOp T → IsLwccOp S) ↔
      (VectorLattice.IsAtomic (NormedSpace.orderContinuousPart E) ∨ HasOrderContinuousNorm F) := by
  constructor
  · intro h1
    by_contra hnot
    push Not at hnot
    obtain ⟨hE_not_atom, hF_not_oc⟩ := hnot
    obtain ⟨x, h, g, gSeq, ε, hx_lwc, hx_weak, hh, hg, hgSeq, hwstar, hε, hsep⟩ :=
      exists_lwc_weakNull_and_weakStar_of_not_isAtomic_orderContinuousPart hE_not_atom
    obtain ⟨y, ySeq, hy0, hySeq, hdisj, hynorm⟩ :=
      exists_disjoint_norm_one_le_of_not_hasOrderContinuousNorm hF_not_oc
    let T₀ : E →L[ℝ] F :=
      (disjointSeriesC0Op y ySeq hy0 hySeq hdisj).comp (wicksteadC0Op h g gSeq hg hgSeq hwstar)
    let rankOneOp : E →L[ℝ] F := (ofOrderedDual h).smulRight y
    let S : E →L[ℝ] F := T₀ + (2 : ℝ) • rankOneOp
    let T : E →L[ℝ] F := (4 : ℝ) • rankOneOp
    have hST : ∀ z : E, 0 ≤ z → 0 ≤ S z ∧ S z ≤ T z := fun z hz ↦
      (wicksteadComposite_bounds_and_isRegularOp h g gSeq hh hg hgSeq hwstar y ySeq hy0 hySeq
        hdisj).1 hz
    have hT_lwcc : IsLwccOp T := (isLwccOp_smulRight (ofOrderedDual h) y).smul 4
    have hS_lwcc : IsLwccOp S := h1 S T hST hT_lwcc
    exact (not_isLwccOp_wicksteadComposite hx_lwc hx_weak h g gSeq hg hgSeq hwstar hε hsep y ySeq
      hy0 hySeq hdisj hynorm).2 hS_lwcc
  · rintro (hEa_atom | hF_oc)
    · intro S T hST hT_lwcc
      rw [isLwccOp_iff_tendsto_norm]
      intro x hx_lwc hx_weak
      obtain ⟨habs_lwc, habs_weak⟩ :=
        isLwcSet_and_weakNull_abs_of_isAtomic_orderContinuousPart hEa_atom hx_lwc hx_weak
      have hTabs_norm : Tendsto (fun n ↦ ‖T |x n|‖) atTop (𝓝 0) :=
        (isLwccOp_iff_tendsto_norm.mp hT_lwcc) (fun n ↦ |x n|) habs_lwc habs_weak
      have hmonoS : Monotone S := fun a b hab ↦ by
        have h := (hST (b - a) (sub_nonneg.mpr hab)).1
        rwa [map_sub, sub_nonneg] at h
      have hle_norm (n : ℕ) : ‖S (x n)‖ ≤ ‖T |x n|‖ := by
        rw [← norm_abs_eq_norm (S (x n))]
        have habs_le : |S (x n)| ≤ T |x n| :=
          (sup_le (hmonoS (le_abs_self (x n)))
            (by rw [← map_neg]; exact hmonoS (neg_le_abs (x n)))).trans
            (hST |x n| (abs_nonneg (x n))).2
        exact norm_le_norm_of_nonneg_of_le (abs_nonneg _) habs_le
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hle_norm hTabs_norm
    · intro S T hST hT_lwcc
      rw [isLwccOp_iff_isAMCompactOp_restrict_orderContinuousPart] at hT_lwcc ⊢
      have hST_sub : ∀ ⦃u : NormedSpace.orderContinuousPart E⦄, 0 ≤ u →
          0 ≤ (S.comp (NormedSpace.orderContinuousPart E).subtypeL) u ∧
          (S.comp (NormedSpace.orderContinuousPart E).subtypeL) u ≤
            (T.comp (NormedSpace.orderContinuousPart E).subtypeL) u :=
        fun u hu ↦ hST u.1 hu
      have : HasOrderContinuousNorm F := hF_oc
      exact isAMCompactOp_of_nonneg_of_le_of_hasOrderContinuousNorm hST_sub hT_lwcc

/-! ### Non-Vacuity Witnesses on `C₀(ℕ, ℝ)` -/

/-- The ordered dual `OrderedDual C₀(ℕ, ℝ)` (isometric and order-isomorphic to `ℓ¹(ℕ)`) has
order-continuous norm. -/
theorem hasOrderContinuousNorm_orderedDual_c0_nat :
    HasOrderContinuousNorm (OrderedDual C₀(ℕ, ℝ)) := by
  let e : lp (fun _ : ℕ ↦ ℝ) 1 ≃ₗᵢ[ℝ] OrderedDual C₀(ℕ, ℝ) :=
    (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).trans toOrderedDual
  have hsingle_nonneg (i : ℕ) : (0 : C₀(ℕ, ℝ)) ≤ ZeroAtInftyContinuousMap.single i (1 : ℝ) := by
    intro j
    by_cases hij : j = i
    · subst hij; simp [ZeroAtInftyContinuousMap.single_apply]
    · simp [ZeroAtInftyContinuousMap.single_apply, hij]
  have hsymm_mono : Monotone e.symm := fun φ ψ hle i ↦ by
    change ((ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm (ofOrderedDual φ)) i ≤
      ((ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm (ofOrderedDual ψ)) i
    rw [ZeroAtInftyContinuousMap.dualEquiv_symm_apply,
      ZeroAtInftyContinuousMap.dualEquiv_symm_apply]
    exact hle (ZeroAtInftyContinuousMap.single i 1) (hsingle_nonneg i)
  refine hasOrderContinuousNorm_of_forall_monotone_bddAbove fun φ hmono _ hbdd ↦ ?_
  have ha_mono : Monotone (fun n ↦ e.symm (φ n)) := fun _ _ hmn ↦ hsymm_mono (hmono hmn)
  have ha_bdd : BddAbove (Set.range fun n ↦ e.symm (φ n)) := by
    obtain ⟨u, hu⟩ := hbdd
    refine ⟨e.symm u, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hsymm_mono (hu ⟨n, rfl⟩)
  have : HasOrderContinuousNorm (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.hasOrderContinuousNorm_of_ne_top (by simp)
  obtain ⟨a₀, ha₀_lim⟩ :=
    tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm ha_mono ha_bdd
  refine ⟨e a₀, ?_⟩
  have h1 := (e.continuous.tendsto a₀).comp ha₀_lim
  exact h1.congr fun n ↦ e.apply_symm_apply (φ n)

/-- Non-vacuity witness for **Theorem 1.1**: on the infinite-dimensional real
Banach lattice `C₀(ℕ, ℝ)` (whose dual `OrderedDual C₀(ℕ, ℝ)` and norm are both order-continuous),
every regular operator `T : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)` with `Lwcc` adjoint is `Lwcc`. -/
theorem nonvacuous_theorem_1_1_c0_nat :
    ∀ T : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ),
      T.IsRegularOp → IsLwccOp (OrderedDual.dualMap T) → IsLwccOp T := by
  have : HasOrderContinuousNorm (OrderedDual C₀(ℕ, ℝ)) :=
    hasOrderContinuousNorm_orderedDual_c0_nat
  exact (theorem_1_1_duarecip C₀(ℕ, ℝ) C₀(ℕ, ℝ)).mpr
    (Or.inl ZeroAtInftyContinuousMap.hasOrderContinuousNorm_nat)

/-- Non-vacuity witness for **Theorem 1.2**: on the infinite-dimensional real Banach
lattice `C₀(ℕ, ℝ)`, every operator `S : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)` dominated by `0 ≤ S ≤ T` for an
`Lwcc` operator `T` is `Lwcc`. -/
theorem nonvacuous_theorem_1_2_c0_nat :
    ∀ S T : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ),
      (∀ x : C₀(ℕ, ℝ), 0 ≤ x → 0 ≤ S x ∧ S x ≤ T x) → IsLwccOp T → IsLwccOp S :=
  (theorem_1_2_Ae C₀(ℕ, ℝ) C₀(ℕ, ℝ)).mpr
    (Or.inr ZeroAtInftyContinuousMap.hasOrderContinuousNorm_nat)

end Papers.arxiv_2404_03668

end
