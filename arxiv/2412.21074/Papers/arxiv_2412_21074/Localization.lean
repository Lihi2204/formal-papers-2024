module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "Relatively uniformly continuous semigroups on ordered vector spaces",
   arXiv:2412.21074, https://arxiv.org/abs/2412.21074v1, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130556. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.C0DirectSum.Order
public import PaperLib.Analysis.Normed.BanachLattice.ConeBoundedness
public import Papers.arxiv_2412_21074.Defs

/-!
# Localization at Zero for Ordered Vector Space Semigroups (`arXiv:2412.21074v1`, Section 2)

Formalization of Section 2 (`main.tex:136`) of E. Emelyanov, N. Erkurşun-Özcan, and
S. Gorokhova, *Relatively uniformly continuous semigroups on ordered vector spaces*
(`arXiv:2412.21074v1`):

- `isRuc_of_isRucAtZero_of_bdd_Icc` and `isOrderContinuousSemigroup_of_isOrderContinuousAtZero`:
  localization of `IsRuc` and `IsOrderContinuousSemigroup` from `0` under collective `[0, ε]`
  order-interval / order-null preservation.
- `exists_stronglyContinuousSemigroup_of_isRucAtZero` and
  `exists_stronglyContinuousSemigroup_of_isOrderContinuousAtZero`: upgrades to
  `StronglyContinuousSemigroup` on normal-cone ordered Banach spaces and order-continuous Banach
  lattices.
- `isOrderBoundedAtZero_tfae_of_pos`: four-way equivalence for `IsOrderBoundedAtZero` of positive
  semigroups.
- `krengelNilpotent`, `krengelSemigroup`, and `krengelSemigroup_example_witness`: nilpotent Krengel
  semigroup on `C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace` that is uniformly continuous,
  `IsRuc`, and `IsOrderBoundedAtZero`, yet fails collective `[0, ε]` interval boundedness.
- `orbit_bdd_Icc_of_isRucAtZero` and `orbit_bdd_Icc_of_isOrderContinuousAtZero`: orbit order
  boundedness on `[0, M]` from order boundedness along a sequence `r_k → 0`.
- `isRightRuc_of_isRucAtZero_of_isOrderBounded`, `orderBounded_Icc_of_isRucAtZero_of_pos`,
  `isRuc_of_isRucAtZero_of_pos`, and
  `isRightOrderContinuous_of_isOrderContinuousAtZero_of_orderContinuous`: localization with
  order-bounded, positive, or order-continuous operators.
- `isRuc_of_pos_at_cone`: positive semigroups that are `ruc` at zero on the positive cone are
  `IsRuc`.

## Main declarations

- `Papers.arxiv_2412_21074.isRuc_of_isRucAtZero_of_bdd_Icc`,
  `Papers.arxiv_2412_21074.isOrderContinuousSemigroup_of_isOrderContinuousAtZero`
- `Papers.arxiv_2412_21074.exists_stronglyContinuousSemigroup_of_isRucAtZero`,
  `Papers.arxiv_2412_21074.exists_stronglyContinuousSemigroup_of_isOrderContinuousAtZero`
- `Papers.arxiv_2412_21074.isOrderBoundedAtZero_tfae_of_pos`
- `Papers.arxiv_2412_21074.krengelNilpotent`, `Papers.arxiv_2412_21074.krengelSemigroup`,
  `Papers.arxiv_2412_21074.krengelSemigroup_example_witness`
- `Papers.arxiv_2412_21074.orbit_bdd_Icc_of_isRucAtZero`,
  `Papers.arxiv_2412_21074.orbit_bdd_Icc_of_isOrderContinuousAtZero`
- `Papers.arxiv_2412_21074.isRightRuc_of_isRucAtZero_of_isOrderBounded`,
  `Papers.arxiv_2412_21074.isRuc_of_isRucAtZero_of_pos`,
  `Papers.arxiv_2412_21074.isRightOrderContinuous_of_isOrderContinuousAtZero_of_orderContinuous`,
  `Papers.arxiv_2412_21074.isRuc_of_pos_at_cone`

## Source correspondence (`main.tex`, `arXiv:2412.21074v1`)

- `\label{localization at zero}` (`main.tex:167`): `isRuc_of_isRucAtZero_of_bdd_Icc`,
  `isOrderContinuousSemigroup_of_isOrderContinuousAtZero`.
- `\label{ruc and oc to C_0}` (`main.tex:234`): `exists_stronglyContinuousSemigroup_of_isRucAtZero`,
  `exists_stronglyContinuousSemigroup_of_isOrderContinuousAtZero`.
- `\label{localization at zero of obz in OVS}` (`main.tex:259`):
  `isOrderBoundedAtZero_tfae_of_pos`.
- `\label{example -(n+1)}` (`main.tex:315`): `krengelNilpotent`, `krengelSemigroup`,
  `krengelSemigroup_example_witness`.
- `\label{ob-ruc}` (`main.tex:364`): `orbit_bdd_Icc_of_isRucAtZero`,
  `orbit_bdd_Icc_of_isOrderContinuousAtZero`.
- `\label{loc-ruc}` (`main.tex:419`): `isRightRuc_of_isRucAtZero_of_isOrderBounded`,
  `isRuc_of_isRucAtZero_of_pos`,
  `isRightOrderContinuous_of_isOrderContinuousAtZero_of_orderContinuous`.
- `\label{loc-ruc-gen}` (`main.tex:464`): `isRuc_of_pos_at_cone`.

## Formalization Notes

None in Section 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_21074

open scoped NNReal Topology
open Filter OrderedVectorSpace PaperLib PaperLib.OrderedVectorSpace TauCeti.Semigroups

/-! ### Localization of `ruc` and Order Continuity from Zero -/

section Theorem22

private lemma ruTendstoWith_restrict_Ioc {X : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] {f : ℝ → X} {a u : X} {s : ℝ} (hs : 0 < s)
    (h : RuTendstoWith (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ f (OrderDual.ofDual h).1) a u) :
    RuTendstoWith (fun h : (Set.Ioc (0 : ℝ) s)ᵒᵈ ↦ f (OrderDual.ofDual h).1) a u := by
  obtain ⟨α₀, hmono, hbd⟩ := h
  refine ⟨fun n ↦ OrderDual.toDual
      ⟨min s (OrderDual.ofDual (α₀ n)).1, lt_min hs (OrderDual.ofDual (α₀ n)).2,
        min_le_left _ _⟩,
    fun _ _ hmn ↦ min_le_min le_rfl (hmono hmn), fun n k hk ↦ ?_⟩
  let t : ℝ := (OrderDual.ofDual k).1
  have ht_pos : 0 < t := (OrderDual.ofDual k).2.1
  have hk_le : α₀ n ≤ OrderDual.toDual ⟨t, ht_pos⟩ :=
    show t ≤ (OrderDual.ofDual (α₀ n)).1 from
      (show t ≤ min s (OrderDual.ofDual (α₀ n)).1 from hk).trans (min_le_right _ _)
  exact hbd n (OrderDual.toDual ⟨t, ht_pos⟩) hk_le

/-- An additive linear-operator family `(T s)_{s ≥ 0}` (`T (s + t) = T s ∘ T t`) on an ordered
real vector space that is `ruc` at zero and uniformly maps every symmetric order interval
`[-b, b]` (`b ≥ 0`) over `s ∈ [0, ε]` (`ε > 0`) into a symmetric interval `[-v, v]` is `IsRuc`. -/
theorem isRuc_of_isRucAtZero_of_bdd_Icc {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {T : ℝ → (X →ₗ[ℝ] X)}
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hruc : IsRucAtZero T)
    (hbdd : ∃ ε : ℝ, 0 < ε ∧ ∀ b : X, 0 ≤ b →
      ∃ v : X, 0 ≤ v ∧ (⋃ s ∈ Set.Icc 0 ε, T s '' Set.Icc (-b) b) ⊆ Set.Icc (-v) v) :
    IsRuc T := by
  obtain ⟨ε, hε, hloc⟩ := hbdd
  have hloc' : ∀ b : X, 0 ≤ b → ∃ v : X, 0 ≤ v ∧
      ∀ s ∈ Set.Icc 0 ε, ∀ y : X, -b ≤ y → y ≤ b → -v ≤ T s y ∧ T s y ≤ v := by
    intro b hb
    obtain ⟨v, hv0, hvsub⟩ := hloc b hb
    exact ⟨v, hv0, fun s hs y hly hyu ↦ hvsub (Set.mem_biUnion hs ⟨y, ⟨hly, hyu⟩, rfl⟩)⟩
  refine isRuc_iff.mpr fun s₀ hs₀ x ↦ ?_
  obtain ⟨u, hu⟩ := isRucAtZero_iff.mp hruc x
  have hu0 : 0 ≤ u := hu.nonneg
  obtain ⟨v, _, hv⟩ := semigroup_Icc_uniform_extend hTadd hε hloc' s₀ hu0
  have hright_unif := RuTendstoWith.comp_uniform_order_bounds
    (T := fun _ : Unit ↦ T s₀)
    (fun _ y hly hyu ↦ hv s₀ ⟨hs₀, le_rfl⟩ y hly hyu) hu
  refine ⟨⟨v, ?_⟩, fun hs₀_pos ↦ ?_⟩
  · obtain ⟨α₀, hmono, hbd⟩ := hright_unif
    refine ⟨α₀, hmono, fun n k hk ↦ ?_⟩
    have hEq : T (s₀ + (OrderDual.ofDual k).1) x - T s₀ x =
        T s₀ (T (OrderDual.ofDual k).1 x) - T s₀ x := by
      rw [hTadd hs₀ (OrderDual.ofDual k).2.le, LinearMap.comp_apply]
    rw [hEq]
    exact hbd () n k hk
  · have hu_loc := ruTendstoWith_restrict_Ioc (f := fun t ↦ T t x) hs₀_pos hu
    have hleft_unif := RuTendstoWith.comp_uniform_order_bounds
      (T := fun s : Set.Icc 0 s₀ ↦ T s.1)
      (fun s y hly hyu ↦ hv s.1 s.2 y hly hyu) hu_loc
    obtain ⟨β₀, hmono, hbd⟩ := hleft_unif
    refine ⟨v, β₀, hmono, fun n k hk ↦ ?_⟩
    let t : ℝ := (OrderDual.ofDual k).1
    have ht_pos : 0 < t := (OrderDual.ofDual k).2.1
    have hst_nn : 0 ≤ s₀ - t := sub_nonneg.mpr (OrderDual.ofDual k).2.2
    have hst_le : s₀ - t ≤ s₀ := sub_le_self s₀ ht_pos.le
    have hEq : T (s₀ - t) x - T s₀ x = -(T (s₀ - t) (T t x) - T (s₀ - t) x) := by
      conv_lhs => rw [show s₀ = (s₀ - t) + t by ring, hTadd hst_nn ht_pos.le]
      simp [LinearMap.comp_apply]
    obtain ⟨hlo, hhi⟩ := hbd ⟨s₀ - t, hst_nn, hst_le⟩ n k hk
    rw [hEq]
    exact ⟨neg_le_neg hhi, neg_le.mp hlo⟩

/-- An additive linear-operator family `(T s)_{s ≥ 0}` (`T (s + t) = T s ∘ T t`) on an ordered
real vector space `X` that is order continuous at zero and uniformly preserves order-null nets on
`[0, ε]` (`ε > 0`) is order continuous (`IsOrderContinuousSemigroup`). -/
theorem isOrderContinuousSemigroup_of_isOrderContinuousAtZero.{u}
    {X : Type u} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)}
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hoc : IsOrderContinuousAtZero T)
    (hunif : ∃ ε : ℝ, 0 < ε ∧ IsUniformlyOrderContinuousOn T ε) :
    IsOrderContinuousSemigroup T := by
  obtain ⟨ε, hε, hloc⟩ := hunif
  refine isOrderContinuousSemigroup_iff.mpr fun s₀ hs₀ x ↦ ?_
  have hM : IsUniformlyOrderContinuousOn T s₀ := hloc.semigroup_extend hTadd hε s₀
  let y : (Set.Ioi (0 : ℝ))ᵒᵈ → X := fun h ↦ T (OrderDual.ofDual h).1 x - x
  have hy : OrderTendsto y 0 := by
    obtain ⟨S, hSne, hdir, hglb, hbd⟩ := isOrderContinuousAtZero_iff.mp hoc x
    refine ⟨S, hSne, hdir, hglb, fun s hs ↦ ?_⟩
    obtain ⟨h₀, hh₀⟩ := hbd s hs
    exact ⟨h₀, fun h hh ↦ by simpa only [y, sub_zero] using hh₀ h hh⟩
  obtain ⟨Λ, _, _, _, g, hg, hbd⟩ := hM.of_orderTendsto hy
  refine ⟨OrderTendsto.of_net g hg fun β ↦ ?_, fun hs₀_pos ↦ OrderTendsto.of_net g hg fun β ↦ ?_⟩
  · obtain ⟨h₀, hh₀⟩ := hbd β
    refine ⟨h₀, fun h hh ↦ ?_⟩
    have hEq : T (s₀ + (OrderDual.ofDual h).1) x - T s₀ x = T s₀ (y h) := by
      dsimp only [y]
      rw [hTadd hs₀ (OrderDual.ofDual h).2.le, LinearMap.comp_apply, map_sub]
    rw [hEq]
    exact hh₀ h hh s₀ ⟨hs₀, le_rfl⟩
  · obtain ⟨h₀, hh₀⟩ := hbd β
    let k₀ : (Set.Ioc (0 : ℝ) s₀)ᵒᵈ := OrderDual.toDual
      ⟨min s₀ (OrderDual.ofDual h₀).1, lt_min hs₀_pos (OrderDual.ofDual h₀).2, min_le_left _ _⟩
    refine ⟨k₀, fun k hk ↦ ?_⟩
    let t : ℝ := (OrderDual.ofDual k).1
    have ht_pos : 0 < t := (OrderDual.ofDual k).2.1
    have hst_nn : 0 ≤ s₀ - t := sub_nonneg.mpr (OrderDual.ofDual k).2.2
    have hst_le : s₀ - t ≤ s₀ := sub_le_self s₀ ht_pos.le
    have hk_le : h₀ ≤ OrderDual.toDual ⟨t, ht_pos⟩ :=
      show t ≤ (OrderDual.ofDual h₀).1 from
        (show t ≤ min s₀ (OrderDual.ofDual h₀).1 from hk).trans (min_le_right _ _)
    have hEq : T (s₀ - t) x - T s₀ x = -(T (s₀ - t) (y (OrderDual.toDual ⟨t, ht_pos⟩))) := by
      dsimp only [y]
      conv_lhs => rw [show s₀ = (s₀ - t) + t by ring, hTadd hst_nn ht_pos.le]
      simp [LinearMap.comp_apply, map_sub]
    obtain ⟨hlo, hhi⟩ := hh₀ (OrderDual.toDual ⟨t, ht_pos⟩) hk_le (s₀ - t) ⟨hst_nn, hst_le⟩
    rw [hEq]
    exact ⟨neg_le_neg hhi, neg_le.mp hlo⟩

end Theorem22

/-! ### Upgrades to Strongly Continuous Semigroups -/

section Proposition23

private lemma continuousAt_zero_of_tendsto_Ioi_od {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (S : ℝ≥0 → (X →L[ℝ] X)) (hS0 : S 0 = ContinuousLinearMap.id ℝ X) (x : X)
    (h : Filter.Tendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ S (Real.toNNReal (OrderDual.ofDual h).1) x)
      Filter.atTop (𝓝 x)) :
    ContinuousAt (fun t : ℝ≥0 ↦ S t x) 0 := by
  rw [Metric.continuousAt_iff]
  intro η hη
  obtain ⟨h₀_od, htail⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp h η hη)
  let h₀ : ℝ := (OrderDual.ofDual h₀_od).1
  have hh₀ : 0 < h₀ := (OrderDual.ofDual h₀_od).2
  refine ⟨h₀, hh₀, fun t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    simpa [hS0] using hη
  · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm (NNReal.coe_ne_zero.mpr ht0))
    have ht_le : (t : ℝ) ≤ h₀ := by
      change dist (t : ℝ) 0 < h₀ at ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at ht
      exact ht.le
    have hres := htail (OrderDual.toDual ⟨(t : ℝ), ht_pos⟩) ht_le
    simpa [Real.toNNReal_coe, hS0] using hres

/-- A linear operator semigroup `(T s)_{s ≥ 0}` on an ordered Banach space `X` with a closed
generating normal cone that is `ruc` at zero and sends `[0, b]` (`b ≥ 0`) uniformly over
`h ∈ [0, ε]` (`ε > 0`) into an order-bounded set induces a `StronglyContinuousSemigroup` on `X`. -/
theorem exists_stronglyContinuousSemigroup_of_isRucAtZero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone X)
    (T : ℝ → (X →ₗ[ℝ] X)) (hT0 : T 0 = LinearMap.id)
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hruc : IsRucAtZero T)
    (hbdd : ∃ ε : ℝ, 0 < ε ∧ ∀ b : X, 0 ≤ b →
      BddBelow (⋃ h ∈ Set.Icc 0 ε, T h '' Set.Icc 0 b) ∧
        BddAbove (⋃ h ∈ Set.Icc 0 ε, T h '' Set.Icc 0 b)) :
    ∃ S : StronglyContinuousSemigroup X, ∀ s : ℝ, 0 ≤ s → ∀ x : X, S.realOperator s x = T s x := by
  obtain ⟨ε, hε, hloc⟩ := hbdd
  have hloc' : ∀ b : X, 0 ≤ b →
      BddBelow (⋃ i : Set.Icc 0 ε, (T i.1) '' Set.Icc 0 b) ∧
        BddAbove (⋃ i : Set.Icc 0 ε, (T i.1) '' Set.Icc 0 b) := fun b hb ↦ by
    simpa [Set.biUnion_eq_iUnion] using hloc b hb
  obtain ⟨C, hC0, hC⟩ :=
    PaperLib.IsNormalCone.exists_opNorm_le_of_bdd_Icc hclosed hgen hnorm
      (fun i : Set.Icc 0 ε ↦ T i.1) hloc'
  have hstep : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ s ∈ Set.Icc 0 (((k + 1 : ℕ) : ℝ) * ε), ∀ x : X, ‖T s x‖ ≤ M * ‖x‖ := fun k ↦ by
    induction k with
    | zero =>
      exact ⟨C, hC0, fun s hs x ↦ hC ⟨s, by simpa using hs⟩ x⟩
    | succ m ih =>
      obtain ⟨M, hM0, hM⟩ := ih
      refine ⟨max M (C * M), le_max_of_le_left hM0, fun s ⟨hs0, hs_le⟩ x ↦ ?_⟩
      rcases le_or_gt s (((m + 1 : ℕ) : ℝ) * ε) with hsm | hsm
      · exact (hM s ⟨hs0, hsm⟩ x).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
      · have h1 : ε ≤ ((m + 1 : ℕ) : ℝ) * ε :=
          le_mul_of_one_le_left hε.le (by exact_mod_cast Nat.succ_pos m)
        have hse0 : 0 ≤ s - ε := sub_nonneg.mpr (h1.trans hsm.le)
        have hsele : s - ε ≤ ((m + 1 : ℕ) : ℝ) * ε := by
          have hEq : ((m + 1 + 1 : ℕ) : ℝ) * ε = ((m + 1 : ℕ) : ℝ) * ε + ε := by push_cast; ring
          linarith
        have hEq : T s x = T ε (T (s - ε) x) := by
          conv_lhs => rw [show s = ε + (s - ε) by ring, hTadd hε.le hse0, LinearMap.comp_apply]
        rw [hEq]
        calc ‖T ε (T (s - ε) x)‖ ≤ C * ‖T (s - ε) x‖ := hC ⟨ε, hε.le, le_rfl⟩ _
          _ ≤ C * (M * ‖x‖) := mul_le_mul_of_nonneg_left (hM (s - ε) ⟨hse0, hsele⟩ x) hC0
          _ = (C * M) * ‖x‖ := (mul_assoc _ _ _).symm
          _ ≤ max M (C * M) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)
  have hcont : ∀ s : ℝ, 0 ≤ s → ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, ‖T s x‖ ≤ M * ‖x‖ := fun s hs ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (s / ε)
    have hsk : s ≤ ((k + 1 : ℕ) : ℝ) * ε :=
      ((div_lt_iff₀ hε).mp (hk.trans (by push_cast; linarith))).le
    obtain ⟨M, hM0, hM⟩ := hstep k
    exact ⟨M, hM0, fun x ↦ hM s ⟨hs, hsk⟩ x⟩
  let op : ℝ≥0 → (X →L[ℝ] X) := fun t ↦
    (T (t : ℝ)).mkContinuous (hcont (t : ℝ) t.2).choose (hcont (t : ℝ) t.2).choose_spec.2
  have hop_apply : ∀ (t : ℝ≥0) (x : X), op t x = T (t : ℝ) x := fun _ _ ↦ rfl
  have hop_zero : op 0 = ContinuousLinearMap.id ℝ X := by
    ext x
    simp [hop_apply, hT0]
  refine ⟨
    { toFun := op
      map_zero' := hop_zero
      map_add' := fun s t ↦ by
        ext x
        simp only [hop_apply, NNReal.coe_add, ContinuousLinearMap.comp_apply]
        have hcomp := hTadd (NNReal.coe_nonneg s) (NNReal.coe_nonneg t)
        exact congrArg (fun f : X →ₗ[ℝ] X ↦ f x) hcomp
      continuousAt_zero' := fun x ↦ by
        refine continuousAt_zero_of_tendsto_Ioi_od op hop_zero x ?_
        have hlim := RuTendsto.tendsto_of_isNormalCone hnorm (isRucAtZero_iff.mp hruc x)
        refine hlim.congr fun h ↦ ?_
        rw [hop_apply, Real.coe_toNNReal _ (OrderDual.ofDual h).2.le] }, fun s hs x ↦ ?_⟩
  rw [StronglyContinuousSemigroup.realOperator_def]
  change op s.toNNReal x = T s x
  rw [hop_apply, Real.coe_toNNReal s hs]

/-- A semigroup `(T s)_{s ≥ 0}` of bounded linear operators on a Banach lattice `E` with
order-continuous norm that is order continuous at zero defines a `StronglyContinuousSemigroup` on
`E`. -/
theorem exists_stronglyContinuousSemigroup_of_isOrderContinuousAtZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [CompleteSpace E] [HasOrderContinuousNorm E]
    (T : ℝ → (E →L[ℝ] E)) (hT0 : T 0 = ContinuousLinearMap.id ℝ E)
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hoc : IsOrderContinuousAtZero (fun s ↦ (T s).toLinearMap)) :
    ∃ S : StronglyContinuousSemigroup E, ∀ s : ℝ, 0 ≤ s → ∀ x : E, S.realOperator s x = T s x := by
  let op : ℝ≥0 → (E →L[ℝ] E) := fun t ↦ T (t : ℝ)
  have hop_zero : op 0 = ContinuousLinearMap.id ℝ E := by
    simpa [op] using hT0
  refine ⟨
    { toFun := op
      map_zero' := hop_zero
      map_add' := fun s t ↦ by
        dsimp only [op]
        rw [NNReal.coe_add]
        exact hTadd (NNReal.coe_nonneg s) (NNReal.coe_nonneg t)
      continuousAt_zero' := fun x ↦ by
        refine continuousAt_zero_of_tendsto_Ioi_od op hop_zero x ?_
        have hlim := OrderTendsto.tendsto_of_hasOrderContinuousNorm
          (isOrderContinuousAtZero_iff.mp hoc x)
        refine hlim.congr fun h ↦ ?_
        dsimp only [op]
        rw [Real.coe_toNNReal _ (OrderDual.ofDual h).2.le]
        rfl }, fun s hs x ↦ ?_⟩
  rw [StronglyContinuousSemigroup.realOperator_def]
  change T (s.toNNReal : ℝ) x = T s x
  rw [Real.coe_toNNReal s hs]

end Proposition23

/-! ### Localization of Order Boundedness at Zero -/

section Prop24

/-- Four-way equivalence characterizing `IsOrderBoundedAtZero` for a positive additive
linear-operator family `(T s)_{s ≥ 0}` (`T (s + t) = T s ∘ T t`) on an ordered vector space with a
generating cone. -/
theorem isOrderBoundedAtZero_tfae_of_pos {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] (hgen : IsGeneratingCone X)
    {T : ℝ → (X →ₗ[ℝ] X)}
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hTpos : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T s x) :
    List.TFAE
      [ IsOrderBoundedAtZero T,
        ∀ (x : X) (M : ℝ), 0 ≤ M →
          BddBelow ((fun h : ℝ ↦ T h x) '' Set.Icc 0 M) ∧
            BddAbove ((fun h : ℝ ↦ T h x) '' Set.Icc 0 M),
        ∀ (x : X), 0 ≤ x → ∀ (M : ℝ), 0 ≤ M →
          BddBelow (⋃ s ∈ Set.Icc 0 M, T s '' Set.Icc (-x) x) ∧
            BddAbove (⋃ s ∈ Set.Icc 0 M, T s '' Set.Icc (-x) x),
        ∃ ε : ℝ, 0 < ε ∧ ∀ (x : X), 0 ≤ x →
          BddBelow (⋃ s ∈ Set.Icc 0 ε, T s '' Set.Icc (-x) x) ∧
            BddAbove (⋃ s ∈ Set.Icc 0 ε, T s '' Set.Icc (-x) x) ] := by
  have _ : IsDirectedOrder X := isDirectedOrder_iff_isGeneratingCone.mpr hgen
  have hmono : ∀ ⦃s : ℝ⦄, 0 ≤ s → Monotone (T s) := fun s hs y z hyz ↦
    sub_nonneg.mp (by rw [← map_sub]; exact hTpos hs (sub_nonneg.mpr hyz))
  tfae_have 1 → 2 := fun hobz x M _ ↦ by
    obtain ⟨ε, hε, ⟨a, ha⟩, ⟨b, hb⟩⟩ := isOrderBoundedAtZero_iff.mp hobz x
    obtain ⟨w₁, hw₁, hw₁l, _⟩ := exists_nonneg_neg_le_le a
    obtain ⟨w₂, hw₂, _, hw₂r⟩ := exists_nonneg_neg_le_le b
    let w : X := w₁ + w₂
    have hw0 : 0 ≤ w := add_nonneg hw₁ hw₂
    have hw_bd : ∀ h ∈ Set.Icc 0 ε, -w ≤ T h x ∧ T h x ≤ w := fun h hh ↦
      ⟨(neg_le_neg (le_add_of_nonneg_right hw₂)).trans (hw₁l.trans (ha ⟨h, hh, rfl⟩)),
        (hb ⟨h, hh, rfl⟩).trans (hw₂r.trans (le_add_of_nonneg_left hw₁))⟩
    have hstep : ∀ k : ℕ, ∃ u : X, 0 ≤ u ∧
        ∀ s ∈ Set.Icc 0 (((k + 1 : ℕ) : ℝ) * ε), -u ≤ T s x ∧ T s x ≤ u := fun k ↦ by
      induction k with
      | zero => exact ⟨w, hw0, fun s hs ↦ hw_bd s (by simpa using hs)⟩
      | succ m ih =>
        obtain ⟨u, hu0, hu⟩ := ih
        refine ⟨w + T ε u, add_nonneg hw0 (hTpos hε.le hu0), fun s ⟨hs0, hsle⟩ ↦ ?_⟩
        rcases le_or_gt s ε with hsε | hsε
        · obtain ⟨hlo, hhi⟩ := hw_bd s ⟨hs0, hsε⟩
          have hTe0 : 0 ≤ T ε u := hTpos hε.le hu0
          exact ⟨(neg_le_neg (le_add_of_nonneg_right hTe0)).trans hlo,
            hhi.trans (le_add_of_nonneg_right hTe0)⟩
        · have hse0 : 0 ≤ s - ε := sub_nonneg.mpr hsε.le
          have hsele : s - ε ≤ ((m + 1 : ℕ) : ℝ) * ε := by
            have hEq : ((m + 1 + 1 : ℕ) : ℝ) * ε = ((m + 1 : ℕ) : ℝ) * ε + ε := by push_cast; ring
            linarith
          obtain ⟨hlo, hhi⟩ := hu (s - ε) ⟨hse0, hsele⟩
          have hEq : T s x = T ε (T (s - ε) x) := by
            conv_lhs => rw [show s = ε + (s - ε) by ring, hTadd hε.le hse0, LinearMap.comp_apply]
          rw [hEq]
          have h1 := hmono hε.le hlo
          have h2 := hmono hε.le hhi
          rw [map_neg] at h1
          exact ⟨(neg_le_neg (le_add_of_nonneg_left hw0)).trans h1,
            h2.trans (le_add_of_nonneg_left hw0)⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
    have hMN : M ≤ ((N + 1 : ℕ) : ℝ) * ε :=
      ((div_lt_iff₀ hε).mp (hN.trans (by push_cast; linarith))).le
    obtain ⟨u, _, hu⟩ := hstep N
    exact ⟨⟨-u, by rintro _ ⟨s, ⟨hs0, hsM⟩, rfl⟩; exact (hu s ⟨hs0, hsM.trans hMN⟩).1⟩,
      ⟨u, by rintro _ ⟨s, ⟨hs0, hsM⟩, rfl⟩; exact (hu s ⟨hs0, hsM.trans hMN⟩).2⟩⟩
  tfae_have 2 → 3 := fun h x _ M hM ↦ by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h x M hM
    obtain ⟨w₁, hw₁, hw₁l, _⟩ := exists_nonneg_neg_le_le a
    obtain ⟨w₂, hw₂, _, hw₂r⟩ := exists_nonneg_neg_le_le b
    let w : X := w₁ + w₂
    have hbd : ∀ s ∈ Set.Icc 0 M, -w ≤ T s x ∧ T s x ≤ w := fun s hs ↦
      ⟨(neg_le_neg (le_add_of_nonneg_right hw₂)).trans (hw₁l.trans (ha ⟨s, hs, rfl⟩)),
        (hb ⟨s, hs, rfl⟩).trans (hw₂r.trans (le_add_of_nonneg_left hw₁))⟩
    refine ⟨⟨-w, ?_⟩, ⟨w, ?_⟩⟩
    · intro z hz
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Icc, exists_prop] at hz
      rcases hz with ⟨s, hs, y, ⟨hy1, _⟩, rfl⟩
      have h1 := hmono hs.1 hy1
      rw [map_neg] at h1
      exact (neg_le_neg (hbd s hs).2).trans h1
    · intro z hz
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Icc, exists_prop] at hz
      rcases hz with ⟨s, hs, y, ⟨_, hy2⟩, rfl⟩
      exact (hmono hs.1 hy2).trans (hbd s hs).2
  tfae_have 3 → 4 := fun h ↦ ⟨1, zero_lt_one, fun x hx ↦ h x hx 1 zero_le_one⟩
  tfae_have 4 → 1 := fun ⟨ε, hε, hbd⟩ ↦ isOrderBoundedAtZero_iff.mpr fun x ↦ by
    obtain ⟨z, hz0, hzl, hzr⟩ := exists_nonneg_neg_le_le x
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hbd z hz0
    refine ⟨ε, hε, ⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ha (Set.mem_biUnion hs ⟨x, ⟨hzl, hzr⟩, rfl⟩)
    · rintro _ ⟨s, hs, rfl⟩
      exact hb (Set.mem_biUnion hs ⟨x, ⟨hzl, hzr⟩, rfl⟩)
  tfae_finish

end Prop24

/-! ### Krengel Semigroup Counterexample -/

section Example25

/-- The square-zero bounded operator `A(f, g) = (0, krengelOperator f)` on
`C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace`. -/
def krengelNilpotent :
    (C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace) →L[ℝ]
      (C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace) :=
  ContinuousLinearMap.prod 0
    (C0DirectSum.krengelOperator.comp
      (ContinuousLinearMap.fst ℝ C0DirectSum.KrengelSpace C0DirectSum.KrengelSpace))

/-- Definitional unfolding of `krengelNilpotent`. -/
theorem krengelNilpotent_def :
    krengelNilpotent =
      ContinuousLinearMap.prod 0
        (C0DirectSum.krengelOperator.comp
          (ContinuousLinearMap.fst ℝ C0DirectSum.KrengelSpace C0DirectSum.KrengelSpace)) := by
  rfl

@[simp]
theorem krengelNilpotent_apply (p : C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace) :
    krengelNilpotent p = (0, C0DirectSum.krengelOperator p.1) := by
  rfl

@[simp]
theorem krengelNilpotent_comp_self : krengelNilpotent.comp krengelNilpotent = 0 := by
  ext p <;> simp

private lemma exp_smul_krengelNilpotent (s : ℝ) :
    NormedSpace.exp (s • krengelNilpotent) = 1 + s • krengelNilpotent := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hpow (m : ℕ) (hm : 2 ≤ m) : (s • krengelNilpotent) ^ m = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_add, pow_two, smul_mul_smul_comm]
    have hmul : krengelNilpotent * krengelNilpotent = 0 := krengelNilpotent_comp_self
    simp [hmul]
  rw [tsum_eq_sum (s := {0, 1}) fun m hm ↦ ?_]
  · simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  · have hm2 : 2 ≤ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      omega
    simp [hpow m hm2]

/-- The uniformly continuous `C₀`-semigroup `S_t = exp(t A) = id + t A` on
`C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace`. -/
def krengelSemigroup :
    StronglyContinuousSemigroup (C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace) :=
  StronglyContinuousSemigroup.ofBounded krengelNilpotent

/-- Definitional unfolding of `krengelSemigroup`. -/
theorem krengelSemigroup_def :
    krengelSemigroup = StronglyContinuousSemigroup.ofBounded krengelNilpotent := by
  rfl

@[simp]
theorem krengelSemigroup_apply (t : ℝ≥0)
    (p : C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace) :
    krengelSemigroup t p = p + (t : ℝ) • krengelNilpotent p := by
  rw [krengelSemigroup, StronglyContinuousSemigroup.ofBounded_apply_apply,
    exp_smul_krengelNilpotent]
  simp [ContinuousLinearMap.one_def]

private lemma real_smul_abs_bounds {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] (r : ℝ) (v : X) :
    -(|r| • |v|) ≤ r • v ∧ r • v ≤ |r| • |v| := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, ← smul_neg]
    exact ⟨smul_le_smul_of_nonneg_left (neg_le.1 (neg_le_abs v)) hr,
      smul_le_smul_of_nonneg_left (le_abs_self v) hr⟩
  · have hnr : 0 ≤ -r := neg_nonneg.2 hr
    rw [abs_of_nonpos hr]
    have hr_neg : r • v = (-r) • (-v) := by rw [neg_smul, smul_neg, neg_neg]
    rw [hr_neg, ← smul_neg]
    exact ⟨smul_le_smul_of_nonneg_left (neg_le_neg (le_abs_self v)) hnr,
      smul_le_smul_of_nonneg_left (neg_le_abs v) hnr⟩

/-- The Krengel nilpotent semigroup on `C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace` is
norm-continuous on an order-continuous Banach lattice, `IsRuc`, and `IsOrderBoundedAtZero`, yet
`⋃ s ∈ [0, ε], S_s([0, w])` fails to be order bounded for `w = (krengelWitness, 0)` and every
`ε > 0`. -/
theorem krengelSemigroup_example_witness :
    HasOrderContinuousNorm (C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace) ∧
    (Continuous fun t : ℝ≥0 ↦ krengelSemigroup t) ∧
    IsRuc (toRealLinearSemigroup krengelSemigroup) ∧
    IsOrderBoundedAtZero (toRealLinearSemigroup krengelSemigroup) ∧
    ∃ w : C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace, 0 ≤ w ∧ ∀ ε : ℝ, 0 < ε →
      ¬ (BddBelow (⋃ s ∈ Set.Icc 0 ε,
          toRealLinearSemigroup krengelSemigroup s '' Set.Icc 0 w) ∧
        BddAbove (⋃ s ∈ Set.Icc 0 ε,
          toRealLinearSemigroup krengelSemigroup s '' Set.Icc 0 w)) := by
  refine ⟨inferInstance,
    StronglyContinuousSemigroup.ofBounded_continuous krengelNilpotent, ?_, ?_, ?_⟩
  · refine isRuc_iff_two_sided.mpr fun s hs p ↦ ?_
    let u : C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace := |krengelNilpotent p|
    have hu0 : 0 ≤ u := abs_nonneg _
    refine ⟨u, fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹, fun m n hmn ↦ ?_,
      fun n ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)), fun n t ht hts ↦ ?_⟩
    · exact inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos m))
        (by exact_mod_cast Nat.add_le_add_right hmn 1)
    · have hEq : toRealLinearSemigroup krengelSemigroup t p -
          toRealLinearSemigroup krengelSemigroup s p =
          (t - s) • krengelNilpotent p := by
        simp only [toRealLinearSemigroup_apply, StronglyContinuousSemigroup.realOperator_def,
          krengelSemigroup_apply, Real.coe_toNNReal t ht, Real.coe_toNNReal s hs, sub_smul]
        abel
      rw [hEq]
      obtain ⟨hlo, hhi⟩ := real_smul_abs_bounds (t - s) (krengelNilpotent p)
      have hsc : |t - s| • u ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u :=
        smul_le_smul_of_nonneg_right hts hu0
      exact ⟨(neg_le_neg hsc).trans hlo, hhi.trans hsc⟩
  · refine isOrderBoundedAtZero_iff.mpr fun p ↦ ?_
    let u : C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace := |krengelNilpotent p|
    have hu0 : 0 ≤ u := abs_nonneg _
    refine ⟨1, zero_lt_one, ⟨p - u, ?_⟩, ⟨p + u, ?_⟩⟩
    · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      simp only [toRealLinearSemigroup_apply, StronglyContinuousSemigroup.realOperator_def,
        krengelSemigroup_apply, Real.coe_toNNReal s hs0]
      obtain ⟨hlo, _⟩ := real_smul_abs_bounds s (krengelNilpotent p)
      rw [abs_of_nonneg hs0] at hlo
      have hsc : s • u ≤ u := by
        simpa only [one_smul] using smul_le_smul_of_nonneg_right hs1 hu0
      rw [sub_eq_add_neg]
      exact add_le_add le_rfl ((neg_le_neg hsc).trans hlo)
    · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      simp only [toRealLinearSemigroup_apply, StronglyContinuousSemigroup.realOperator_def,
        krengelSemigroup_apply, Real.coe_toNNReal s hs0]
      obtain ⟨_, hhi⟩ := real_smul_abs_bounds s (krengelNilpotent p)
      rw [abs_of_nonneg hs0] at hhi
      have hsc : s • u ≤ u := by
        simpa only [one_smul] using smul_le_smul_of_nonneg_right hs1 hu0
      exact add_le_add le_rfl (hhi.trans hsc)
  · refine ⟨(C0DirectSum.krengelWitness, 0),
      ⟨fun m j ↦ C0DirectSum.krengelWitness_nonneg m j, le_rfl⟩,
      fun ε hε ⟨_, ⟨b, hb⟩⟩ ↦ C0DirectSum.not_bddAbove_krengelOperator_image_Icc ⟨ε⁻¹ • b.2, ?_⟩⟩
    rintro _ ⟨y, ⟨hy0, hyw⟩, rfl⟩
    have hmem : toRealLinearSemigroup krengelSemigroup ε (y, 0) ∈
        ⋃ s ∈ Set.Icc 0 ε,
          toRealLinearSemigroup krengelSemigroup s ''
            Set.Icc (0 : C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace)
              (C0DirectSum.krengelWitness, 0) :=
      Set.mem_biUnion ⟨hε.le, le_rfl⟩ ⟨(y, 0), ⟨⟨hy0, le_rfl⟩, ⟨hyw, le_rfl⟩⟩, rfl⟩
    have hle := (hb hmem).2
    simp only [toRealLinearSemigroup_apply, StronglyContinuousSemigroup.realOperator_def,
      krengelSemigroup_apply, Real.coe_toNNReal ε hε.le, krengelNilpotent_apply, Prod.snd_add,
      Prod.smul_snd, zero_add] at hle
    have hmul := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hε.le)
    rwa [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at hmul

end Example25

/-! ### Orbit Boundedness and Positive/Order-Bounded Localization -/

section Theorem26

private lemma orbit_bdd_Icc_of_local_step {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] (hgen : IsGeneratingCone X)
    {T : ℝ → (X →ₗ[ℝ] X)}
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hTr₀ : PaperLib.LinearMap.IsOrderBounded (T r₀))
    {x a₁ : X} (ha₁_nn : 0 ≤ a₁)
    (hbase : ∀ h ∈ Set.Icc 0 r₀, -a₁ ≤ T h x ∧ T h x ≤ a₁) (M : ℝ) :
    BddBelow ((fun s : ℝ ↦ T s x) '' Set.Icc 0 M) ∧
      BddAbove ((fun s : ℝ ↦ T s x) '' Set.Icc 0 M) := by
  have _ : IsDirectedOrder X := isDirectedOrder_iff_isGeneratingCone.mpr hgen
  have hstep : ∀ k : ℕ, ∃ a : X, 0 ≤ a ∧
      ∀ s ∈ Set.Icc 0 (((k + 1 : ℕ) : ℝ) * r₀), -a ≤ T s x ∧ T s x ≤ a := fun k ↦ by
    induction k with
    | zero => exact ⟨a₁, ha₁_nn, fun s hs ↦ hbase s (by simpa using hs)⟩
    | succ m ih =>
      obtain ⟨a_m, ham_nn, ham⟩ := ih
      have hsym : -a_m ≤ a_m := (neg_nonpos.mpr ham_nn).trans ham_nn
      obtain ⟨⟨l, hl⟩, ⟨u, hu⟩⟩ := PaperLib.LinearMap.isOrderBounded_iff.mp hTr₀ hsym
      obtain ⟨w₁, hw₁, hw₁l, _⟩ := exists_nonneg_neg_le_le l
      obtain ⟨w₂, hw₂, _, hw₂r⟩ := exists_nonneg_neg_le_le u
      let b : X := w₁ + w₂
      have hb0 : 0 ≤ b := add_nonneg hw₁ hw₂
      refine ⟨a_m + b, add_nonneg ham_nn hb0, fun s ⟨hs0, hsle⟩ ↦ ?_⟩
      rcases le_or_gt s (((m + 1 : ℕ) : ℝ) * r₀) with hsm | hsm
      · obtain ⟨hlo, hhi⟩ := ham s ⟨hs0, hsm⟩
        exact ⟨(neg_le_neg (le_add_of_nonneg_right hb0)).trans hlo,
          hhi.trans (le_add_of_nonneg_right hb0)⟩
      · have hr1 : r₀ ≤ ((m + 1 : ℕ) : ℝ) * r₀ :=
          le_mul_of_one_le_left hr₀.le (by exact_mod_cast Nat.succ_pos m)
        have hsr0 : 0 ≤ s - r₀ := sub_nonneg.mpr (hr1.trans hsm.le)
        have hsr_le : s - r₀ ≤ ((m + 1 : ℕ) : ℝ) * r₀ := by
          have hEq : ((m + 1 + 1 : ℕ) : ℝ) * r₀ = ((m + 1 : ℕ) : ℝ) * r₀ + r₀ := by
            push_cast; ring
          linarith
        obtain ⟨hlo_m, hhi_m⟩ := ham (s - r₀) ⟨hsr0, hsr_le⟩
        have hEq : T s x = T r₀ (T (s - r₀) x) := by
          conv_lhs => rw [show s = r₀ + (s - r₀) by ring, hTadd hr₀.le hsr0, LinearMap.comp_apply]
        rw [hEq]
        have hmem : T r₀ (T (s - r₀) x) ∈ T r₀ '' Set.Icc (-a_m) a_m :=
          ⟨T (s - r₀) x, ⟨hlo_m, hhi_m⟩, rfl⟩
        have hlo_b : -b ≤ T r₀ (T (s - r₀) x) :=
          (neg_le_neg (le_add_of_nonneg_right hw₂)).trans (hw₁l.trans (hl hmem))
        have hhi_b : T r₀ (T (s - r₀) x) ≤ b :=
          (hu hmem).trans (hw₂r.trans (le_add_of_nonneg_left hw₁))
        exact ⟨(neg_le_neg (le_add_of_nonneg_left ham_nn)).trans hlo_b,
          hhi_b.trans (le_add_of_nonneg_left ham_nn)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (M / r₀)
  have hMN : M ≤ ((N + 1 : ℕ) : ℝ) * r₀ :=
    ((div_lt_iff₀ hr₀).mp (hN.trans (by push_cast; linarith))).le
  obtain ⟨a, _, ha⟩ := hstep N
  exact ⟨⟨-a, by rintro _ ⟨s, ⟨hs0, hsM⟩, rfl⟩; exact (ha s ⟨hs0, hsM.trans hMN⟩).1⟩,
    ⟨a, by rintro _ ⟨s, ⟨hs0, hsM⟩, rfl⟩; exact (ha s ⟨hs0, hsM.trans hMN⟩).2⟩⟩

/-- Every semigroup `(T s)_{s ≥ 0}` on an ordered vector space with a generating cone that is `ruc`
at zero and has a sequence `r k → 0` (`r k > 0`) of order-bounded operators `T (r k)` has
order-bounded orbits `{T s x | s ∈ [0, M]}` for every `M : ℝ` and `x : X`. -/
theorem orbit_bdd_Icc_of_isRucAtZero {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] (hgen : IsGeneratingCone X)
    {T : ℝ → (X →ₗ[ℝ] X)} (hT0 : T 0 = LinearMap.id)
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    {r : ℕ → ℝ} (hr_pos : ∀ k : ℕ, 0 < r k) (hr_lim : Tendsto r atTop (𝓝 0))
    (hr_bd : ∀ k : ℕ, PaperLib.LinearMap.IsOrderBounded (T (r k)))
    (hruc : IsRucAtZero T) (M : ℝ) (x : X) :
    BddBelow ((fun s : ℝ ↦ T s x) '' Set.Icc 0 M) ∧
      BddAbove ((fun s : ℝ ↦ T s x) '' Set.Icc 0 M) := by
  have _ : IsDirectedOrder X := isDirectedOrder_iff_isGeneratingCone.mpr hgen
  obtain ⟨u, h₀, hm₀, hbd⟩ := isRucAtZero_iff.mp hruc x
  have hu0 : 0 ≤ u := RuTendstoWith.nonneg ⟨h₀, hm₀, hbd⟩
  let ε : ℝ := (OrderDual.ofDual (h₀ 0)).1
  have hε : 0 < ε := (OrderDual.ofDual (h₀ 0)).2
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hr_lim ε hε
  have hrk_lt : r k < ε := by
    have h1 := hk k le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hr_pos k)] at h1
  obtain ⟨w, hw0, hwl, hwh⟩ := exists_nonneg_neg_le_le x
  refine orbit_bdd_Icc_of_local_step hgen hTadd (hr_pos k) (hr_bd k) (add_nonneg hu0 hw0)
    (fun h ⟨hh0, hhr⟩ ↦ ?_) M
  rcases hh0.eq_or_lt with rfl | hh_pos
  · rw [hT0, LinearMap.id_apply]
    exact ⟨(neg_le_neg (le_add_of_nonneg_left hu0)).trans hwl,
      hwh.trans (le_add_of_nonneg_left hu0)⟩
  · obtain ⟨hlo, hhi⟩ := hbd 0 (OrderDual.toDual ⟨h, hh_pos⟩) (show h ≤ ε from hhr.trans hrk_lt.le)
    simp only [zero_add, Nat.cast_one, inv_one, one_smul] at hlo hhi
    exact ⟨(neg_add u w).trans_le ((add_le_add hlo hwl).trans_eq (sub_add_cancel _ _)),
      (sub_add_cancel (T h x) x).symm.trans_le (add_le_add hhi hwh)⟩

/-- Every semigroup `(T s)_{s ≥ 0}` on an ordered vector space with a generating cone that is order
continuous at zero and has a sequence `r k → 0` (`r k > 0`) of order-bounded operators `T (r k)`
has order-bounded orbits `{T s x | s ∈ [0, M]}` for every `M : ℝ` and `x : X`. -/
theorem orbit_bdd_Icc_of_isOrderContinuousAtZero {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] (hgen : IsGeneratingCone X)
    {T : ℝ → (X →ₗ[ℝ] X)} (hT0 : T 0 = LinearMap.id)
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    {r : ℕ → ℝ} (hr_pos : ∀ k : ℕ, 0 < r k) (hr_lim : Tendsto r atTop (𝓝 0))
    (hr_bd : ∀ k : ℕ, PaperLib.LinearMap.IsOrderBounded (T (r k)))
    (hoc : IsOrderContinuousAtZero T) (M : ℝ) (x : X) :
    BddBelow ((fun s : ℝ ↦ T s x) '' Set.Icc 0 M) ∧
      BddAbove ((fun s : ℝ ↦ T s x) '' Set.Icc 0 M) := by
  have _ : IsDirectedOrder X := isDirectedOrder_iff_isGeneratingCone.mpr hgen
  obtain ⟨S, ⟨g₀, hg₀⟩, _, hglb, hbd⟩ := isOrderContinuousAtZero_iff.mp hoc x
  obtain ⟨h₀, hh₀⟩ := hbd g₀ hg₀
  have hg₀_nn : 0 ≤ g₀ := hglb.1 hg₀
  let ε : ℝ := (OrderDual.ofDual h₀).1
  have hε : 0 < ε := (OrderDual.ofDual h₀).2
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hr_lim ε hε
  have hrk_lt : r k < ε := by
    have h1 := hk k le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hr_pos k)] at h1
  obtain ⟨w, hw0, hwl, hwh⟩ := exists_nonneg_neg_le_le x
  refine orbit_bdd_Icc_of_local_step hgen hTadd (hr_pos k) (hr_bd k) (add_nonneg hg₀_nn hw0)
    (fun h ⟨hh0, hhr⟩ ↦ ?_) M
  rcases hh0.eq_or_lt with rfl | hh_pos
  · rw [hT0, LinearMap.id_apply]
    exact ⟨(neg_le_neg (le_add_of_nonneg_left hg₀_nn)).trans hwl,
      hwh.trans (le_add_of_nonneg_left hg₀_nn)⟩
  · obtain ⟨hlo, hhi⟩ := hh₀ (OrderDual.toDual ⟨h, hh_pos⟩) (show h ≤ ε from hhr.trans hrk_lt.le)
    exact ⟨(neg_add g₀ w).trans_le ((add_le_add hlo hwl).trans_eq (sub_add_cancel _ _)),
      (sub_add_cancel (T h x) x).symm.trans_le (add_le_add hhi hwh)⟩

end Theorem26

section Theorem27AndCor28

/-- An additive linear-operator family `(T s)_{s ≥ 0}` (`T (s + t) = T s ∘ T t`) on an ordered
real vector space with a generating cone that is `ruc` at zero and consists of order-bounded
operators is right `ru`-continuous (`IsRightRuc`). -/
theorem isRightRuc_of_isRucAtZero_of_isOrderBounded {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] (hgen : IsGeneratingCone X)
    {T : ℝ → (X →ₗ[ℝ] X)}
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hruc : IsRucAtZero T) (hbd : ∀ s : ℝ, 0 ≤ s → PaperLib.LinearMap.IsOrderBounded (T s)) :
    IsRightRuc T := by
  have _ : IsDirectedOrder X := isDirectedOrder_iff_isGeneratingCone.mpr hgen
  refine isRightRuc_iff.mpr fun s hs x ↦ ?_
  have hEq : (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) =
      (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T s (T (OrderDual.ofDual h).1 x)) := by
    funext h
    rw [hTadd hs (OrderDual.ofDual h).2.le, LinearMap.comp_apply]
  rw [hEq]
  exact _root_.LinearMap.IsOrderBounded.ruTendsto (hbd s hs) (isRucAtZero_iff.mp hruc x)

/-- A positive semigroup `(T s)_{s ≥ 0}` that is `ruc` at zero at `x ≥ 0` maps `[0, M]` onto an
order-bounded orbit `{T s x | 0 ≤ s ≤ M}`. -/
theorem orderBounded_Icc_of_isRucAtZero_of_pos {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {T : ℝ → (X →ₗ[ℝ] X)}
    (hT0 : T 0 = LinearMap.id)
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hTpos : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T s x)
    {x : X} (hx : 0 ≤ x)
    (hruc : RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 x) x)
    (M : ℝ) : ∃ w : X, 0 ≤ w ∧ ∀ s : ℝ, 0 ≤ s → s ≤ M → 0 ≤ T s x ∧ T s x ≤ w := by
  obtain ⟨u, h₀, _, hbd⟩ := hruc
  let ε : ℝ := (OrderDual.ofDual (h₀ 0)).1
  have hε : 0 < ε := (OrderDual.ofDual (h₀ 0)).2
  let a : X := u + x
  have ha0 : 0 ≤ a := add_nonneg (RuTendstoWith.nonneg ⟨h₀, ‹_›, hbd⟩) hx
  have hbase : ∀ s : ℝ, 0 ≤ s → s ≤ ε → 0 ≤ T s x ∧ T s x ≤ a := fun s hs hse ↦ by
    refine ⟨hTpos hs hx, ?_⟩
    rcases hs.eq_or_lt with rfl | hs_pos
    · rw [hT0]; exact le_add_of_nonneg_left (RuTendstoWith.nonneg ⟨h₀, ‹_›, hbd⟩)
    · have hle := (hbd 0 (OrderDual.toDual ⟨s, hs_pos⟩) (show s ≤ ε from hse)).2
      simp only [zero_add, Nat.cast_one, inv_one, one_smul] at hle
      exact sub_le_iff_le_add.mp hle
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  have hMN : M ≤ ((N + 1 : ℕ) : ℝ) * ε :=
    ((div_lt_iff₀ hε).mp (hN.trans (by push_cast; linarith))).le
  let w : ℕ → X := Nat.rec a fun _ prev ↦ prev + T ε prev
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦ by
    induction k with
    | zero => exact ha0
    | succ m ih => exact add_nonneg ih (hTpos hε.le ih)
  have hstep : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ ((k + 1 : ℕ) : ℝ) * ε →
      0 ≤ T s x ∧ T s x ≤ w k := fun k ↦ by
    induction k with
    | zero => intro s hs hs_le; exact hbase s hs (by simpa using hs_le)
    | succ m ih =>
      intro s hs hs_le
      refine ⟨hTpos hs hx, ?_⟩
      rcases le_or_gt s (((m + 1 : ℕ) : ℝ) * ε) with hle | hgt
      · exact (ih s hs hle).2.trans (le_add_of_nonneg_right (hTpos hε.le (hw_nn m)))
      · have h1 : (1 : ℝ) * ε ≤ ((m + 1 : ℕ) : ℝ) * ε :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos m) hε.le
        have hsm_pos : 0 < s - ε := by linarith
        have hsm_le : s - ε ≤ ((m + 1 : ℕ) : ℝ) * ε := by
          have hEq : ((m + 1 + 1 : ℕ) : ℝ) * ε = ((m + 1 : ℕ) : ℝ) * ε + ε := by push_cast; ring
          linarith
        have hdecomp : T s x = T ε (T (s - ε) x) := by
          conv_lhs =>
            rw [show s = ε + (s - ε) by ring, hTadd hε.le hsm_pos.le, LinearMap.comp_apply]
        rw [hdecomp]
        have hmono : Monotone (T ε) := fun y z hyz ↦
          sub_nonneg.mp (by rw [← map_sub]; exact hTpos hε.le (sub_nonneg.mpr hyz))
        exact (hmono (ih (s - ε) hsm_pos.le hsm_le).2).trans (le_add_of_nonneg_left (hw_nn m))
  exact ⟨w N, hw_nn N, fun s hs hsM ↦ hstep N s hs (hsM.trans hMN)⟩

/-- Every positive semigroup `(T s)_{s ≥ 0}` on an ordered real vector space that is `ruc` at zero
is `IsRuc`. -/
theorem isRuc_of_isRucAtZero_of_pos {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} (hT0 : T 0 = LinearMap.id)
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hruc : IsRucAtZero T) (hTpos : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T s x) :
    IsRuc T := by
  refine isRuc_iff.mpr fun s hs x ↦ ?_
  obtain ⟨u, h₀, hm₀, hbd₀⟩ := isRucAtZero_iff.mp hruc x
  have hu0 : 0 ≤ u := RuTendstoWith.nonneg ⟨h₀, hm₀, hbd₀⟩
  refine ⟨⟨T s u, h₀, hm₀, fun n k hk ↦ ?_⟩, fun hs_pos ↦ ?_⟩
  · have hEq : T (s + (OrderDual.ofDual k).1) x - T s x =
        T s (T (OrderDual.ofDual k).1 x - x) := by
      rw [hTadd hs (OrderDual.ofDual k).2.le, LinearMap.comp_apply, ← map_sub]
    rw [hEq]
    have hmono : Monotone (T s) := fun y z hyz ↦
      sub_nonneg.mp (by rw [← map_sub]; exact hTpos hs (sub_nonneg.mpr hyz))
    obtain ⟨hlo, hhi⟩ := hbd₀ n k hk
    have h1 := hmono hlo; have h2 := hmono hhi
    rw [map_neg, map_smul] at h1; rw [map_smul] at h2
    exact ⟨h1, h2⟩
  · obtain ⟨w, _, hw_bd⟩ :=
      orderBounded_Icc_of_isRucAtZero_of_pos hT0 hTadd hTpos hu0 (isRucAtZero_iff.mp hruc u) s
    refine ⟨w, fun n ↦ OrderDual.toDual
        ⟨min s (OrderDual.ofDual (h₀ n)).1, lt_min hs_pos (OrderDual.ofDual (h₀ n)).2,
          min_le_left _ _⟩,
      fun _ _ hmn ↦ min_le_min le_rfl (hm₀ hmn), fun n k hk ↦ ?_⟩
    let t : ℝ := (OrderDual.ofDual k).1
    have ht_pos : 0 < t := (OrderDual.ofDual k).2.1
    have hst_nn : 0 ≤ s - t := sub_nonneg.mpr (OrderDual.ofDual k).2.2
    have hEq : T (s - t) x - T s x = -(T (s - t) (T t x - x)) := by
      conv_lhs => rw [show s = (s - t) + t by ring, hTadd hst_nn ht_pos.le]
      simp [LinearMap.comp_apply, map_sub]
    have ht_le_h0 : h₀ n ≤ OrderDual.toDual ⟨t, ht_pos⟩ :=
      show t ≤ (OrderDual.ofDual (h₀ n)).1 from
        (show t ≤ min s (OrderDual.ofDual (h₀ n)).1 from hk).trans (min_le_right _ _)
    obtain ⟨hlo, hhi⟩ := hbd₀ n (OrderDual.toDual ⟨t, ht_pos⟩) ht_le_h0
    have hmono : Monotone (T (s - t)) := fun y z hyz ↦
      sub_nonneg.mp (by rw [← map_sub]; exact hTpos hst_nn (sub_nonneg.mpr hyz))
    have h1 := hmono hhi; have h2 := hmono hlo
    rw [map_smul] at h1; rw [map_neg, map_smul] at h2
    have hsc : ((n + 1 : ℕ) : ℝ)⁻¹ • T (s - t) u ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • w :=
      smul_le_smul_of_nonneg_left (hw_bd (s - t) hst_nn (sub_le_self s ht_pos.le)).2
        (inv_nonneg.mpr (Nat.cast_nonneg (n + 1)))
    rw [hEq]
    exact ⟨(neg_le_neg hsc).trans (neg_le_neg h1), (neg_le.mp h2).trans hsc⟩

/-- Every additive linear-operator family `(T s)_{s ≥ 0}` (`T (s + t) = T s ∘ T t`) on an ordered
real vector space that is order continuous at zero and consists of order-continuous linear operators
is right order continuous (`IsRightOrderContinuous`). -/
theorem isRightOrderContinuous_of_isOrderContinuousAtZero_of_orderContinuous.{u}
    {X : Type u} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)}
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hoc : IsOrderContinuousAtZero T) (hcont : ∀ s : ℝ, 0 ≤ s → IsOrderContinuous (T s)) :
    IsRightOrderContinuous T := by
  refine isRightOrderContinuous_iff.mpr fun s hs x ↦ ?_
  have hEq : (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) =
      ((T s) ∘ fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 x) := by
    funext h
    change T (s + (OrderDual.ofDual h).1) x = T s (T (OrderDual.ofDual h).1 x)
    rw [hTadd hs (OrderDual.ofDual h).2.le, LinearMap.comp_apply]
  rw [hEq]
  exact (hcont s hs).orderTendsto (isOrderContinuousAtZero_iff.mp hoc x)

/-- Every positive semigroup `(T s)_{s ≥ 0}` on an ordered real vector space with a generating cone
such that `T h x →^{ru} x` as `h ↓ 0` for all `x ≥ 0` is `IsRuc`. -/
theorem isRuc_of_pos_at_cone {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] (hgen : IsGeneratingCone X)
    {T : ℝ → (X →ₗ[ℝ] X)} (hT0 : T 0 = LinearMap.id)
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    (hTpos : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T s x)
    (hpos_ruc : ∀ x : X, 0 ≤ x →
      RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 x) x) :
    IsRuc T := by
  refine isRuc_of_isRucAtZero_of_pos hT0 hTadd (isRucAtZero_iff.mpr fun x ↦ ?_) hTpos
  obtain ⟨y, z, hy, hz, rfl⟩ := hgen x
  have hdir_od : IsDirectedOrder (Set.Ioi (0 : ℝ))ᵒᵈ := ⟨fun a b ↦
    ⟨OrderDual.toDual ⟨min (OrderDual.ofDual a).1 (OrderDual.ofDual b).1,
      lt_min (OrderDual.ofDual a).2 (OrderDual.ofDual b).2⟩,
    show min (OrderDual.ofDual a).1 (OrderDual.ofDual b).1 ≤ (OrderDual.ofDual a).1 from
      min_le_left _ _,
    show min (OrderDual.ofDual a).1 (OrderDual.ofDual b).1 ≤ (OrderDual.ofDual b).1 from
      min_le_right _ _⟩⟩
  simpa only [map_sub] using (hpos_ruc y hy).sub (hpos_ruc z hz)

end Theorem27AndCor28

end Papers.arxiv_2412_21074
