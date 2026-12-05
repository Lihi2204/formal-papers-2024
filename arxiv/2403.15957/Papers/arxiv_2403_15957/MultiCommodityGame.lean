module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradeep Dubey, Siddhartha Sahi, and
   Guanyang Wang, "Putting all eggs in one basket: some insights from a correlation inequality",
   arXiv:2403.15957 (2024-03-23), https://arxiv.org/abs/2403.15957.
   Original paper copyright (c) 2024 Pradeep Dubey, Siddhartha Sahi, and Guanyang Wang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Order.Partition.Coarsening
public import PaperLib.Probability.Percolation.PartialCoupling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multi-Commodity Stochastic Production and Shipping-Partition Games (`arXiv:2403.15957` §§4–7)

This module formalizes the multi-commodity stochastic production problem (Section 4), the
non-cooperative shipping-partition game (Section 5), the two-part merge and partition-coarsening
proofs (Sections 6.5–6.7), and the game-theoretic remarks on subadditive shipping costs, strict
dominance, unique Nash equilibrium, *ex post* optimality, and incentive compatibility
(Sections 7.2–7.5) of Pradeep Dubey, Siddhartha Sahi, and Guanyang Wang, *Putting all eggs in one
basket: some insights from a correlation inequality* (`arXiv:2403.15957`,
`main.tex`, `SOURCE_LICENSE.txt` dated `2024-03-23` under
`CC BY 4.0`).

## Main declarations

- `Papers.arxiv_2403_15957.ShipmentIndex`, `Papers.arxiv_2403_15957.shipmentProb`,
  `Papers.arxiv_2403_15957.successSuppliers`, `Papers.arxiv_2403_15957.successTuple`,
  `Papers.arxiv_2403_15957.playerExpectedPayoff`,
  `Papers.arxiv_2403_15957.multiCommodityExpectedOutput`: shipping-partition probability model,
  realized commodity success tuples, and player / principal expected payoffs.
- `Papers.arxiv_2403_15957.exPostExpectedPayoff`,
  `Papers.arxiv_2403_15957.playerExpectedPayoff_eq_expect_exPost`,
  `Papers.arxiv_2403_15957.exPostExpectedPayoff_mergeParts_sub`,
  `Papers.arxiv_2403_15957.keyProposition_exPost`,
  `Papers.arxiv_2403_15957.keyProposition_exPost_strict`: *ex post* conditional payoff, law of
  total expectation, and the two-part merge inequality (`Key Proposition`).
- `Papers.arxiv_2403_15957.exPostExpectedPayoff_monotone`,
  `Papers.arxiv_2403_15957.exPostExpectedPayoff_le_top`,
  `Papers.arxiv_2403_15957.exPostExpectedPayoff_strictMono`,
  `Papers.arxiv_2403_15957.playerExpectedPayoff_update_monotone`: *ex post* and *ex ante*
  monotonicity under partition coarsening (`thm: dominant`, `ex post optimality`).
- `Papers.arxiv_2403_15957.IsDominantStrategy`,
  `Papers.arxiv_2403_15957.IsStrictlyDominantStrategy`,
  `Papers.arxiv_2403_15957.isNashEquilibrium_of_forall_isDominantStrategy`,
  `Papers.arxiv_2403_15957.eq_of_isNashEquilibrium_of_forall_isStrictlyDominantStrategy`,
  `Papers.arxiv_2403_15957.top_isDominantStrategy`,
  `Papers.arxiv_2403_15957.top_isStrictlyDominantStrategy`,
  `Papers.arxiv_2403_15957.coarseProfile_unique_isNashEquilibrium`: dominant strategies and
  unique pure Nash equilibrium (`NE and dominance`).
- `Papers.arxiv_2403_15957.multiCommodityExpectedOutput_monotone`,
  `Papers.arxiv_2403_15957.multiCommodityExpectedOutput_le_top`,
  `Papers.arxiv_2403_15957.multiCommodityCobbDouglas`,
  `Papers.arxiv_2403_15957.multiCommodityCobbDouglas_monotone`,
  `Papers.arxiv_2403_15957.totalShipmentCost`,
  `Papers.arxiv_2403_15957.totalShipmentCost_antitone`,
  `Papers.arxiv_2403_15957.incentiveCompatible_profitShare_dominant`: multi-input production
  monotonicity (`production claim 2`), multi-input Cobb–Douglas specialization, subadditive
  shipment costs (`costs`), and incentive-compatible profit sharing (`incentive compatibility`).
- `Papers.arxiv_2403_15957.exists_nontrivial_multiCommodity_strict`,
  `Papers.arxiv_2403_15957.exists_nontrivial_shippingGame_unique_ne`: nontrivial `Fin 2`
  intended-domain witnesses.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.15957`):

- Section 4 (, , , and Remark on
  multi-input Cobb–Douglas): `multiCommodityExpectedOutput`,
  `multiCommodityExpectedOutput_monotone`, `multiCommodityExpectedOutput_le_top`,
  `multiCommodityCobbDouglas`, `multiCommodityCobbDouglas_monotone`.
- Section 5: `ShipmentIndex`, `shipmentProb`,
  `successSuppliers`, `successTuple`, `playerExpectedPayoff`,
  `exPostExpectedPayoff_mergeParts_sub`, `keyProposition_exPost`,
  `playerExpectedPayoff_update_monotone`.
- Section 7.2: `totalShipmentCost`, `totalShipmentCost_antitone`.
- Section 7.3: `IsDominantStrategy`,
  `IsStrictlyDominantStrategy`, `isNashEquilibrium_of_forall_isDominantStrategy`,
  `eq_of_isNashEquilibrium_of_forall_isStrictlyDominantStrategy`, `top_isDominantStrategy`,
  `top_isStrictlyDominantStrategy`, `coarseProfile_unique_isNashEquilibrium`.
- Section 7.4: `exPostExpectedPayoff`,
  `playerExpectedPayoff_eq_expect_exPost`, `exPostExpectedPayoff_monotone`,
  `exPostExpectedPayoff_le_top`.
- Section 7.5: `incentiveCompatible_profitShare_dominant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_15957

open ProbabilityTheory Finset MeasureTheory unitInterval

/-! ### 1. Multi-commodity shipping model and expected payoffs -/

section MultiCommodityModel

variable {K H : Type*} [DecidableEq K]

/-- Index type of all individual shipments across suppliers $h \in H$ under partition
profile $\mathbf{P} = (P^h)_{h \in H}$, where $P^h$ is a `Finpartition` of
$K^h = K_{\mathrm{supply}}(h)$. -/
abbrev ShipmentIndex (K_supply : H → Finset K)
    (P : ∀ h : H, Finpartition (K_supply h)) : Type _ :=
  Σ h : H, (P h).parts

/-- Independent arrival probability $p_h$ assigned to every shipment block of supplier $h$. -/
def shipmentProb (K_supply : H → Finset K) (p : H → unitInterval)
    (P : ∀ h : H, Finpartition (K_supply h)) : ShipmentIndex K_supply P → unitInterval :=
  fun x ↦ p x.1

/-- Supplier $h$ successfully delivers commodity $k$ under shipment outcome $\omega$ iff
$k \in K^h$ and the unique shipment block of $P^h$ containing $k$ arrives. -/
def deliversCommodity (K_supply : H → Finset K)
    (P : ∀ h : H, Finpartition (K_supply h)) (ω : ShipmentIndex K_supply P → Bool)
    (h : H) (k : K) : Prop :=
  ∃ hk : k ∈ K_supply h, ω ⟨h, ⟨(P h).part k, (P h).part_mem.mpr hk⟩⟩ = true

/-- Set $S_k(\omega) \subseteq H$ of suppliers whose shipment containing commodity $k$ arrives. -/
noncomputable def successSuppliers [Fintype H]
    (K_supply : H → Finset K) (P : ∀ h : H, Finpartition (K_supply h))
    (ω : ShipmentIndex K_supply P → Bool) (k : K) : Finset H := by
  classical
  exact univ.filter fun h ↦ deliversCommodity K_supply P ω h k

/-- Membership characterization for `successSuppliers`. -/
@[simp]
theorem mem_successSuppliers [Fintype H]
    (K_supply : H → Finset K) (P : ∀ h : H, Finpartition (K_supply h))
    (ω : ShipmentIndex K_supply P → Bool) (k : K) (h : H) :
    h ∈ successSuppliers K_supply P ω k ↔ deliversCommodity K_supply P ω h k := by
  classical
  simp [successSuppliers]

/-- Success tuple $\mathbf{S}(\omega) = (S_k(\omega))_{k \in K}$ of delivered supplier subsets. -/
noncomputable def successTuple [Fintype H]
    (K_supply : H → Finset K) (P : ∀ h : H, Finpartition (K_supply h))
    (ω : ShipmentIndex K_supply P → Bool) : K → Finset H :=
  fun k ↦ successSuppliers K_supply P ω k

/-- Expected payoff $\Phi^h(\mathbf{P}) = \mathbb{E}[\prod_{k \in K} F_k^h(S_k)]$ of player $h$
under partition profile $\mathbf{P} = (P^i)_{i \in H}$. -/
noncomputable def playerExpectedPayoff [Fintype K] [Fintype H]
    (K_supply : H → Finset K) (p : H → unitInterval) (F_h : K → Finset H → ℝ)
    (P : ∀ h : H, Finpartition (K_supply h)) : ℝ :=
  ∫ ω, (∏ k : K, F_h k (successTuple K_supply P ω k))
    ∂bernoulliProdMeasure (shipmentProb K_supply p P)

/-- Definitional expansion of `playerExpectedPayoff`. -/
theorem playerExpectedPayoff_def [Fintype K] [Fintype H]
    (K_supply : H → Finset K) (p : H → unitInterval) (F_h : K → Finset H → ℝ)
    (P : ∀ h : H, Finpartition (K_supply h)) :
    playerExpectedPayoff K_supply p F_h P =
      ∫ ω, (∏ k : K, F_h k (successTuple K_supply P ω k))
        ∂bernoulliProdMeasure (shipmentProb K_supply p P) :=
  rfl

/-- Entrepreneur's expected output $\Phi(\mathbf{P}) = \mathbb{E}[\prod_{k \in K} F_k(S_k)]$ in
Example 4 (multi-input stochastic production). -/
noncomputable def multiCommodityExpectedOutput [Fintype K] [Fintype H]
    (K_supply : H → Finset K) (p : H → unitInterval) (F : K → Finset H → ℝ)
    (P : ∀ h : H, Finpartition (K_supply h)) : ℝ :=
  playerExpectedPayoff K_supply p F P

/-- Definitional identification of `multiCommodityExpectedOutput` with `playerExpectedPayoff`. -/
theorem multiCommodityExpectedOutput_def [Fintype K] [Fintype H]
    (K_supply : H → Finset K) (p : H → unitInterval) (F : K → Finset H → ℝ)
    (P : ∀ h : H, Finpartition (K_supply h)) :
    multiCommodityExpectedOutput K_supply p F P = playerExpectedPayoff K_supply p F P :=
  rfl

end MultiCommodityModel

/-! ### 2. Ex-post conditioning on other players' realizations -/

section ExPostConditioning

variable {K H : Type*} [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]

/-- Shipment index type for all players $i \ne h$ outside player $h$. -/
abbrev OtherShipmentIndex (K_supply : H → Finset K)
    (P : ∀ i : H, Finpartition (K_supply i)) (h : H) : Type _ :=
  Σ i : {i : H // i ≠ h}, (P i.1).parts

/-- Independent arrival probability profile for shipments of players $i \ne h$. -/
def otherShipmentProb (K_supply : H → Finset K) (p : H → unitInterval)
    (P : ∀ i : H, Finpartition (K_supply i)) (h : H) :
    OtherShipmentIndex K_supply P h → unitInterval :=
  fun x ↦ p x.1.1

/-- Equivalence splitting `ShipmentIndex K_supply (Function.update P h P_h)` into shipments of
players $i \ne h$ and shipments of player $h$ under `P_h`. -/
def shipmentIndexSplitEquiv (K_supply : H → Finset K)
    (P : ∀ i : H, Finpartition (K_supply i)) (h : H) (P_h : Finpartition (K_supply h)) :
    ShipmentIndex K_supply (Function.update P h P_h) ≃
      OtherShipmentIndex K_supply P h ⊕ P_h.parts where
  toFun x :=
    if hxh : x.1 = h then
      have h1 : (Function.update P h P_h x.1).parts = P_h.parts := by
        rw [hxh, Function.update_self]
      Sum.inr ⟨x.2.1, h1 ▸ x.2.2⟩
    else
      have h2 : (Function.update P h P_h x.1).parts = (P x.1).parts := by
        rw [Function.update_of_ne hxh]
      Sum.inl ⟨⟨x.1, hxh⟩, ⟨x.2.1, h2 ▸ x.2.2⟩⟩
  invFun
    | Sum.inl y =>
        have h2 : (P y.1.1).parts = (Function.update P h P_h y.1.1).parts := by
          rw [Function.update_of_ne y.1.2]
        ⟨y.1.1, ⟨y.2.1, h2 ▸ y.2.2⟩⟩
    | Sum.inr b =>
        have h1 : P_h.parts = (Function.update P h P_h h).parts := by
          rw [Function.update_self]
        ⟨h, ⟨b.1, h1 ▸ b.2⟩⟩
  left_inv x := by
    rcases x with ⟨i, ⟨B, hB⟩⟩
    by_cases hih : i = h
    · subst hih; simp
    · simp [hih]
  right_inv z := by
    rcases z with ⟨⟨i, hih⟩, ⟨B, hB⟩⟩ | ⟨B, hB⟩
    · simp [hih]
    · simp

/-- Combined shipment outcome `(ω_other, ω_self)` for `Function.update P h P_h`. -/
def combineShipmentOutcomes (K_supply : H → Finset K)
    (P : ∀ i : H, Finpartition (K_supply i)) (h : H) (P_h : Finpartition (K_supply h))
    (ω_other : OtherShipmentIndex K_supply P h → Bool) (ω_self : P_h.parts → Bool) :
    ShipmentIndex K_supply (Function.update P h P_h) → Bool :=
  fun x ↦ Sum.elim ω_other ω_self (shipmentIndexSplitEquiv K_supply P h P_h x)

/-- *Ex post* conditional expected payoff of player $h$ choosing partition $P_h$, conditional on
the realization $\omega_{\mathrm{other}}$ of all shipments by other players $i \ne h$. -/
noncomputable def exPostExpectedPayoff (K_supply : H → Finset K) (p : H → unitInterval)
    (F_h : K → Finset H → ℝ) (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (ω_other : OtherShipmentIndex K_supply P h → Bool) (P_h : Finpartition (K_supply h)) : ℝ :=
  ∫ ω_self,
    (∏ k : K, F_h k (successTuple K_supply (Function.update P h P_h)
      (combineShipmentOutcomes K_supply P h P_h ω_other ω_self) k))
    ∂bernoulliProdMeasure (fun _ : P_h.parts ↦ p h)

/-- Definitional expansion of `exPostExpectedPayoff`. -/
theorem exPostExpectedPayoff_def (K_supply : H → Finset K) (p : H → unitInterval)
    (F_h : K → Finset H → ℝ) (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (ω_other : OtherShipmentIndex K_supply P h → Bool) (P_h : Finpartition (K_supply h)) :
    exPostExpectedPayoff K_supply p F_h P h ω_other P_h =
      ∫ ω_self,
        (∏ k : K, F_h k (successTuple K_supply (Function.update P h P_h)
          (combineShipmentOutcomes K_supply P h P_h ω_other ω_self) k))
        ∂bernoulliProdMeasure (fun _ : P_h.parts ↦ p h) :=
  rfl

/-- **Law of total expectation**: player $h$'s *ex ante* expected payoff equals the expectation of
her *ex post* conditional payoff over the independent realizations of all other players $i \ne h$.
-/
theorem playerExpectedPayoff_eq_expect_exPost (K_supply : H → Finset K) (p : H → unitInterval)
    (F_h : K → Finset H → ℝ) (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (P_h : Finpartition (K_supply h)) :
    playerExpectedPayoff K_supply p F_h (Function.update P h P_h) =
      ∫ ω_other, exPostExpectedPayoff K_supply p F_h P h ω_other P_h
        ∂bernoulliProdMeasure (otherShipmentProb K_supply p P h) := by
  classical
  let e := shipmentIndexSplitEquiv K_supply P h P_h
  let eArrow : (ShipmentIndex K_supply (Function.update P h P_h) → Bool) ≃
      (OtherShipmentIndex K_supply P h → Bool) × (P_h.parts → Bool) :=
    (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [playerExpectedPayoff_def, integral_bernoulliProdMeasure_fintype, tsum_fintype,
    integral_bernoulliProdMeasure_fintype, tsum_fintype]
  simp_rw [exPostExpectedPayoff_def, integral_bernoulliProdMeasure_fintype, tsum_fintype,
    Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eArrow _ _ fun ω ↦ ?_
  have hprod :
      (∏ x : ShipmentIndex K_supply (Function.update P h P_h),
        if ω x then (shipmentProb K_supply p (Function.update P h P_h) x : ℝ)
        else 1 - (shipmentProb K_supply p (Function.update P h P_h) x : ℝ)) =
      (∏ y : OtherShipmentIndex K_supply P h,
        if (eArrow ω).1 y then (otherShipmentProb K_supply p P h y : ℝ)
        else 1 - (otherShipmentProb K_supply p P h y : ℝ)) *
      (∏ b : P_h.parts,
        if (eArrow ω).2 b then (p h : ℝ) else 1 - (p h : ℝ)) := by
    rw [Fintype.prod_equiv e _
      (Sum.elim
        (fun y ↦ if (eArrow ω).1 y then (otherShipmentProb K_supply p P h y : ℝ)
          else 1 - (otherShipmentProb K_supply p P h y : ℝ))
        (fun b ↦ if (eArrow ω).2 b then (p h : ℝ) else 1 - (p h : ℝ))) ?_,
      Fintype.prod_sum_type]
    · simp
    · intro x
      rcases x with ⟨i, ⟨B, hB⟩⟩
      by_cases hih : i = h
      · subst hih
        simp [e, eArrow, shipmentIndexSplitEquiv, shipmentProb]
      · simp [e, eArrow, shipmentIndexSplitEquiv, shipmentProb, otherShipmentProb, hih]
  have hcomb : combineShipmentOutcomes K_supply P h P_h (eArrow ω).1 (eArrow ω).2 = ω := by
    ext x
    dsimp only [combineShipmentOutcomes]
    rw [show (eArrow ω).1 = fun y ↦ ω (e.symm (Sum.inl y)) from rfl,
      show (eArrow ω).2 = fun b ↦ ω (e.symm (Sum.inr b)) from rfl]
    cases hx : e x with
    | inl y => exact congrArg ω (by rw [← hx]; exact e.symm_apply_apply x)
    | inr b => exact congrArg ω (by rw [← hx]; exact e.symm_apply_apply x)
  rw [hprod, hcomb]
  ring

end ExPostConditioning

/-! ### 3. Two-part merge inequality (`Key Proposition`, §§5 & 6.5) -/

section TwoPartMerge

variable {K H : Type*} [DecidableEq K]

/-- Remaining blocks of partition `Q` after removing two blocks `K₁` and `K₂`. -/
abbrev restParts {s : Finset K} (Q : Finpartition s) (K₁ K₂ : Finset K) : Type _ :=
  {B : Q.parts // B.1 ≠ K₁ ∧ B.1 ≠ K₂}

/-- Product Bernoulli weight of a realization `ω_rest` of the remaining blocks of `Q`. -/
noncomputable def restWeight (p_h : unitInterval) {s : Finset K}
    (Q : Finpartition s) (K₁ K₂ : Finset K) (ω_rest : restParts Q K₁ K₂ → Bool) : ℝ :=
  ∏ B : restParts Q K₁ K₂, if ω_rest B then (p_h : ℝ) else 1 - (p_h : ℝ)

private def partsSplitEquiv {s : Finset K} (Q : Finpartition s) {K₁ K₂ : Finset K}
    (hK₁ : K₁ ∈ Q.parts) (hK₂ : K₂ ∈ Q.parts) (hK₁₂ : K₁ ≠ K₂) :
    Q.parts ≃ Unit ⊕ Unit ⊕ restParts Q K₁ K₂ where
  toFun B :=
    if h1 : B.1 = K₁ then Sum.inl ()
    else if h2 : B.1 = K₂ then Sum.inr (Sum.inl ())
    else Sum.inr (Sum.inr ⟨B, h1, h2⟩)
  invFun
    | Sum.inl () => ⟨K₁, hK₁⟩
    | Sum.inr (Sum.inl ()) => ⟨K₂, hK₂⟩
    | Sum.inr (Sum.inr B) => B.1
  left_inv B := by
    by_cases h1 : B.1 = K₁
    · exact Subtype.ext (by simp [h1])
    · by_cases h2 : B.1 = K₂
      · exact Subtype.ext (by simp [h2, hK₁₂.symm])
      · exact Subtype.ext (by simp [h1, h2])
  right_inv z := by
    rcases z with ⟨⟩ | ⟨⟨⟩ | ⟨B, h1, h2⟩⟩
    · simp
    · simp [hK₁₂.symm]
    · simp [h1, h2]

private theorem sup_ne_of_mem_erase_erase {s : Finset K} (Q : Finpartition s) {K₁ K₂ B : Finset K}
    (hK₁ : K₁ ∈ Q.parts) (hB : B ∈ (Q.parts.erase K₁).erase K₂) :
    B ≠ K₁ ⊔ K₂ := by
  intro heq
  have hBne1 : B ≠ K₁ := (mem_erase.mp (mem_of_mem_erase hB)).1
  have hBm : B ∈ Q.parts := mem_of_mem_erase (mem_of_mem_erase hB)
  exact Q.ne_bot hK₁ (disjoint_self.mp ((Q.disjoint hK₁ hBm hBne1.symm).mono_right
    (heq ▸ le_sup_left)))

private def mergePartsSplitEquiv {s : Finset K} (Q : Finpartition s) {K₁ K₂ : Finset K}
    (hK₁ : K₁ ∈ Q.parts) (hK₂ : K₂ ∈ Q.parts) :
    (Q.mergeParts hK₁ hK₂).parts ≃ Unit ⊕ restParts Q K₁ K₂ where
  toFun B :=
    if h12 : B.1 = K₁ ⊔ K₂ then Sum.inl ()
    else
      have hB' : B.1 ∈ (Q.parts.erase K₁).erase K₂ :=
        (mem_insert.mp (Finpartition.parts_mergeParts Q hK₁ hK₂ ▸ B.2)).resolve_left h12
      Sum.inr ⟨⟨B.1, mem_of_mem_erase (mem_of_mem_erase hB')⟩,
        (mem_erase.mp (mem_of_mem_erase hB')).1, (mem_erase.mp hB').1⟩
  invFun
    | Sum.inl () => ⟨K₁ ⊔ K₂, by rw [Finpartition.parts_mergeParts]; exact mem_insert_self _ _⟩
    | Sum.inr B => ⟨B.1.1, by
        rw [Finpartition.parts_mergeParts]
        exact mem_insert_of_mem (mem_erase.mpr ⟨B.2.2, mem_erase.mpr ⟨B.2.1, B.1.2⟩⟩)⟩
  left_inv B := by
    by_cases h12 : B.1 = K₁ ⊔ K₂
    · exact Subtype.ext (by simp [h12])
    · exact Subtype.ext (by simp [h12])
  right_inv z := by
    rcases z with ⟨⟩ | ⟨B, h1, h2⟩
    · simp
    · have hB' : B.1 ∈ (Q.parts.erase K₁).erase K₂ :=
        mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, B.2⟩⟩
      simp [sup_ne_of_mem_erase_erase Q hK₁ hB']

/-- Suppliers $i \ne h$ whose shipment containing commodity $k$ arrives under `ω_other`. -/
noncomputable def otherSuccess [Fintype H] [DecidableEq H] (K_supply : H → Finset K)
    (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (ω_other : OtherShipmentIndex K_supply P h → Bool) (k : K) : Finset H := by
  classical
  exact univ.filter fun i ↦ ∃ (hih : i ≠ h) (hk : k ∈ K_supply i),
    ω_other ⟨⟨i, hih⟩, ⟨(P i).part k, (P i).part_mem.mpr hk⟩⟩ = true

private theorem notMem_otherSuccess [Fintype H] [DecidableEq H] (K_supply : H → Finset K)
    (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (ω_other : OtherShipmentIndex K_supply P h → Bool) (k : K) :
    h ∉ otherSuccess K_supply P h ω_other k := by
  classical
  simp [otherSuccess]

private theorem successSuppliers_update_eq [Fintype H] [DecidableEq H] (K_supply : H → Finset K)
    (P : ∀ i : H, Finpartition (K_supply i)) (h : H) (R : Finpartition (K_supply h))
    (ω_other : OtherShipmentIndex K_supply P h → Bool) (ω_self : R.parts → Bool) (k : K) :
    successSuppliers K_supply (Function.update P h R)
      (combineShipmentOutcomes K_supply P h R ω_other ω_self) k =
    if ∃ hk : k ∈ K_supply h, ω_self ⟨R.part k, R.part_mem.mpr hk⟩ = true then
      insert h (otherSuccess K_supply P h ω_other k)
    else otherSuccess K_supply P h ω_other k := by
  classical
  ext i
  by_cases hih : i = h
  · subst hih
    simp only [mem_successSuppliers, deliversCommodity, combineShipmentOutcomes,
      shipmentIndexSplitEquiv, Equiv.coe_fn_mk, ↓reduceDIte, Sum.elim_inr]
    have hupd : Function.update P i R i = R := Function.update_self i R P
    simp only [hupd]
    split_ifs with hdel
    · exact ⟨fun _ ↦ Finset.mem_insert_self _ _, fun _ ↦ hdel⟩
    · exact ⟨fun h ↦ absurd h hdel, fun h ↦ absurd h (notMem_otherSuccess K_supply P i ω_other k)⟩
  · simp only [mem_successSuppliers, deliversCommodity, combineShipmentOutcomes,
      shipmentIndexSplitEquiv, Equiv.coe_fn_mk, hih, ↓reduceDIte, Sum.elim_inl]
    have hupd : Function.update P h R i = P i := Function.update_of_ne hih R P
    simp only [hupd]
    split_ifs with hdel
    · rw [Finset.mem_insert, or_iff_right hih]
      simp only [otherSuccess, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hk, hω⟩ ↦ ⟨hih, hk, hω⟩, fun ⟨_, hk, hω⟩ ↦ ⟨hk, hω⟩⟩
    · simp only [otherSuccess, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hk, hω⟩ ↦ ⟨hih, hk, hω⟩, fun ⟨_, hk, hω⟩ ↦ ⟨hk, hω⟩⟩

/-- Delivered supplier set for commodity $k \notin K_1 \cup K_2$ determined by `ω_other` and
player $h$'s remaining shipment outcomes `ω_rest`. -/
noncomputable def restSuccess [Fintype H] [DecidableEq H] (K_supply : H → Finset K)
    (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (ω_other : OtherShipmentIndex K_supply P h → Bool)
    (Q : Finpartition (K_supply h)) (K₁ K₂ : Finset K)
    (ω_rest : restParts Q K₁ K₂ → Bool) (k : K) : Finset H :=
  if hk : k ∈ K_supply h then
    if h12 : k ∉ K₁ ∪ K₂ then
      if ω_rest ⟨⟨Q.part k, Q.part_mem.mpr hk⟩,
          ⟨fun heq ↦ h12 (mem_union_left _ (heq ▸ Q.mem_part hk)),
           fun heq ↦ h12 (mem_union_right _ (heq ▸ Q.mem_part hk))⟩⟩ = true then
        insert h (otherSuccess K_supply P h ω_other k)
      else otherSuccess K_supply P h ω_other k
    else otherSuccess K_supply P h ω_other k
  else otherSuccess K_supply P h ω_other k

private theorem restWeight_nonneg (p_h : unitInterval) {s : Finset K}
    (Q : Finpartition s) (K₁ K₂ : Finset K) (ω_rest : restParts Q K₁ K₂ → Bool) :
    0 ≤ restWeight p_h Q K₁ K₂ ω_rest := by
  refine Finset.prod_nonneg fun B _ ↦ ?_
  split_ifs
  · exact p_h.2.1
  · exact sub_nonneg.mpr p_h.2.2

private theorem restWeight_pos {p_h : unitInterval} (hp0 : 0 < (p_h : ℝ)) (hp1 : (p_h : ℝ) < 1)
    {s : Finset K} (Q : Finpartition s) (K₁ K₂ : Finset K)
    (ω_rest : restParts Q K₁ K₂ → Bool) :
    0 < restWeight p_h Q K₁ K₂ ω_rest := by
  refine Finset.prod_pos fun B _ ↦ ?_
  split_ifs
  · exact hp0
  · exact sub_pos.mpr hp1

private theorem prod_payoff_split [Fintype K] (F_h : K → Finset H → ℝ) {K₁ K₂ : Finset K}
    (hdisj : Disjoint K₁ K₂) (g : K → Finset H) :
    (∏ k : K, F_h k (g k)) =
      (∏ k ∈ K₁, F_h k (g k)) * (∏ k ∈ K₂, F_h k (g k)) *
        (∏ k ∈ univ \ (K₁ ∪ K₂), F_h k (g k)) := by
  have huniv : (univ : Finset K) = (K₁ ∪ K₂) ∪ (univ \ (K₁ ∪ K₂)) :=
    (union_sdiff_of_subset (subset_univ _)).symm
  have h1 : (∏ k : K, F_h k (g k)) =
      (∏ k ∈ K₁ ∪ K₂, F_h k (g k)) * (∏ k ∈ univ \ (K₁ ∪ K₂), F_h k (g k)) := by
    conv_lhs => rw [huniv]
    exact Finset.prod_union disjoint_sdiff
  rw [h1, Finset.prod_union hdisj]

/-- **Two-part merge algebraic identity (`Key Proposition`, §§5 & 6.5)**: when supplier $h$ merges
two distinct shipment blocks $K_1 \ne K_2$ of $Q$ into $K_1 \cup K_2$, the change in player $h$'s
*ex post* expected payoff conditional on $\omega_{\mathrm{other}}$ equals the expectation over $h$'s
remaining shipments $\omega_{\mathrm{rest}}$ of
$$p_h (1 - p_h) (a_1 - a_0) (b_1 - b_0) c(\omega_{\mathrm{rest}}).$$ -/
theorem exPostExpectedPayoff_mergeParts_sub [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval)
    (F_h : K → Finset H → ℝ) (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (ω_other : OtherShipmentIndex K_supply P h → Bool) (Q : Finpartition (K_supply h))
    {K₁ K₂ : Finset K} (hK₁ : K₁ ∈ Q.parts) (hK₂ : K₂ ∈ Q.parts) (hK₁₂ : K₁ ≠ K₂) :
    exPostExpectedPayoff K_supply p F_h P h ω_other (Q.mergeParts hK₁ hK₂) -
        exPostExpectedPayoff K_supply p F_h P h ω_other Q =
      ∑ ω_rest : restParts Q K₁ K₂ → Bool,
        restWeight (p h) Q K₁ K₂ ω_rest *
          ((p h : ℝ) * (1 - (p h : ℝ)) *
            ((∏ k ∈ K₁, F_h k (insert h (otherSuccess K_supply P h ω_other k))) -
              (∏ k ∈ K₁, F_h k (otherSuccess K_supply P h ω_other k))) *
            ((∏ k ∈ K₂, F_h k (insert h (otherSuccess K_supply P h ω_other k))) -
              (∏ k ∈ K₂, F_h k (otherSuccess K_supply P h ω_other k))) *
            (∏ k ∈ univ \ (K₁ ∪ K₂),
              F_h k (restSuccess K_supply P h ω_other Q K₁ K₂ ω_rest k))) := by
  let a₀ : ℝ := ∏ k ∈ K₁, F_h k (otherSuccess K_supply P h ω_other k)
  let a₁ : ℝ := ∏ k ∈ K₁, F_h k (insert h (otherSuccess K_supply P h ω_other k))
  let b₀ : ℝ := ∏ k ∈ K₂, F_h k (otherSuccess K_supply P h ω_other k)
  let b₁ : ℝ := ∏ k ∈ K₂, F_h k (insert h (otherSuccess K_supply P h ω_other k))
  let c : (restParts Q K₁ K₂ → Bool) → ℝ := fun ω_rest ↦
    ∏ k ∈ univ \ (K₁ ∪ K₂), F_h k (restSuccess K_supply P h ω_other Q K₁ K₂ ω_rest k)
  let q : ℝ := (p h : ℝ)
  have hdisj : Disjoint K₁ K₂ := Q.disjoint hK₁ hK₂ hK₁₂
  let eQ : (Q.parts → Bool) ≃ (Unit → Bool) × ((Unit → Bool) × (restParts Q K₁ K₂ → Bool)) :=
    ((Equiv.arrowCongr (partsSplitEquiv Q hK₁ hK₂ hK₁₂) (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))
  have hQ_eq : exPostExpectedPayoff K_supply p F_h P h ω_other Q =
      ∑ ω_rest : restParts Q K₁ K₂ → Bool,
        restWeight (p h) Q K₁ K₂ ω_rest *
          (((1 - q) * a₀ + q * a₁) * ((1 - q) * b₀ + q * b₁) * c ω_rest) := by
    rw [exPostExpectedPayoff_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]
    rw [Fintype.sum_equiv eQ _ (fun z ↦
      (if z.1 () then q else 1 - q) * (if z.2.1 () then q else 1 - q) *
        restWeight (p h) Q K₁ K₂ z.2.2 *
        ((∏ k ∈ K₁, F_h k (if z.1 () then insert h (otherSuccess K_supply P h ω_other k)
          else otherSuccess K_supply P h ω_other k)) *
         (∏ k ∈ K₂, F_h k (if z.2.1 () then insert h (otherSuccess K_supply P h ω_other k)
          else otherSuccess K_supply P h ω_other k)) * c z.2.2)) ?_]
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type_right]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω_rest _ ↦ ?_
      rw [Finset.sum_comm]
      have hinner : ∀ u₂ : Unit → Bool,
          ∑ u₁ : Unit → Bool,
            (if u₁ () then q else 1 - q) * (if u₂ () then q else 1 - q) *
              restWeight (p h) Q K₁ K₂ ω_rest *
              ((∏ k ∈ K₁, F_h k (if u₁ () then insert h (otherSuccess K_supply P h ω_other k)
                else otherSuccess K_supply P h ω_other k)) *
               (∏ k ∈ K₂, F_h k (if u₂ () then insert h (otherSuccess K_supply P h ω_other k)
                else otherSuccess K_supply P h ω_other k)) * c ω_rest) =
            ((1 - q) * a₀ + q * a₁) * ((if u₂ () then q else 1 - q) *
              restWeight (p h) Q K₁ K₂ ω_rest *
              ((∏ k ∈ K₂, F_h k (if u₂ () then insert h (otherSuccess K_supply P h ω_other k)
                else otherSuccess K_supply P h ω_other k)) * c ω_rest)) := by
        intro u₂
        rw [Fintype.sum_equiv (Equiv.funUnique Unit Bool) _
          (fun b : Bool ↦ (if b then q else 1 - q) * (if u₂ () then q else 1 - q) *
            restWeight (p h) Q K₁ K₂ ω_rest *
            ((∏ k ∈ K₁, F_h k (if b then insert h (otherSuccess K_supply P h ω_other k)
              else otherSuccess K_supply P h ω_other k)) *
             (∏ k ∈ K₂, F_h k (if u₂ () then insert h (otherSuccess K_supply P h ω_other k)
              else otherSuccess K_supply P h ω_other k)) * c ω_rest)) (fun u ↦ by simp),
          Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, a₀, a₁]
        ring
      simp_rw [hinner]
      rw [Fintype.sum_equiv (Equiv.funUnique Unit Bool) _
        (fun b : Bool ↦ ((1 - q) * a₀ + q * a₁) * ((if b then q else 1 - q) *
          restWeight (p h) Q K₁ K₂ ω_rest *
          ((∏ k ∈ K₂, F_h k (if b then insert h (otherSuccess K_supply P h ω_other k)
            else otherSuccess K_supply P h ω_other k)) * c ω_rest))) (fun u ↦ by simp),
        Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte, b₀, b₁]
      ring
    · intro ω
      have hw : (∏ b : Q.parts, if ω b then q else 1 - q) =
          (if (eQ ω).1 () then q else 1 - q) * (if (eQ ω).2.1 () then q else 1 - q) *
            restWeight (p h) Q K₁ K₂ (eQ ω).2.2 := by
        rw [Fintype.prod_equiv (partsSplitEquiv Q hK₁ hK₂ hK₁₂) _
          (Sum.elim (fun u ↦ if (eQ ω).1 u then q else 1 - q)
            (Sum.elim (fun u ↦ if (eQ ω).2.1 u then q else 1 - q)
              (fun B ↦ if (eQ ω).2.2 B then q else 1 - q))) ?_,
          Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_unique]
        · simp [restWeight, q, mul_assoc]
        · intro B
          by_cases h1 : B.1 = K₁
          · rcases B with ⟨B, hB⟩; subst h1
            simp [eQ, partsSplitEquiv]
          · by_cases h2 : B.1 = K₂
            · rcases B with ⟨B, hB⟩; subst h2
              simp [eQ, partsSplitEquiv, h1]
            · simp [eQ, partsSplitEquiv, h1, h2]
      have hp : (∏ k : K, F_h k (successTuple K_supply (Function.update P h Q)
          (combineShipmentOutcomes K_supply P h Q ω_other ω) k)) =
          (∏ k ∈ K₁, F_h k (if (eQ ω).1 () then insert h (otherSuccess K_supply P h ω_other k)
            else otherSuccess K_supply P h ω_other k)) *
          (∏ k ∈ K₂, F_h k (if (eQ ω).2.1 () then insert h (otherSuccess K_supply P h ω_other k)
            else otherSuccess K_supply P h ω_other k)) * c (eQ ω).2.2 := by
        rw [prod_payoff_split F_h hdisj]
        congr 1
        · congr 1
          · refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hk' : k ∈ K_supply h := Q.le hK₁ hk
            have hpart : Q.part k = K₁ := Q.part_eq_of_mem hK₁ hk
            simp only [successTuple, successSuppliers_update_eq]
            have hωk : ω ⟨Q.part k, Q.part_mem.mpr hk'⟩ = (eQ ω).1 () := by
              have : (⟨Q.part k, Q.part_mem.mpr hk'⟩ : Q.parts) = ⟨K₁, hK₁⟩ := Subtype.ext hpart
              rw [this]
              simp [eQ, partsSplitEquiv]
            split_ifs with h1
            · rfl
            · obtain ⟨_, hω'⟩ := h1
              exact absurd (hωk.symm.trans hω') ‹_›
            · exact absurd ⟨hk', hωk.trans ‹_›⟩ h1
            · rfl
          · refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hk' : k ∈ K_supply h := Q.le hK₂ hk
            have hpart : Q.part k = K₂ := Q.part_eq_of_mem hK₂ hk
            simp only [successTuple, successSuppliers_update_eq]
            have hωk : ω ⟨Q.part k, Q.part_mem.mpr hk'⟩ = (eQ ω).2.1 () := by
              have : (⟨Q.part k, Q.part_mem.mpr hk'⟩ : Q.parts) = ⟨K₂, hK₂⟩ := Subtype.ext hpart
              rw [this]
              simp [eQ, partsSplitEquiv]
            split_ifs with h1
            · rfl
            · obtain ⟨_, hω'⟩ := h1
              exact absurd (hωk.symm.trans hω') ‹_›
            · exact absurd ⟨hk', hωk.trans ‹_›⟩ h1
            · rfl
        · refine Finset.prod_congr rfl fun k hk ↦ ?_
          have h12 : k ∉ K₁ ∪ K₂ := (mem_sdiff.mp hk).2
          simp only [successTuple, successSuppliers_update_eq, restSuccess]
          by_cases hk' : k ∈ K_supply h
          · have hne1 : Q.part k ≠ K₁ := fun heq ↦ h12 (mem_union_left _ (heq ▸ Q.mem_part hk'))
            have hne2 : Q.part k ≠ K₂ := fun heq ↦ h12 (mem_union_right _ (heq ▸ Q.mem_part hk'))
            have hωk : ω ⟨Q.part k, Q.part_mem.mpr hk'⟩ =
                (eQ ω).2.2 ⟨⟨Q.part k, Q.part_mem.mpr hk'⟩, ⟨hne1, hne2⟩⟩ := by
              simp [eQ, partsSplitEquiv]
            split_ifs with h1
            · rfl
            · obtain ⟨_, hω'⟩ := h1
              exact absurd (hωk.symm.trans hω') ‹_›
            · exact absurd ⟨hk', hωk.trans ‹_›⟩ h1
            · rfl
          · split_ifs with h1
            · obtain ⟨hk'', _⟩ := h1
              exact absurd hk'' hk'
            · rfl
      rw [hw, hp]
  let Q' := Q.mergeParts hK₁ hK₂
  let eQ' : (Q'.parts → Bool) ≃ (Unit → Bool) × (restParts Q K₁ K₂ → Bool) :=
    (Equiv.arrowCongr (mergePartsSplitEquiv Q hK₁ hK₂) (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have hQ'_eq : exPostExpectedPayoff K_supply p F_h P h ω_other Q' =
      ∑ ω_rest : restParts Q K₁ K₂ → Bool,
        restWeight (p h) Q K₁ K₂ ω_rest *
          (((1 - q) * (a₀ * b₀) + q * (a₁ * b₁)) * c ω_rest) := by
    rw [exPostExpectedPayoff_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]
    rw [Fintype.sum_equiv eQ' _ (fun z ↦
      (if z.1 () then q else 1 - q) * restWeight (p h) Q K₁ K₂ z.2 *
        ((∏ k ∈ K₁, F_h k (if z.1 () then insert h (otherSuccess K_supply P h ω_other k)
          else otherSuccess K_supply P h ω_other k)) *
         (∏ k ∈ K₂, F_h k (if z.1 () then insert h (otherSuccess K_supply P h ω_other k)
          else otherSuccess K_supply P h ω_other k)) * c z.2)) ?_]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω_rest _ ↦ ?_
      have : ∑ u : Unit → Bool,
          (if u () then q else 1 - q) * restWeight (p h) Q K₁ K₂ ω_rest *
            ((∏ k ∈ K₁, F_h k (if u () then insert h (otherSuccess K_supply P h ω_other k)
              else otherSuccess K_supply P h ω_other k)) *
             (∏ k ∈ K₂, F_h k (if u () then insert h (otherSuccess K_supply P h ω_other k)
              else otherSuccess K_supply P h ω_other k)) * c ω_rest) =
          (q * restWeight (p h) Q K₁ K₂ ω_rest * (a₁ * b₁ * c ω_rest)) +
            ((1 - q) * restWeight (p h) Q K₁ K₂ ω_rest * (a₀ * b₀ * c ω_rest)) := by
        rw [Fintype.sum_equiv (Equiv.funUnique Unit Bool) _
          (fun b : Bool ↦ (if b then q else 1 - q) * restWeight (p h) Q K₁ K₂ ω_rest *
            ((∏ k ∈ K₁, F_h k (if b then insert h (otherSuccess K_supply P h ω_other k)
              else otherSuccess K_supply P h ω_other k)) *
             (∏ k ∈ K₂, F_h k (if b then insert h (otherSuccess K_supply P h ω_other k)
              else otherSuccess K_supply P h ω_other k)) * c ω_rest)) (fun u ↦ by simp),
          Fintype.sum_bool]
        simp [a₀, a₁, b₀, b₁]
      rw [this]
      ring
    · intro ω
      have hw : (∏ b : Q'.parts, if ω b then q else 1 - q) =
          (if (eQ' ω).1 () then q else 1 - q) * restWeight (p h) Q K₁ K₂ (eQ' ω).2 := by
        rw [Fintype.prod_equiv (mergePartsSplitEquiv Q hK₁ hK₂) _
          (Sum.elim (fun u ↦ if (eQ' ω).1 u then q else 1 - q)
            (fun B ↦ if (eQ' ω).2 B then q else 1 - q)) ?_, Fintype.prod_sum_type,
          Fintype.prod_unique]
        · simp [restWeight, q]
        · intro B
          by_cases h12 : B.1 = K₁ ⊔ K₂
          · rcases B with ⟨B, hB⟩; subst h12
            simp [eQ', mergePartsSplitEquiv]
          · simp [eQ', mergePartsSplitEquiv, h12]
      have hp : (∏ k : K, F_h k (successTuple K_supply (Function.update P h Q')
          (combineShipmentOutcomes K_supply P h Q' ω_other ω) k)) =
          (∏ k ∈ K₁, F_h k (if (eQ' ω).1 () then insert h (otherSuccess K_supply P h ω_other k)
            else otherSuccess K_supply P h ω_other k)) *
          (∏ k ∈ K₂, F_h k (if (eQ' ω).1 () then insert h (otherSuccess K_supply P h ω_other k)
            else otherSuccess K_supply P h ω_other k)) * c (eQ' ω).2 := by
        rw [prod_payoff_split F_h hdisj]
        have h12m : K₁ ⊔ K₂ ∈ Q'.parts := by
          rw [Finpartition.parts_mergeParts]; exact mem_insert_self _ _
        congr 1
        · congr 1
          · refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hk' : k ∈ K_supply h := Q.le hK₁ hk
            have hpart : Q'.part k = K₁ ⊔ K₂ :=
              Q'.part_eq_of_mem h12m (mem_union_left _ hk)
            simp only [successTuple, successSuppliers_update_eq]
            have hωk : ω ⟨Q'.part k, Q'.part_mem.mpr hk'⟩ = (eQ' ω).1 () := by
              have : (⟨Q'.part k, Q'.part_mem.mpr hk'⟩ : Q'.parts) = ⟨K₁ ⊔ K₂, h12m⟩ :=
                Subtype.ext hpart
              rw [this]
              simp [eQ', mergePartsSplitEquiv]
            split_ifs with h1
            · rfl
            · obtain ⟨_, hω'⟩ := h1
              exact absurd (hωk.symm.trans hω') ‹_›
            · exact absurd ⟨hk', hωk.trans ‹_›⟩ h1
            · rfl
          · refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hk' : k ∈ K_supply h := Q.le hK₂ hk
            have hpart : Q'.part k = K₁ ⊔ K₂ :=
              Q'.part_eq_of_mem h12m (mem_union_right _ hk)
            simp only [successTuple, successSuppliers_update_eq]
            have hωk : ω ⟨Q'.part k, Q'.part_mem.mpr hk'⟩ = (eQ' ω).1 () := by
              have : (⟨Q'.part k, Q'.part_mem.mpr hk'⟩ : Q'.parts) = ⟨K₁ ⊔ K₂, h12m⟩ :=
                Subtype.ext hpart
              rw [this]
              simp [eQ', mergePartsSplitEquiv]
            split_ifs with h1
            · rfl
            · obtain ⟨_, hω'⟩ := h1
              exact absurd (hωk.symm.trans hω') ‹_›
            · exact absurd ⟨hk', hωk.trans ‹_›⟩ h1
            · rfl
        · refine Finset.prod_congr rfl fun k hk ↦ ?_
          have h12 : k ∉ K₁ ∪ K₂ := (mem_sdiff.mp hk).2
          simp only [successTuple, successSuppliers_update_eq, restSuccess]
          by_cases hk' : k ∈ K_supply h
          · have hne1 : Q.part k ≠ K₁ := fun heq ↦ h12 (mem_union_left _ (heq ▸ Q.mem_part hk'))
            have hne2 : Q.part k ≠ K₂ := fun heq ↦ h12 (mem_union_right _ (heq ▸ Q.mem_part hk'))
            have hmemQ' : Q.part k ∈ Q'.parts := by
              rw [Finpartition.parts_mergeParts]
              exact mem_insert_of_mem
                (mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, Q.part_mem.mpr hk'⟩⟩)
            have hpart : Q'.part k = Q.part k :=
              Q'.part_eq_of_mem hmemQ' (Q.mem_part hk')
            have hne12 : Q'.part k ≠ K₁ ⊔ K₂ := by
              rw [hpart]
              exact sup_ne_of_mem_erase_erase Q hK₁
                (mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, Q.part_mem.mpr hk'⟩⟩)
            have hωk : ω ⟨Q'.part k, Q'.part_mem.mpr hk'⟩ =
                (eQ' ω).2 ⟨⟨Q.part k, Q.part_mem.mpr hk'⟩, ⟨hne1, hne2⟩⟩ := by
              have : (⟨Q'.part k, Q'.part_mem.mpr hk'⟩ : Q'.parts) = ⟨Q.part k, hmemQ'⟩ :=
                Subtype.ext hpart
              rw [this]
              simp [eQ', mergePartsSplitEquiv]
            split_ifs with h1
            · rfl
            · obtain ⟨_, hω'⟩ := h1
              exact absurd (hωk.symm.trans hω') ‹_›
            · exact absurd ⟨hk', hωk.trans ‹_›⟩ h1
            · rfl
          · split_ifs with h1
            · obtain ⟨hk'', _⟩ := h1
              exact absurd hk'' hk'
            · rfl
      rw [hw, hp]
  change exPostExpectedPayoff K_supply p F_h P h ω_other Q' -
      exPostExpectedPayoff K_supply p F_h P h ω_other Q =
    ∑ ω_rest : restParts Q K₁ K₂ → Bool,
      restWeight (p h) Q K₁ K₂ ω_rest * (q * (1 - q) * (a₁ - a₀) * (b₁ - b₀) * c ω_rest)
  rw [hQ'_eq, hQ_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω_rest _ ↦ ?_
  ring

omit [DecidableEq K] in
private theorem prod_le_prod_nonneg (s : Finset K) (f g : K → ℝ)
    (hf0 : ∀ k ∈ s, 0 ≤ f k) (hfg : ∀ k ∈ s, f k ≤ g k) :
    ∏ k ∈ s, f k ≤ ∏ k ∈ s, g k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [prod_insert ha, prod_insert ha]
      exact mul_le_mul (hfg a (mem_insert_self _ _))
        (ih (fun k hk ↦ hf0 k (mem_insert_of_mem hk)) (fun k hk ↦ hfg k (mem_insert_of_mem hk)))
        (prod_nonneg fun k hk ↦ hf0 k (mem_insert_of_mem hk))
        ((hf0 a (mem_insert_self _ _)).trans (hfg a (mem_insert_self _ _)))

/-- **`Key Proposition` (§5, `Proposition \ref{Key Proposition}`)**: merging any two shipment
blocks $K_1, K_2 \in Q.\mathrm{parts}$ of supplier $h$ weakly increases player $h$'s *ex post*
expected payoff conditional on any realization $\omega_{\mathrm{other}}$ of the other players. -/
theorem keyProposition_exPost [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval)
    (F_h : K → Finset H → ℝ) (hF_nonneg : ∀ k S, 0 ≤ F_h k S)
    (hF_mono : ∀ k, Monotone (F_h k)) (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (ω_other : OtherShipmentIndex K_supply P h → Bool) (Q : Finpartition (K_supply h))
    {K₁ K₂ : Finset K} (hK₁ : K₁ ∈ Q.parts) (hK₂ : K₂ ∈ Q.parts) :
    exPostExpectedPayoff K_supply p F_h P h ω_other Q ≤
      exPostExpectedPayoff K_supply p F_h P h ω_other (Q.mergeParts hK₁ hK₂) := by
  by_cases hK₁₂ : K₁ = K₂
  · subst hK₁₂
    rw [Finpartition.mergeParts_self]
  · rw [← sub_nonneg, exPostExpectedPayoff_mergeParts_sub K_supply p F_h P h ω_other Q hK₁ hK₂ hK₁₂]
    refine Finset.sum_nonneg fun ω_rest _ ↦ mul_nonneg (restWeight_nonneg _ _ _ _ _) ?_
    have ha : (∏ k ∈ K₁, F_h k (otherSuccess K_supply P h ω_other k)) ≤
        ∏ k ∈ K₁, F_h k (insert h (otherSuccess K_supply P h ω_other k)) :=
      prod_le_prod_nonneg K₁ _ _ (fun k _ ↦ hF_nonneg k _) (fun k _ ↦ hF_mono k (subset_insert _ _))
    have hb : (∏ k ∈ K₂, F_h k (otherSuccess K_supply P h ω_other k)) ≤
        ∏ k ∈ K₂, F_h k (insert h (otherSuccess K_supply P h ω_other k)) :=
      prod_le_prod_nonneg K₂ _ _ (fun k _ ↦ hF_nonneg k _) (fun k _ ↦ hF_mono k (subset_insert _ _))
    have hc : 0 ≤ ∏ k ∈ univ \ (K₁ ∪ K₂),
        F_h k (restSuccess K_supply P h ω_other Q K₁ K₂ ω_rest k) :=
      Finset.prod_nonneg fun k _ ↦ hF_nonneg k _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (p h).2.1 (sub_nonneg.mpr (p h).2.2))
      (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)) hc

omit [DecidableEq K] in
private theorem prod_lt_prod_of_strictMono_insert [DecidableEq H]
    (F_h : K → Finset H → ℝ) (hF_pos : ∀ k S, 0 < F_h k S)
    (hF_strict : ∀ k, StrictMono (F_h k)) (h : H) (g : K → Finset H)
    (hg : ∀ k, h ∉ g k) {s : Finset K} (hs : s.Nonempty) :
    (∏ k ∈ s, F_h k (g k)) < ∏ k ∈ s, F_h k (insert h (g k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs not_nonempty_empty
  | @insert a t ha ih =>
      rw [prod_insert ha, prod_insert ha]
      have hlt_a : F_h a (g a) < F_h a (insert h (g a)) := hF_strict a (ssubset_insert (hg a))
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simp [hlt_a]
      · exact mul_lt_mul'' hlt_a (ih ht) (hF_pos a _).le (prod_nonneg fun k _ ↦ (hF_pos k _).le)

/-- **Strict `Key Proposition` (§7.3, `Remark \ref{NE and dominance}`)**: when $p_h \in (0, 1)$,
$K_1 \ne K_2$, and each $F_k^h$ is strictly positive and strictly increasing, merging $K_1$ and
$K_2$ strictly increases player $h$'s *ex post* expected payoff. -/
theorem keyProposition_exPost_strict [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval)
    (F_h : K → Finset H → ℝ) (hF_pos : ∀ k S, 0 < F_h k S)
    (hF_strict : ∀ k, StrictMono (F_h k)) (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (hp0 : 0 < (p h : ℝ)) (hp1 : (p h : ℝ) < 1)
    (ω_other : OtherShipmentIndex K_supply P h → Bool) (Q : Finpartition (K_supply h))
    {K₁ K₂ : Finset K} (hK₁ : K₁ ∈ Q.parts) (hK₂ : K₂ ∈ Q.parts) (hK₁₂ : K₁ ≠ K₂) :
    exPostExpectedPayoff K_supply p F_h P h ω_other Q <
      exPostExpectedPayoff K_supply p F_h P h ω_other (Q.mergeParts hK₁ hK₂) := by
  rw [← sub_pos, exPostExpectedPayoff_mergeParts_sub K_supply p F_h P h ω_other Q hK₁ hK₂ hK₁₂]
  refine Finset.sum_pos (fun ω_rest _ ↦ mul_pos (restWeight_pos hp0 hp1 Q K₁ K₂ ω_rest) ?_)
    univ_nonempty
  have ha : (∏ k ∈ K₁, F_h k (otherSuccess K_supply P h ω_other k)) <
      ∏ k ∈ K₁, F_h k (insert h (otherSuccess K_supply P h ω_other k)) :=
    prod_lt_prod_of_strictMono_insert F_h hF_pos hF_strict h _
      (notMem_otherSuccess K_supply P h ω_other) (Q.nonempty_of_mem_parts hK₁)
  have hb : (∏ k ∈ K₂, F_h k (otherSuccess K_supply P h ω_other k)) <
      ∏ k ∈ K₂, F_h k (insert h (otherSuccess K_supply P h ω_other k)) :=
    prod_lt_prod_of_strictMono_insert F_h hF_pos hF_strict h _
      (notMem_otherSuccess K_supply P h ω_other) (Q.nonempty_of_mem_parts hK₂)
  have hc : 0 < ∏ k ∈ univ \ (K₁ ∪ K₂),
      F_h k (restSuccess K_supply P h ω_other Q K₁ K₂ ω_rest k) :=
    Finset.prod_pos fun k _ ↦ hF_pos k _
  exact mul_pos (mul_pos (mul_pos (mul_pos hp0 (sub_pos.mpr hp1))
    (sub_pos.mpr ha)) (sub_pos.mpr hb)) hc

end TwoPartMerge

/-! ### 4. Coarsening induction (`thm: dominant`, §§5, 6.6, and 7.4) -/

section CoarseningInduction

variable {K H : Type*} [DecidableEq K]

private theorem exists_mergeStep_of_lt {s : Finset K} {Q R : Finpartition s} (hQR : Q < R) :
    ∃ (K₁ K₂ : Finset K) (hK₁ : K₁ ∈ Q.parts) (hK₂ : K₂ ∈ Q.parts),
      K₁ ≠ K₂ ∧ Q.mergeParts hK₁ hK₂ ≤ R := by
  have hnotSub : ¬ R.parts ⊆ Q.parts := by
    intro hsub
    have hle : R ≤ Q := fun C hC ↦ ⟨C, hsub hC, le_rfl⟩
    exact hQR.ne (le_antisymm hQR.le hle)
  obtain ⟨C, hCR, hCnotQ⟩ := Finset.not_subset.mp hnotSub
  have hC_eq : (Q.parts.filter (· ⊆ C)).biUnion id = C :=
    (Finpartition.le_iff_eq_biUnion.mp hQR.le) C hCR
  have hne_empty : (Q.parts.filter (· ⊆ C)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, biUnion_empty] at hC_eq
    exact R.ne_bot hCR hC_eq.symm
  obtain ⟨K₁, hK₁f⟩ := hne_empty
  obtain ⟨hK₁Q, hK₁C⟩ := mem_filter.mp hK₁f
  have hK₁_ssub : K₁ ⊂ C := ssubset_of_subset_of_ne hK₁C fun heq ↦ hCnotQ (heq ▸ hK₁Q)
  obtain ⟨x, hxC, hxnotK₁⟩ := Finset.exists_of_ssubset hK₁_ssub
  have hxs : x ∈ s := R.le hCR hxC
  let K₂ := Q.part x
  have hK₂Q : K₂ ∈ Q.parts := Q.part_mem.mpr hxs
  have hxK₂ : x ∈ K₂ := Q.mem_part hxs
  have hK₁₂ : K₁ ≠ K₂ := fun heq ↦ hxnotK₁ (heq ▸ hxK₂)
  obtain ⟨C', hC'R, hK₂C'⟩ := hQR.le hK₂Q
  have hCC' : C = C' := R.disjoint.elim hCR hC'R fun hdisj ↦
    False.elim (Finset.disjoint_left.mp hdisj hxC (hK₂C' hxK₂))
  have hK₂C : K₂ ⊆ C := hCC' ▸ hK₂C'
  refine ⟨K₁, K₂, hK₁Q, hK₂Q, hK₁₂, fun D hD ↦ ?_⟩
  rw [Finpartition.parts_mergeParts, mem_insert] at hD
  rcases hD with rfl | hD'
  · exact ⟨C, hCR, sup_le hK₁C hK₂C⟩
  · exact hQR.le (mem_of_mem_erase (mem_of_mem_erase hD'))

private theorem exPostExpectedPayoff_monotone_aux [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval)
    (F_h : K → Finset H → ℝ) (hF_nonneg : ∀ k S, 0 ≤ F_h k S)
    (hF_mono : ∀ k, Monotone (F_h k)) (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (ω_other : OtherShipmentIndex K_supply P h → Bool) :
    ∀ (n : ℕ) (Q R : Finpartition (K_supply h)),
      #Q.parts - #R.parts = n → Q ≤ R →
      exPostExpectedPayoff K_supply p F_h P h ω_other Q ≤
        exPostExpectedPayoff K_supply p F_h P h ω_other R
  | 0, Q, R, hn, hQR => by
      rcases eq_or_ne Q R with rfl | hne
      · exact le_rfl
      · have hcard := Finpartition.card_parts_lt_of_lt (lt_of_le_of_ne hQR hne)
        omega
  | n + 1, Q, R, hn, hQR => by
      rcases eq_or_ne Q R with rfl | hne
      · exact le_rfl
      · have hlt : Q < R := lt_of_le_of_ne hQR hne
        obtain ⟨K₁, K₂, hK₁, hK₂, hK₁₂, hmergeR⟩ := exists_mergeStep_of_lt hlt
        have hcard_m := Q.card_parts_mergeParts_add_one hK₁ hK₂ hK₁₂
        have hcard_lt := Finpartition.card_parts_lt_of_lt hlt
        have hn' : #(Q.mergeParts hK₁ hK₂).parts - #R.parts = n := by omega
        exact (keyProposition_exPost K_supply p F_h hF_nonneg hF_mono P h ω_other Q hK₁ hK₂).trans
          (exPostExpectedPayoff_monotone_aux K_supply p F_h hF_nonneg hF_mono P h ω_other
            n (Q.mergeParts hK₁ hK₂) R hn' hmergeR)

/-- ***Ex post* monotonicity under partition coarsening (`Remark \ref{ex post optimality}`, §7.4)**:
conditional on any realization $\omega_{\mathrm{other}}$ of the other players, if partition $R$ of
$K^h$ is coarser than $Q$ ($Q \le R$), then player $h$'s *ex post* expected payoff under $R$ is at
least that under $Q$. -/
theorem exPostExpectedPayoff_monotone [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval)
    (F_h : K → Finset H → ℝ) (hF_nonneg : ∀ k S, 0 ≤ F_h k S)
    (hF_mono : ∀ k, Monotone (F_h k)) (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (ω_other : OtherShipmentIndex K_supply P h → Bool) {Q R : Finpartition (K_supply h)}
    (hQR : Q ≤ R) :
    exPostExpectedPayoff K_supply p F_h P h ω_other Q ≤
      exPostExpectedPayoff K_supply p F_h P h ω_other R :=
  exPostExpectedPayoff_monotone_aux K_supply p F_h hF_nonneg hF_mono P h ω_other
    (#Q.parts - #R.parts) Q R rfl hQR

/-- ***Ex post* optimality of the single-block coarse partition
(`Remark \ref{ex post optimality}`)**: for every realization $\omega_{\mathrm{other}}$ of the
other players, bundling all commodities $K^h$ into the single shipment $\top$ maximizes player $h$'s
*ex post* expected payoff. -/
theorem exPostExpectedPayoff_le_top [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval)
    (F_h : K → Finset H → ℝ) (hF_nonneg : ∀ k S, 0 ≤ F_h k S)
    (hF_mono : ∀ k, Monotone (F_h k)) (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (ω_other : OtherShipmentIndex K_supply P h → Bool) (Q : Finpartition (K_supply h)) :
    exPostExpectedPayoff K_supply p F_h P h ω_other Q ≤
      exPostExpectedPayoff K_supply p F_h P h ω_other ⊤ :=
  exPostExpectedPayoff_monotone K_supply p F_h hF_nonneg hF_mono P h ω_other le_top

/-- **Strict *ex post* monotonicity under strict partition coarsening
(`Remark \ref{NE and dominance}`)**: if $p_h \in (0, 1)$, each $F_k^h$ is strictly positive and
strictly increasing, and $Q < R$, then player $h$'s *ex post* expected payoff strictly increases
from $Q$ to $R$. -/
theorem exPostExpectedPayoff_strictMono [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval)
    (F_h : K → Finset H → ℝ) (hF_pos : ∀ k S, 0 < F_h k S)
    (hF_strict : ∀ k, StrictMono (F_h k)) (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    (hp0 : 0 < (p h : ℝ)) (hp1 : (p h : ℝ) < 1)
    (ω_other : OtherShipmentIndex K_supply P h → Bool) {Q R : Finpartition (K_supply h)}
    (hQR : Q < R) :
    exPostExpectedPayoff K_supply p F_h P h ω_other Q <
      exPostExpectedPayoff K_supply p F_h P h ω_other R := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hK₁₂, hmergeR⟩ := exists_mergeStep_of_lt hQR
  exact lt_of_lt_of_le
    (keyProposition_exPost_strict K_supply p F_h hF_pos hF_strict P h hp0 hp1 ω_other Q
      hK₁ hK₂ hK₁₂)
    (exPostExpectedPayoff_monotone K_supply p F_h (fun k S ↦ (hF_pos k S).le)
      (fun k ↦ (hF_strict k).monotone) P h ω_other hmergeR)

/-- **`Proposition \ref{thm: dominant}` (§§5 & 6.6)**: fixing the shipping partitions of all
players $i \ne h$, if partition $R$ of $K^h$ is coarser than $Q$ ($Q \le R$), then player $h$'s
*ex ante* expected payoff satisfies $\Phi^h(\mathbf{P}_{-h}, Q) \le \Phi^h(\mathbf{P}_{-h}, R)$. -/
theorem playerExpectedPayoff_update_monotone [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval)
    (F_h : K → Finset H → ℝ) (hF_nonneg : ∀ k S, 0 ≤ F_h k S)
    (hF_mono : ∀ k, Monotone (F_h k)) (P : ∀ i : H, Finpartition (K_supply i)) (h : H)
    {Q R : Finpartition (K_supply h)} (hQR : Q ≤ R) :
    playerExpectedPayoff K_supply p F_h (Function.update P h Q) ≤
      playerExpectedPayoff K_supply p F_h (Function.update P h R) := by
  rw [playerExpectedPayoff_eq_expect_exPost K_supply p F_h P h Q,
    playerExpectedPayoff_eq_expect_exPost K_supply p F_h P h R,
    integral_bernoulliProdMeasure_fintype, tsum_fintype,
    integral_bernoulliProdMeasure_fintype, tsum_fintype]
  refine Finset.sum_le_sum fun ω_other _ ↦ mul_le_mul_of_nonneg_left
    (exPostExpectedPayoff_monotone K_supply p F_h hF_nonneg hF_mono P h ω_other hQR) ?_
  refine Finset.prod_nonneg fun y _ ↦ ?_
  split_ifs
  · exact (otherShipmentProb K_supply p P h y).2.1
  · exact sub_nonneg.mpr (otherShipmentProb K_supply p P h y).2.2

end CoarseningInduction

/-! ### 5. Strategic game dominance, unique Nash equilibrium, production, costs & incentives -/

section StrategicGameAndApplications

variable {K H : Type*} [DecidableEq K]

/-- Strategy $P_h$ of supplier $h$ is **dominant** (`Remark \ref{NE and dominance}`, §7.3) if it
is a best response to every profile $\mathbf{P}_{-h}$ of the other suppliers. -/
def IsDominantStrategy [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval) (F : H → K → Finset H → ℝ)
    (h : H) (P_h : Finpartition (K_supply h)) : Prop :=
  ∀ P : ∀ i : H, Finpartition (K_supply i),
    GameTheory.IsBestResponse (fun i Q ↦ playerExpectedPayoff K_supply p (F i) Q) h
      (Function.update P h P_h) P_h

/-- Strategy $P_h$ of supplier $h$ is **strictly dominant** (`Remark \ref{NE and dominance}`, §7.3)
if it is the unique best response to every profile $\mathbf{P}_{-h}$ of the other suppliers. -/
def IsStrictlyDominantStrategy [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval) (F : H → K → Finset H → ℝ)
    (h : H) (P_h : Finpartition (K_supply h)) : Prop :=
  ∀ (P : ∀ i : H, Finpartition (K_supply i)) (Q_h : Finpartition (K_supply h)),
    Q_h ≠ P_h →
      playerExpectedPayoff K_supply p (F h) (Function.update P h Q_h) <
        playerExpectedPayoff K_supply p (F h) (Function.update P h P_h)

/-- A profile of dominant strategies is a pure-strategy Nash equilibrium
(`Remark \ref{NE and dominance}`, §7.3). -/
theorem isNashEquilibrium_of_forall_isDominantStrategy [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval) (F : H → K → Finset H → ℝ)
    (P : ∀ h : H, Finpartition (K_supply h))
    (hdom : ∀ h : H, IsDominantStrategy K_supply p F h (P h)) :
    GameTheory.IsNashEquilibrium (fun h Q ↦ playerExpectedPayoff K_supply p (F h) Q) P := by
  rw [GameTheory.isNashEquilibrium_iff_forall_isBestResponse]
  intro h
  simpa only [Function.update_eq_self] using hdom h P

/-- If every player $h \in H$ has a strictly dominant strategy $P^*_h$, then $\mathbf{P}^*$ is the
unique pure-strategy Nash equilibrium of the game (`Remark \ref{NE and dominance}`, §7.3). -/
theorem eq_of_isNashEquilibrium_of_forall_isStrictlyDominantStrategy [Fintype K] [Fintype H]
    [DecidableEq H] (K_supply : H → Finset K) (p : H → unitInterval) (F : H → K → Finset H → ℝ)
    {P P_star : ∀ h : H, Finpartition (K_supply h)}
    (hsdom : ∀ h : H, IsStrictlyDominantStrategy K_supply p F h (P_star h))
    (hne : GameTheory.IsNashEquilibrium (fun h Q ↦ playerExpectedPayoff K_supply p (F h) Q) P) :
    P = P_star := by
  funext h
  by_contra hdiff
  have hlt := hsdom h P (P h) hdiff
  rw [Function.update_eq_self] at hlt
  exact not_lt_of_ge (GameTheory.isNashEquilibrium_iff.mp hne h (P_star h)) hlt

/-- **Dominance of the coarse partition (`Proposition \ref{thm: dominant}`, §5)**: bundling all
commodities $K^h$ into the single-block partition $\top$ is a dominant strategy for every player
$h \in H$. -/
theorem top_isDominantStrategy [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval) (F : H → K → Finset H → ℝ)
    (hF_nonneg : ∀ h k S, 0 ≤ F h k S) (hF_mono : ∀ h k, Monotone (F h k)) (h : H) :
    IsDominantStrategy K_supply p F h ⊤ := by
  intro P Q_h
  rw [Function.update_idem, Function.update_idem]
  exact playerExpectedPayoff_update_monotone K_supply p (F h) (hF_nonneg h) (hF_mono h) P h le_top

/-- **Strict dominance of the coarse partition (`Remark \ref{NE and dominance}`, §7.3)**: when
$p_i \in (0, 1)$ for all $i \in H$ and each $F_k^h$ is strictly positive and strictly increasing,
the single-block partition $\top$ is strictly dominant for player $h$. -/
theorem top_isStrictlyDominantStrategy [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval) (F : H → K → Finset H → ℝ)
    (hF_pos : ∀ h k S, 0 < F h k S) (hF_strict : ∀ h k, StrictMono (F h k)) (h : H)
    (hp0 : ∀ i : H, 0 < (p i : ℝ)) (hp1 : ∀ i : H, (p i : ℝ) < 1) :
    IsStrictlyDominantStrategy K_supply p F h ⊤ := by
  intro P Q_h hne
  rw [playerExpectedPayoff_eq_expect_exPost K_supply p (F h) P h Q_h,
    playerExpectedPayoff_eq_expect_exPost K_supply p (F h) P h ⊤,
    integral_bernoulliProdMeasure_fintype, tsum_fintype,
    integral_bernoulliProdMeasure_fintype, tsum_fintype]
  have hw_pos : ∀ ω_other : OtherShipmentIndex K_supply P h → Bool,
      0 < ∏ y : OtherShipmentIndex K_supply P h,
        if ω_other y then (otherShipmentProb K_supply p P h y : ℝ)
        else 1 - (otherShipmentProb K_supply p P h y : ℝ) := by
    intro ω_other
    refine Finset.prod_pos fun y _ ↦ ?_
    split_ifs
    · by_cases hyh : y.1.1 = h
      · exact absurd hyh y.1.2
      · simpa [otherShipmentProb, hyh] using hp0 y.1.1
    · by_cases hyh : y.1.1 = h
      · exact absurd hyh y.1.2
      · simpa [otherShipmentProb, hyh] using sub_pos.mpr (hp1 y.1.1)
  exact Finset.sum_lt_sum_of_nonempty univ_nonempty
    fun ω_other _ ↦ mul_lt_mul_of_pos_left
      (exPostExpectedPayoff_strictMono K_supply p (F h) (hF_pos h) (hF_strict h) P h (hp0 h) (hp1 h)
        ω_other (lt_of_le_of_ne le_top hne))
      (hw_pos ω_other)

/-- **Unique Nash equilibrium (`Remark \ref{NE and dominance}`, §7.3)**: when every supplier $h$
has arrival probability $p_h \in (0, 1)$ and strictly positive, strictly increasing factor functions
$F_k^h$, the coarse profile $\mathbf{C} = (\top)_{h \in H}$ is the unique pure-strategy Nash
equilibrium of the game. -/
theorem coarseProfile_unique_isNashEquilibrium [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval) (F : H → K → Finset H → ℝ)
    (hF_pos : ∀ h k S, 0 < F h k S) (hF_strict : ∀ h k, StrictMono (F h k))
    (hp0 : ∀ h : H, 0 < (p h : ℝ)) (hp1 : ∀ h : H, (p h : ℝ) < 1)
    (P : ∀ h : H, Finpartition (K_supply h)) :
    GameTheory.IsNashEquilibrium (fun h Q ↦ playerExpectedPayoff K_supply p (F h) Q) P ↔
      P = fun _ ↦ ⊤ := by
  refine ⟨fun hne ↦ eq_of_isNashEquilibrium_of_forall_isStrictlyDominantStrategy K_supply p F
      (fun h ↦ top_isStrictlyDominantStrategy K_supply p F hF_pos hF_strict h hp0 hp1)
      hne,
    fun hP ↦ hP ▸ isNashEquilibrium_of_forall_isDominantStrategy K_supply p F _
      (fun h ↦ top_isDominantStrategy K_supply p F (fun i k S ↦ (hF_pos i k S).le)
        (fun i k ↦ (hF_strict i k).monotone) h)⟩

/-- **`Proposition \ref{production claim 2}` (§§4 & 6.7)**: in the multi-input stochastic
production model with non-negative increasing commodity functions $F_k$, if $\mathbf{P}$ is
componentwise coarser than $\mathbf{Q}$ ($\forall h,\, Q^h \le P^h$), then the entrepreneur's
expected output satisfies $\Phi(\mathbf{Q}) \le \Phi(\mathbf{P})$. -/
theorem multiCommodityExpectedOutput_monotone [Fintype K] [Fintype H]
    (K_supply : H → Finset K) (p : H → unitInterval)
    (F : K → Finset H → ℝ) (hF_nonneg : ∀ k S, 0 ≤ F k S)
    (hF_mono : ∀ k, Monotone (F k))
    {Q P : ∀ h : H, Finpartition (K_supply h)} (hQP : ∀ h : H, Q h ≤ P h) :
    multiCommodityExpectedOutput K_supply p F Q ≤
      multiCommodityExpectedOutput K_supply p F P := by
  classical
  have hstep : ∀ s : Finset H,
      multiCommodityExpectedOutput K_supply p F Q ≤
        multiCommodityExpectedOutput K_supply p F
          (fun h ↦ if h ∈ s then P h else Q h) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert h s' hh ih =>
        refine ih.trans ?_
        let P_s : ∀ i : H, Finpartition (K_supply i) := fun i ↦ if i ∈ insert h s' then P i else Q i
        have hprev : (fun i ↦ if i ∈ s' then P i else Q i) = Function.update P_s h (Q h) := by
          ext i
          by_cases hih : i = h
          · subst hih
            simp [P_s, hh]
          · simp [P_s, hih]
        have hcurr : P_s = Function.update P_s h (P h) := by
          ext i
          by_cases hih : i = h
          · subst hih
            simp [P_s]
          · simp [P_s, hih]
        change multiCommodityExpectedOutput K_supply p F (fun i ↦ if i ∈ s' then P i else Q i) ≤
          multiCommodityExpectedOutput K_supply p F P_s
        rw [multiCommodityExpectedOutput_def, multiCommodityExpectedOutput_def, hprev]
        conv_rhs => rw [hcurr]
        exact playerExpectedPayoff_update_monotone K_supply p F hF_nonneg hF_mono P_s h (hQP h)
  simpa using hstep univ

/-- **Optimality of the coarse contract tuple (`Proposition \ref{production claim 2}`, §4)**:
the coarse contract tuple $\mathbf{C} = (\top)_{h \in H}$ maximizes the entrepreneur's expected
output $\Phi(\mathbf{P})$. -/
theorem multiCommodityExpectedOutput_le_top [Fintype K] [Fintype H]
    (K_supply : H → Finset K) (p : H → unitInterval)
    (F : K → Finset H → ℝ) (hF_nonneg : ∀ k S, 0 ≤ F k S)
    (hF_mono : ∀ k, Monotone (F k)) (Q : ∀ h : H, Finpartition (K_supply h)) :
    multiCommodityExpectedOutput K_supply p F Q ≤
      multiCommodityExpectedOutput K_supply p F (fun _ ↦ ⊤) :=
  multiCommodityExpectedOutput_monotone K_supply p F hF_nonneg hF_mono (fun _ ↦ le_top)

/-- Multi-input Cobb–Douglas factor function $F_k(S_k) = (\sum_{h \in S_k} x_k^h)^{\alpha_k}$
(`Remark` in §4). -/
noncomputable def multiCommodityCobbDouglas (x : H → K → ℝ) (α : K → ℝ)
    (k : K) (S : Finset H) : ℝ :=
  (∑ h ∈ S, x h k) ^ α k

omit [DecidableEq K] in
/-- When input endowments $x_k^h \ge 0$ and output elasticities $\alpha_k > 0$, each multi-input
Cobb–Douglas factor $F_k(S_k)$ is non-negative and monotone in $S_k$ (`Remark` in §4). -/
theorem multiCommodityCobbDouglas_monotone (x : H → K → ℝ) (hx : ∀ h k, 0 ≤ x h k)
    (α : K → ℝ) (hα : ∀ k, 0 < α k) (k : K) :
    Monotone (multiCommodityCobbDouglas x α k) := by
  intro S T hST
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun h _ ↦ hx h k)
    (Finset.sum_le_sum_of_subset_of_nonneg hST fun h _ _ ↦ hx h k) (hα k).le

/-- Total monetary shipping cost $\sum_{h \in H} \sum_{B \in P^h} c_h(B)$ across all suppliers
under partition profile $\mathbf{P}$ (`Remark \ref{costs}`, §7.2). -/
def totalShipmentCost [Fintype H] (K_supply : H → Finset K) (cost : H → Finset K → ℝ)
    (P : ∀ h : H, Finpartition (K_supply h)) : ℝ :=
  ∑ h : H, ∑ B ∈ (P h).parts, cost h B

private theorem sum_parts_cost_le_of_le_aux {s : Finset K} (c : Finset K → ℝ)
    (hc : ∀ B₁ B₂ : Finset K, Disjoint B₁ B₂ → c (B₁ ∪ B₂) ≤ c B₁ + c B₂) :
    ∀ (n : ℕ) (Q R : Finpartition s),
      #Q.parts - #R.parts = n → Q ≤ R →
      ∑ B ∈ R.parts, c B ≤ ∑ B ∈ Q.parts, c B
  | 0, Q, R, hn, hQR => by
      rcases eq_or_ne Q R with rfl | hne
      · exact le_rfl
      · have hcard := Finpartition.card_parts_lt_of_lt (lt_of_le_of_ne hQR hne)
        omega
  | n + 1, Q, R, hn, hQR => by
      rcases eq_or_ne Q R with rfl | hne
      · exact le_rfl
      · have hlt : Q < R := lt_of_le_of_ne hQR hne
        obtain ⟨K₁, K₂, hK₁, hK₂, hK₁₂, hmergeR⟩ := exists_mergeStep_of_lt hlt
        have hcard_m := Q.card_parts_mergeParts_add_one hK₁ hK₂ hK₁₂
        have hcard_lt := Finpartition.card_parts_lt_of_lt hlt
        have hn' : #(Q.mergeParts hK₁ hK₂).parts - #R.parts = n := by omega
        have hnotMem : K₁ ⊔ K₂ ∉ (Q.parts.erase K₁).erase K₂ := by
          rw [mem_erase, mem_erase]
          rintro ⟨-, hne1, hmem⟩
          exact Q.ne_bot hK₁ (disjoint_self.mp ((Q.disjoint hK₁ hmem hne1.symm).mono_right
            le_sup_left))
        have hstep : ∑ B ∈ (Q.mergeParts hK₁ hK₂).parts, c B ≤ ∑ B ∈ Q.parts, c B := by
          rw [Finpartition.parts_mergeParts, Finset.sum_insert hnotMem]
          have hsum1 := Finset.add_sum_erase (Q.parts.erase K₁) c (mem_erase.mpr ⟨hK₁₂.symm, hK₂⟩)
          have hsum2 := Finset.add_sum_erase Q.parts c hK₁
          have hsub : c (K₁ ⊔ K₂) ≤ c K₁ + c K₂ := hc K₁ K₂ (Q.disjoint hK₁ hK₂ hK₁₂)
          linarith
        exact (sum_parts_cost_le_of_le_aux c hc n (Q.mergeParts hK₁ hK₂) R hn' hmergeR).trans
          hstep

/-- **Subadditive shipping costs (`Remark \ref{costs}`, §7.2)**: when each supplier's shipment
cost function $c_h$ exhibits economies of scale
($c_h(B_1 \cup B_2) \le c_h(B_1) + c_h(B_2)$ for disjoint bundles $B_1, B_2$), coarser shipping
partitions reduce or maintain total shipping costs:
$\mathbf{Q} \le \mathbf{P} \implies \mathrm{Cost}(\mathbf{P}) \le \mathrm{Cost}(\mathbf{Q})$. -/
theorem totalShipmentCost_antitone [Fintype H] (K_supply : H → Finset K)
    (cost : H → Finset K → ℝ)
    (hcost : ∀ (h : H) (B₁ B₂ : Finset K),
      Disjoint B₁ B₂ → cost h (B₁ ∪ B₂) ≤ cost h B₁ + cost h B₂)
    {Q P : ∀ h : H, Finpartition (K_supply h)} (hQP : ∀ h : H, Q h ≤ P h) :
    totalShipmentCost K_supply cost P ≤ totalShipmentCost K_supply cost Q :=
  Finset.sum_le_sum fun h _ ↦ sum_parts_cost_le_of_le_aux (cost h) (hcost h)
    (#(Q h).parts - #(P h).parts) (Q h) (P h) rfl (hQP h)

/-- **Incentive compatibility via profit sharing (`Remark \ref{incentive compatibility}`, §7.5)**:
if the entrepreneur promises each supplier $h$ a non-negative profit share $\kappa_h \ge 0$ of total
output (modeled by $F_k^h(S) = \kappa_{h,k} F_k(S)$ with $\kappa_{h,k} \ge 0$, so
$F^h(\mathbf{S}) = (\prod_{k \in K} \kappa_{h,k}) F(\mathbf{S})$), then choosing the single-block
partition $\top$ is a dominant strategy for every supplier $h \in H$, implementing the principal's
optimal contract tuple. -/
theorem incentiveCompatible_profitShare_dominant [Fintype K] [Fintype H] [DecidableEq H]
    (K_supply : H → Finset K) (p : H → unitInterval)
    (F : K → Finset H → ℝ) (hF_nonneg : ∀ k S, 0 ≤ F k S) (hF_mono : ∀ k, Monotone (F k))
    (κ : H → K → ℝ) (hκ : ∀ h k, 0 ≤ κ h k) (h : H) :
    IsDominantStrategy K_supply p (fun i k S ↦ κ i k * F k S) h ⊤ :=
  top_isDominantStrategy K_supply p (fun i k S ↦ κ i k * F k S)
    (fun i k S ↦ mul_nonneg (hκ i k) (hF_nonneg k S))
    (fun i k _ _ hST ↦ mul_le_mul_of_nonneg_left (hF_mono k hST) (hκ i k)) h

/-! ### 6. Nontrivial intended-domain witnesses (`Fin 2`) -/

/-- Nontrivial two-commodity, two-supplier witness (`K = Fin 2`, `H = Fin 2`, `p = 1/2`,
`F_k(S) = |S| + 1`) showing that the discrete singleton shipping profile `⊥` achieves strictly
lower expected output than the coarse pooled profile `⊤`. -/
theorem exists_nontrivial_multiCommodity_strict :
    ∃ (K_supply : Fin 2 → Finset (Fin 2)) (p : Fin 2 → unitInterval)
      (F : Fin 2 → Finset (Fin 2) → ℝ),
      (∀ k S, 0 < F k S) ∧ (∀ k, StrictMono (F k)) ∧
      multiCommodityExpectedOutput K_supply p F (fun _ ↦ ⊥) <
        multiCommodityExpectedOutput K_supply p F (fun _ ↦ ⊤) := by
  let K_supply : Fin 2 → Finset (Fin 2) := fun _ ↦ univ
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let F : Fin 2 → Finset (Fin 2) → ℝ := fun _ S ↦ (S.card : ℝ) + 1
  have hF_pos : ∀ k S, 0 < F k S := fun _ S ↦ by positivity
  have hF_strict : ∀ k, StrictMono (F k) := fun _ S T hST ↦ by
    have hlt : (S.card : ℝ) < T.card := Nat.cast_lt.mpr (Finset.card_lt_card hST)
    dsimp [F]
    linarith
  have hbot_lt_top : (⊥ : Finpartition (K_supply 0)) < ⊤ :=
    Finpartition.bot_lt_of_card_parts_lt ⊤
      ((Finset.card_le_card (Finpartition.parts_top_subset _)).trans_lt (by simp [K_supply]))
  let botProf : ∀ i : Fin 2, Finpartition (K_supply i) := fun _ ↦ ⊥
  refine ⟨K_supply, p, F, hF_pos, hF_strict, ?_⟩
  have hstep0 :
      multiCommodityExpectedOutput K_supply p F botProf <
        multiCommodityExpectedOutput K_supply p F (Function.update botProf 0 ⊤) := by
    rw [multiCommodityExpectedOutput_def, multiCommodityExpectedOutput_def]
    conv_lhs => rw [← Function.update_eq_self 0 botProf]
    rw [playerExpectedPayoff_eq_expect_exPost K_supply p F botProf 0 ⊥,
      playerExpectedPayoff_eq_expect_exPost K_supply p F botProf 0 ⊤,
      integral_bernoulliProdMeasure_fintype, tsum_fintype,
      integral_bernoulliProdMeasure_fintype, tsum_fintype]
    have hw_pos : ∀ ω_other : OtherShipmentIndex K_supply botProf 0 → Bool,
        0 < ∏ y : OtherShipmentIndex K_supply botProf 0,
          if ω_other y then (otherShipmentProb K_supply p botProf 0 y : ℝ)
          else 1 - (otherShipmentProb K_supply p botProf 0 y : ℝ) := by
      intro ω_other
      refine Finset.prod_pos fun y _ ↦ ?_
      split_ifs
      · by_cases hy0 : y.1.1 = 0
        · exact absurd hy0 y.1.2
        · simp [otherShipmentProb, p, half]
      · by_cases hy0 : y.1.1 = 0
        · exact absurd hy0 y.1.2
        · norm_num [otherShipmentProb, hy0, p, half]
    exact Finset.sum_lt_sum_of_nonempty univ_nonempty
      fun ω_other _ ↦ mul_lt_mul_of_pos_left
        (exPostExpectedPayoff_strictMono K_supply p F hF_pos hF_strict
          botProf 0 (by norm_num [p, half]) (by norm_num [p, half]) ω_other hbot_lt_top)
        (hw_pos ω_other)
  have hstep1 :
      multiCommodityExpectedOutput K_supply p F (Function.update botProf 0 ⊤) ≤
        multiCommodityExpectedOutput K_supply p F (fun _ ↦ ⊤) :=
    multiCommodityExpectedOutput_monotone K_supply p F (fun k S ↦ (hF_pos k S).le)
      (fun k ↦ (hF_strict k).monotone) (fun i ↦ by fin_cases i <;> simp [botProf])
  exact hstep0.trans_le hstep1

/-- Nontrivial two-player shipping-partition game witness (`K = Fin 2`, `H = Fin 2`) where the
coarse profile `fun _ ↦ ⊤` is the unique pure-strategy Nash equilibrium and the discrete profile
`fun _ ↦ ⊥` fails to be a Nash equilibrium. -/
theorem exists_nontrivial_shippingGame_unique_ne :
    ∃ (K_supply : Fin 2 → Finset (Fin 2)) (p : Fin 2 → unitInterval)
      (F : Fin 2 → Fin 2 → Finset (Fin 2) → ℝ),
      GameTheory.IsNashEquilibrium (fun h Q ↦ playerExpectedPayoff K_supply p (F h) Q)
        (fun _ ↦ ⊤) ∧
      ¬ GameTheory.IsNashEquilibrium (fun h Q ↦ playerExpectedPayoff K_supply p (F h) Q)
        (fun _ ↦ ⊥) ∧
      ∀ P : ∀ h : Fin 2, Finpartition (K_supply h),
        GameTheory.IsNashEquilibrium (fun h Q ↦ playerExpectedPayoff K_supply p (F h) Q) P ↔
          P = fun _ ↦ ⊤ := by
  let K_supply : Fin 2 → Finset (Fin 2) := fun _ ↦ univ
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let F : Fin 2 → Fin 2 → Finset (Fin 2) → ℝ := fun _ _ S ↦ (S.card : ℝ) + 1
  have hpos : ∀ h k S, 0 < F h k S := fun _ _ S ↦ by positivity
  have hstrict : ∀ h k, StrictMono (F h k) := fun _ _ S T hST ↦ by
    have hlt : (S.card : ℝ) < T.card := Nat.cast_lt.mpr (Finset.card_lt_card hST)
    dsimp [F]
    linarith
  have hp0 : ∀ h : Fin 2, 0 < (p h : ℝ) := fun _ ↦ by norm_num [p, half]
  have hp1 : ∀ h : Fin 2, (p h : ℝ) < 1 := fun _ ↦ by norm_num [p, half]
  have hiff : ∀ P : ∀ h : Fin 2, Finpartition (K_supply h),
      GameTheory.IsNashEquilibrium (fun h Q ↦ playerExpectedPayoff K_supply p (F h) Q) P ↔
        P = fun _ ↦ ⊤ :=
    coarseProfile_unique_isNashEquilibrium K_supply p F hpos hstrict hp0 hp1
  refine ⟨K_supply, p, F, (hiff _).mpr rfl, fun hbot ↦ ?_, hiff⟩
  have heq := (hiff _).mp hbot
  have h0 : (⊥ : Finpartition (K_supply 0)) = ⊤ := congrFun heq 0
  exact (Finpartition.bot_lt_of_card_parts_lt (⊤ : Finpartition (K_supply 0))
    ((Finset.card_le_card (Finpartition.parts_top_subset _)).trans_lt
      (by simp [K_supply]))).ne h0

end StrategicGameAndApplications

end Papers.arxiv_2403_15957
