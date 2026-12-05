module

/- Source paper attribution (adapted work):
Adapted from Stephen Simons, "Faces of quasidensity", arXiv:2407.00479
(staged source `FacesArx07.tex`, 2025-10-06), https://arxiv.org/abs/2407.00479.
Copyright © 2024–2025 Stephen Simons, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
warranties (Section 5, Disclaimer of Warranties and Limitation of Liability).
Modifications: AI-generated Lean 4 formalization adapted from the LaTeX preprint;
nothing in this adaptation implies endorsement by the original author or licensor. -/

public import Papers.arxiv_2407_00479.BiconjugateNets
public import Papers.arxiv_2407_00479.TypeNI

/-!
# Equivalences of Quasidensity, Gossez Extensions, Type (D), and Type (WD)

Main equivalence theorems for maximally monotone and `CMQd` subsets of $B = E \times E^*$, ten-way
characterizations of the Gossez extension $M^\sharp \subseteq B^*$, biconjugate-net approximation of
elements of $M^\sharp$, sets of type `(D)` and type `(WD)`, Gossez's surjectivity theorem, and
nonreflexive tail-operator witnesses for Stephen Simons, *Faces of quasidensity*
(`arXiv:2407.00479`, Remark 4.3 and Sections 11 and 13).

## Main declarations

* `IsQuasidense.isTypeNI`,
  `not_isQuasidense_tailOpDual`,
  `not_isCMQd_tailOpDual`: every quasidense subset of $E \times E^*$ is of
  type
  `(NI)`, and the graph of the tail operator on $\ell_1$ is neither quasidense nor `CMQd`.
* `IsMaximalMonotoneSubset.tfae_quasidense`,
  `IsMaximalMonotoneSubset.isQuasidense_iff_isTypeNI`,
  `IsMaximalMonotoneSubset.isCMQd_iff_isTypeNI`,
  `IsMaximalMonotoneSubset.isQuasidense_iff_simonsF_nonneg`,
  `IsMaximalMonotoneSubset.isQuasidense_iff_infimalConv_simonsP_simonsR_nonpos`,
  `IsMaximalMonotoneSubset.isQuasidense_iff_infimalConv_simonsF_simonsR_simonsL_nonneg`:
  five-way equivalence on a real Banach space among quasidensity, type `(NI)`, $F_M \ge 0$,
  $P_M \mathbin{\square} r \le 0$, and $(F_M \mathbin{\square} \widetilde{r}) \circ L \ge 0$.
* `IsCMQd.tfae_mem_gossezExt`,
  `IsCMQd.mem_gossezExt_iff_simonsBiconj_simonsPhi_eq`: ten-way
  characterization of
  membership $b^* \in M^\sharp$ for a `CMQd` subset $M$ via $G_M$,
  $G_M \mathbin{\square} \widetilde{q}$, $F_M$, $\Phi_M^{**}(\widetilde{L} b^*)$, and
  $F_M \mathbin{\square} \widetilde{q}$.
* `IsCMQd.exists_net_gossezExt`: for any `CMQd` subset $M$ on a normed
  space and
  $b^* \in M^\sharp$, existence of a net $m_\alpha \in M$ with $L m_\alpha \to b^*$ in
  $\mathcal{T}_{\mathcal{NW}}$ and $\limsup_\alpha \|m_\alpha\| \le \|b^*\|$.
* `IsTypeD`, `IsTypeWD`,
  `IsTypeD.isTypeWD`,
  `IsTypeWD.isTypeNI`, `IsCMQd.isTypeD`: subsets
  of type `(D)`
  and type `(WD)`, universe-polymorphic net-reindexing constructors, and implications among
  `IsCMQd`, `IsTypeD`, `IsTypeWD`, and `IsTypeNI`.
* `IsMaximalMonotoneSubset.tfae_cmqd_typeD_typeWD`,
  `IsMaximalMonotoneSubset.isTypeNI_iff_isTypeD`,
  `IsMaximalMonotoneSubset.tfae_quasidense_all`,
  `opRange_opInv_gossezMultifun_add_opInv_dualitySet_eq_univ_of_isTypeD`,
  `isTypeD_tailOpC0InvGraph`,
  `not_isTypeD_gossezExt_tailOpC0InvGraph`: equivalence of `CMQd`, type
  `(D)`,
  type `(WD)`, and type `(NI)` on Banach spaces, Gossez's surjectivity theorem, and the
  Bueno–Svaiter / Simons predual tail-operator phenomenon on $c_0 \times \ell_1$.

## Source correspondence

Read against `FacesArx07.tex`:

* `\label{TAILrem}`: `not_isQuasidense_tailOpDual`,
  `not_isCMQd_tailOpDual`.
* `\label{EQUIVsec}`, `\label{EQUIVthm}`: `IsQuasidense.isTypeNI`,
  `IsMaximalMonotoneSubset.tfae_quasidense`,
  `IsMaximalMonotoneSubset.isQuasidense_iff_isTypeNI`,
  `IsMaximalMonotoneSubset.isCMQd_iff_isTypeNI`,
  `IsMaximalMonotoneSubset.isQuasidense_iff_simonsF_nonneg`,
  `IsMaximalMonotoneSubset.isQuasidense_iff_infimalConv_simonsP_simonsR_nonpos`,
  `IsMaximalMonotoneSubset.isQuasidense_iff_infimalConv_simonsF_simonsR_simonsL_nonneg`.
* `\label{EQthm}`: `IsCMQd.tfae_mem_gossezExt`,
  `IsCMQd.mem_gossezExt_iff_simonsG_eq_zero`,
  `IsCMQd.mem_gossezExt_iff_infimalConv_simonsG_simonsQ_eq_zero`,
  `IsCMQd.mem_gossezExt_iff_infimalConv_simonsG_simonsQ_nonneg`,
  `IsCMQd.mem_gossezExt_iff_simonsF_nonpos`,
  `IsCMQd.mem_gossezExt_iff_simonsF_eq_zero`,
  `IsCMQd.mem_gossezExt_iff_simonsBiconj_simonsPhi_eq`,
  `IsCMQd.mem_gossezExt_iff_simonsBiconj_simonsPhi_le`,
  `IsCMQd.mem_gossezExt_iff_infimalConv_simonsF_simonsQ_eq_zero`,
  `IsCMQd.mem_gossezExt_iff_infimalConv_simonsF_simonsQ_nonneg`.
* `\label{Dsec}`, `\label{PAIRSlem}`: `IsCMQd.exists_net_gossezExt`.
* `\label{Ddef}`: `IsTypeD`,
  `isTypeD_iff_norm_le`,
  `IsTypeD.of_forall_exists_net`, `IsTypeWD`,
  `isTypeWD_iff_norm_le`,
  `IsTypeWD.of_forall_exists_net`,
  `IsTypeD.isTypeWD`.
* `\label{Dthm}`: `IsTypeWD.isTypeNI`,
  `IsTypeD.isTypeNI`,
  `IsCMQd.isTypeD`, `IsCMQd.isTypeWD`,
  `IsMaximalMonotoneSubset.tfae_cmqd_typeD_typeWD`,
  `IsMaximalMonotoneSubset.isCMQd_iff_isTypeD`,
  `IsMaximalMonotoneSubset.isCMQd_iff_isTypeWD`,
  `IsMaximalMonotoneSubset.isTypeD_iff_isTypeWD`,
  `IsMaximalMonotoneSubset.isTypeNI_iff_isTypeD`,
  `IsMaximalMonotoneSubset.tfae_quasidense_all`.
* `\label{SURrem}`:
  `opRange_opInv_gossezMultifun_add_opInv_dualitySet_eq_univ_of_isTypeD`,
  `isCMQd_tailOpC0InvGraph`,
  `isTypeD_tailOpC0InvGraph`,
  `isTypeWD_tailOpC0InvGraph`,
  `not_isTypeD_tailOpDual`,
  `not_isTypeWD_tailOpDual`,
  `not_isCMQd_gossezExt_tailOpC0InvGraph`,
  `not_isTypeD_gossezExt_tailOpC0InvGraph`,
  `not_isTypeWD_gossezExt_tailOpC0InvGraph`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal ZeroAtInfty
namespace Papers.arxiv_2407_00479

/-! ### Private `EReal`, seminorm, and directed-set helpers -/

section PrivateHelpers

private lemma ereal_nonneg_of_forall_pos_neg_le {z : EReal}
    (h : ∀ {ε : ℝ}, 0 < ε → ((-ε : ℝ) : EReal) ≤ z) : (0 : EReal) ≤ z := by
  cases z with
  | bot => exact absurd (h zero_lt_one) (not_le_of_gt (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe s =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ by linarith [EReal.coe_le_coe_iff.mp (h hε)]

private lemma ereal_neg_nonpos_iff {z : EReal} : -z ≤ 0 ↔ (0 : EReal) ≤ z := by cases z <;> simp

private lemma ereal_coe_sub_eq_self_iff {r : ℝ} {z : EReal} :
    (r : EReal) - z = (r : EReal) ↔ z = 0 := by
  cases z with
  | bot | top => simp
  | coe u =>
    rw [← EReal.coe_sub, EReal.coe_eq_coe_iff, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by subst h; ring⟩

private lemma ereal_coe_sub_le_self_iff {r : ℝ} {z : EReal} :
    (r : EReal) - z ≤ (r : EReal) ↔ (0 : EReal) ≤ z := by
  cases z with
  | bot | top => simp
  | coe u =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma exists_norm_le_and_sq_sub_le_dual_apply {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (φ : StrongDual ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : X, ‖z‖ ≤ ‖φ‖ ∧ ‖φ‖ ^ 2 - ε ≤ φ z := by
  by_cases hφ0 : ‖φ‖ = 0
  · exact ⟨0, by simp [hφ0], by rw [hφ0]; simp [hε.le]⟩
  · have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
    set δ : ℝ := ε / ‖φ‖
    by_cases hle : ‖φ‖ ≤ δ
    · refine ⟨0, norm_zero.trans_le hφ_pos.le, ?_⟩
      have hmul : ‖φ‖ ^ 2 ≤ ε := by
        have h := mul_le_mul_of_nonneg_left hle hφ_pos.le
        rwa [← sq, mul_div_cancel₀ ε hφ_pos.ne'] at h
      simp only [map_zero]; linarith
    · push Not at hle
      have hr_pos : 0 < ‖φ‖ - δ := sub_pos.mpr hle
      obtain ⟨v, hv⟩ : ∃ v : X, (‖φ‖ - δ) * ‖v‖ < ‖φ v‖ := by
        by_contra! hall; exact (sub_lt_self ‖φ‖ (div_pos hε hφ_pos)).not_ge
          (φ.opNorm_le_bound hr_pos.le hall)
      have hv_pos : 0 < ‖v‖ := by
        by_contra! hv0
        have hv_eq : ‖v‖ = 0 := le_antisymm hv0 (norm_nonneg v)
        linarith [(mul_nonneg hr_pos.le (norm_nonneg v)).trans_lt hv,
          show ‖φ v‖ ≤ 0 by simpa [hv_eq] using φ.le_opNorm v]
      set s : ℝ := if 0 ≤ φ v then ‖φ‖ / ‖v‖ else -(‖φ‖ / ‖v‖)
      refine ⟨s • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs]
        have habs : |s| = ‖φ‖ / ‖v‖ := by
          simp only [s]; split_ifs <;> simp [abs_of_pos (div_pos hφ_pos hv_pos)]
        rw [habs, div_mul_cancel₀ ‖φ‖ hv_pos.ne']
      · have hs_eq : φ (s • v) = ‖φ‖ * (‖φ v‖ / ‖v‖) := by
          rw [map_smul, smul_eq_mul, Real.norm_eq_abs]; simp only [s]
          split_ifs with hφv
          · rw [abs_of_nonneg hφv, div_mul_eq_mul_div, mul_div_assoc]
          · push Not at hφv; rw [abs_of_neg hφv, neg_mul, ← mul_neg, div_mul_eq_mul_div,
              mul_div_assoc]
        have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hv_pos).mpr hv.le) hφ_pos.le
        rw [mul_sub, ← sq, mul_div_cancel₀ ε hφ_pos.ne'] at hmul
        exact hmul.trans_eq hs_eq.symm

private lemma exists_pnat_inv_lt {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ+, ((n₀ : ℕ) : ℝ)⁻¹ < ε :=
  let ⟨N, hN⟩ := exists_nat_one_div_lt hε
  ⟨⟨N + 1, Nat.succ_pos N⟩, by simpa [one_div] using hN⟩

private lemma norm_fst_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (b : PrimalDualProd X) : ‖b.fst‖ ≤ ‖b‖ := by
  have hsq : ‖b.fst‖ ^ 2 ≤ ‖b‖ ^ 2 := by rw [norm_sq_primalDualProd]; linarith [sq_nonneg ‖b.snd‖]
  nlinarith [norm_nonneg b.fst, norm_nonneg b]

private lemma norm_snd_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (b : PrimalDualProd X) : ‖b.snd‖ ≤ ‖b‖ := by
  have hsq : ‖b.snd‖ ^ 2 ≤ ‖b‖ ^ 2 := by rw [norm_sq_primalDualProd]; linarith [sq_nonneg ‖b.fst‖]
  nlinarith [norm_nonneg b.snd, norm_nonneg b]

private lemma exists_reindex_net.{u, v} {X : Type u} [Bornology X] {Y : Type u}
    {lY : Filter Y} {P : X → Prop} {f : X → Y}
    {D' : Type v} [Preorder D'] [IsDirected D' (· ≤ ·)] [Nonempty D']
    {m' : D' → X} (hP : ∀ α', P (m' α')) (hbdd : Bornology.IsBounded (Set.range m'))
    (htend : Filter.Tendsto (fun α' ↦ f (m' α')) Filter.atTop lY) :
    ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D) (m : D → X),
      (∀ α, P (m α)) ∧ Bornology.IsBounded (Set.range m) ∧
        Filter.Tendsto (fun α ↦ f (m α)) Filter.atTop lY := by
  let D : Type u := OrderDual {U : Set Y // U ∈ lY}
  let instDir : IsDirected D (· ≤ ·) :=
    ⟨fun U₁ U₂ ↦
      ⟨OrderDual.toDual ⟨U₁.ofDual.1 ∩ U₂.ofDual.1, Filter.inter_mem U₁.ofDual.2 U₂.ofDual.2⟩,
        Set.inter_subset_left, Set.inter_subset_right⟩⟩
  let instNe : Nonempty D := ⟨OrderDual.toDual ⟨Set.univ, Filter.univ_mem⟩⟩
  have hex (U : D) : ∃ α' : D', f (m' α') ∈ U.ofDual.1 := (htend.eventually U.ofDual.2).exists
  let idx : D → D' := fun U ↦ Classical.choose (hex U)
  exact ⟨D, inferInstance, instDir, instNe, fun U ↦ m' (idx U), fun U ↦ hP (idx U),
    hbdd.subset (Set.range_comp_subset_range idx m'), fun V hV ↦
      Filter.eventually_atTop.mpr ⟨OrderDual.toDual ⟨V, hV⟩,
        fun U hU ↦ hU (Classical.choose_spec (hex U))⟩⟩

end PrivateHelpers

/-! ### Section 11: Quasidensity implies Type (NI), the tail operator, and two equivalence sets -/

section QuasidenseImpliesTypeNI

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every quasidense subset `A` of `PrimalDualProd E` is of type `(NI)`. -/
theorem IsQuasidense.isTypeNI {A : Set (PrimalDualProd E)} (hA : IsQuasidense A) :
    IsTypeNI A := by
  rw [isTypeNI_iff]
  intro bStar
  refine ereal_nonneg_of_forall_pos_neg_le fun {ε} hε ↦ ?_
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨zStar, hz_norm, hz_eval⟩ :=
    exists_norm_le_and_sq_sub_le_dual_apply bStar.snd hδ
  set b : PrimalDualProd E := WithLp.toLp 2 (0, bStar.fst + zStar)
  obtain ⟨m, hm, hm_r⟩ := isQuasidense_iff_forall_pos.mp hA b hδ
  set dStar : PrimalDualProd (StrongDual ℝ E) := simonsL m - simonsL b
  set eStar : PrimalDualProd (StrongDual ℝ E) := simonsL b - bStar
  have hLb_sub : eStar = WithLp.toLp 2 (zStar, -bStar.snd) :=
    (WithLp.ext_iff 2).mpr (Prod.ext (by simp [eStar, b]) (by simp [eStar, b]))
  have hrt_le : simonsR eStar ≤ δ := by
    rw [hLb_sub, simonsR_toLp, neg_apply, norm_neg]
    linarith [pow_le_pow_left₀ (norm_nonneg zStar) hz_norm 2]
  have hq_le : simonsQ (simonsL m - bStar) < ε := by
    have h1 := sub_add_sub_cancel (simonsL m) (simonsL b) bStar ▸ simonsQ_add_le dStar eStar
    have hcs : ‖dStar‖ * ‖eStar‖ ≤ (1 / 2 : ℝ) * ‖dStar‖ ^ 2 + (1 / 2 : ℝ) * ‖eStar‖ ^ 2 := by
      nlinarith [sq_nonneg (‖dStar‖ - ‖eStar‖)]
    have hrd : simonsR dStar = simonsR (m - b) := by
      dsimp only [dStar]; rw [← map_sub, simonsR_simonsL]
    have h2δ : 2 * δ = ε := mul_div_cancel₀ ε two_ne_zero
    linarith [simonsR_apply dStar, simonsR_apply eStar]
  exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (le_simonsG_of_mem hm bStar)

end QuasidenseImpliesTypeNI

section TailOpNotQuasidense

/-- The graph of the tail operator `tailOpDual` on `ℓ₁` is not quasidense. -/
theorem not_isQuasidense_tailOpDual :
    ¬ IsQuasidense (linearMapGraph tailOpDual.toLinearMap) :=
  fun h ↦ not_isTypeNI_tailOpDual h.isTypeNI

/-- The graph of the tail operator `tailOpDual` on `ℓ₁` is not `CMQd`. -/
theorem not_isCMQd_tailOpDual :
    ¬ IsCMQd (linearMapGraph tailOpDual.toLinearMap) :=
  fun h ↦ not_isQuasidense_tailOpDual h.isQuasidense

end TailOpNotQuasidense

section FiveWayEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Five-way equivalence for quasidensity of maximally monotone sets.** On a real Banach space
`E`, for any maximally monotone subset `M` of `PrimalDualProd E`, `IsQuasidense M`, `IsTypeNI M`,
`F_M ≥ 0` on `B*`, `P_M □ r ≤ 0` on `B`, and `(F_M □ r̃) ∘ L ≥ 0` on `B` are equivalent. -/
theorem IsMaximalMonotoneSubset.tfae_quasidense {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    List.TFAE
      [IsQuasidense M,
       IsTypeNI M,
       ∀ bStar : PrimalDualProd (StrongDual ℝ E), (0 : EReal) ≤ simonsF M bStar,
       ∀ b : PrimalDualProd E,
         TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) b ≤ 0,
       ∀ b : PrimalDualProd E,
         (0 : EReal) ≤
           TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsR z : EReal)) (simonsL b)] := by
  tfae_have 1 → 2 := fun ha ↦ ha.isTypeNI
  tfae_have 2 → 3 := fun hb bStar ↦ (isTypeNI_iff.mp hb bStar).trans (hM.simonsG_le_simonsF bStar)
  tfae_have 3 → 4 := fun hc b ↦
    (hM.infimalConv_simonsP_simonsR_eq_zero_of_simonsF_nonneg hc b).le
  tfae_have 4 → 1 := fun hd ↦ (hM.isCMQd_of_infimalConv_simonsP_simonsR_nonpos hd).isQuasidense
  tfae_have 4 → 5 := fun hd b ↦ by
    have h := hd b
    rwa [hM.infimalConv_simonsP_simonsR_eq b, ereal_neg_nonpos_iff] at h
  tfae_have 5 → 4 := fun he b ↦ by
    rw [hM.infimalConv_simonsP_simonsR_eq b, ereal_neg_nonpos_iff]
    exact he b
  tfae_finish

/-- On a real Banach space, a maximally monotone subset `M` is quasidense if and only if it is of
type `(NI)`. -/
theorem IsMaximalMonotoneSubset.isQuasidense_iff_isTypeNI {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    IsQuasidense M ↔ IsTypeNI M :=
  hM.tfae_quasidense.out 1 2

/-- On a real Banach space, a maximally monotone subset `M` is `CMQd` if and only if it is of type
`(NI)`. -/
theorem IsMaximalMonotoneSubset.isCMQd_iff_isTypeNI {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    IsCMQd M ↔ IsTypeNI M := by
  rw [isCMQd_iff, ← hM.isQuasidense_iff_isTypeNI]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hM.isClosed, hM.isMonotoneSubset, h⟩⟩

/-- On a real Banach space, a maximally monotone subset `M` is quasidense if and only if
`0 ≤ F_M(b*)` for all `b* ∈ B*`. -/
theorem IsMaximalMonotoneSubset.isQuasidense_iff_simonsF_nonneg {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    IsQuasidense M ↔ ∀ bStar : PrimalDualProd (StrongDual ℝ E), (0 : EReal) ≤ simonsF M bStar :=
  hM.tfae_quasidense.out 1 3

/-- On a real Banach space, a maximally monotone subset `M` is quasidense if and only if
`(P_M □ r)(b) ≤ 0` for all `b ∈ B`. -/
theorem IsMaximalMonotoneSubset.isQuasidense_iff_infimalConv_simonsP_simonsR_nonpos
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M) :
    IsQuasidense M ↔
      ∀ b : PrimalDualProd E,
        TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) b ≤ 0 :=
  hM.tfae_quasidense.out 1 4

/-- On a real Banach space, a maximally monotone subset `M` is quasidense if and only if
`0 ≤ (F_M □ r̃)(L b)` for all `b ∈ B`. -/
theorem IsMaximalMonotoneSubset.isQuasidense_iff_infimalConv_simonsF_simonsR_simonsL_nonneg
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M) :
    IsQuasidense M ↔
      ∀ b : PrimalDualProd E,
        (0 : EReal) ≤
          TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsR z : EReal)) (simonsL b) :=
  hM.tfae_quasidense.out 1 5

end FiveWayEquivalence

section GossezExtCharacterizations

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Ten-way characterization of the Gossez extension of a `CMQd` set.** For any closed, monotone,
quasidense subset `M` of `PrimalDualProd E` on a real seminormed space `E` and any `b* ∈ B*`, the
conditions `G_M(b*) ≤ 0` (`b* ∈ gossezExt M`), `G_M(b*) = 0`, `(G_M □ q̃)(b*) = 0`,
`0 ≤ (G_M □ q̃)(b*)`, `F_M(b*) ≤ 0`, `F_M(b*) = 0`, `Φ_M**(L̃ b*) = q̃(b*)`,
`Φ_M**(L̃ b*) ≤ q̃(b*)`, `(F_M □ q̃)(b*) = 0`, and `0 ≤ (F_M □ q̃)(b*)` are all equivalent. -/
theorem IsCMQd.tfae_mem_gossezExt {M : Set (PrimalDualProd E)} (hM : IsCMQd M)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    List.TFAE
      [simonsG M bStar ≤ 0,
       simonsG M bStar = 0,
       TauCeti.infimalConv (simonsG M) (fun z ↦ (simonsQ z : EReal)) bStar = 0,
       (0 : EReal) ≤ TauCeti.infimalConv (simonsG M) (fun z ↦ (simonsQ z : EReal)) bStar,
       simonsF M bStar ≤ 0,
       simonsF M bStar = 0,
       simonsBiconj (simonsPhi M) (simonsL bStar) = (simonsQ bStar : EReal),
       simonsBiconj (simonsPhi M) (simonsL bStar) ≤ (simonsQ bStar : EReal),
       TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsQ z : EReal)) bStar = 0,
       (0 : EReal) ≤ TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsQ z : EReal)) bStar] := by
  have hmax : IsMaximalMonotoneSubset M := hM.isMaximalMonotoneSubset
  have hNI : IsTypeNI M := hM.isQuasidense.isTypeNI
  tfae_have 1 → 2 := fun ha ↦ le_antisymm ha (isTypeNI_iff.mp hNI bStar)
  tfae_have 2 → 3 := fun hb ↦ hNI.infimalConv_simonsG_simonsQ_eq_zero_of_eq_zero hb
  tfae_have 3 → 4 := fun hc ↦ hc.symm.le
  tfae_have 4 → 5 := fun hd ↦ by
    rw [simonsF_apply, ereal_neg_nonpos_iff]
    refine le_iInf fun b ↦ ?_
    rw [← simonsG_simonsL M b]
    exact hd.trans (TauCeti.infimalConv_le (simonsG M) (fun z ↦ (simonsQ z : EReal)) bStar
      (simonsL b))
  tfae_have 5 → 6 := fun he ↦
    le_antisymm he ((isTypeNI_iff.mp hNI bStar).trans (hmax.simonsG_le_simonsF bStar))
  tfae_have 6 → 7 := fun hf ↦ hNI.simonsBiconj_simonsPhi_simonsL_eq_of_simonsF_eq_zero hmax hf
  tfae_have 7 → 8 := fun hg ↦ hg.le
  tfae_have 7 → 9 := fun hg ↦
    ereal_coe_sub_eq_self_iff.mp ((hmax.simonsBiconj_simonsPhi_simonsL bStar).symm.trans hg)
  tfae_have 9 → 7 := fun hi ↦ by rw [hmax.simonsBiconj_simonsPhi_simonsL bStar, hi, sub_zero]
  tfae_have 8 → 10 := fun hh ↦
    ereal_coe_sub_le_self_iff.mp ((hmax.simonsBiconj_simonsPhi_simonsL bStar).symm.trans_le hh)
  tfae_have 10 → 8 := fun hj ↦
    (hmax.simonsBiconj_simonsPhi_simonsL bStar).trans_le (ereal_coe_sub_le_self_iff.mpr hj)
  tfae_have 10 → 1 := fun hj ↦ simonsG_le_iff.mpr fun m hm ↦ by
    have hle := hj.trans
      (TauCeti.infimalConv_le (simonsF M) (fun z ↦ (simonsQ z : EReal)) bStar (simonsL m))
    rw [hmax.simonsF_simonsL_of_mem hm, zero_add, simonsQ_sub_comm, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hle
    exact EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr hle)
  tfae_finish

/-- For a `CMQd` subset `M`, `b* ∈ gossezExt M` if and only if `G_M(b*) = 0`. -/
theorem IsCMQd.mem_gossezExt_iff_simonsG_eq_zero {M : Set (PrimalDualProd E)} (hM : IsCMQd M)
    {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ gossezExt M ↔ simonsG M bStar = 0 :=
  mem_gossezExt_iff_simonsG_nonpos.trans ((hM.tfae_mem_gossezExt bStar).out 1 2)

/-- For a `CMQd` subset `M`, `b* ∈ gossezExt M` if and only if `(G_M □ q̃)(b*) = 0`. -/
theorem IsCMQd.mem_gossezExt_iff_infimalConv_simonsG_simonsQ_eq_zero {M : Set (PrimalDualProd E)}
    (hM : IsCMQd M) {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ gossezExt M ↔
      TauCeti.infimalConv (simonsG M) (fun z ↦ (simonsQ z : EReal)) bStar = 0 :=
  mem_gossezExt_iff_simonsG_nonpos.trans ((hM.tfae_mem_gossezExt bStar).out 1 3)

/-- For a `CMQd` subset `M`, `b* ∈ gossezExt M` if and only if `0 ≤ (G_M □ q̃)(b*)`. -/
theorem IsCMQd.mem_gossezExt_iff_infimalConv_simonsG_simonsQ_nonneg {M : Set (PrimalDualProd E)}
    (hM : IsCMQd M) {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ gossezExt M ↔
      (0 : EReal) ≤ TauCeti.infimalConv (simonsG M) (fun z ↦ (simonsQ z : EReal)) bStar :=
  mem_gossezExt_iff_simonsG_nonpos.trans ((hM.tfae_mem_gossezExt bStar).out 1 4)

/-- For a `CMQd` subset `M`, `b* ∈ gossezExt M` if and only if `F_M(b*) ≤ 0`. -/
theorem IsCMQd.mem_gossezExt_iff_simonsF_nonpos {M : Set (PrimalDualProd E)} (hM : IsCMQd M)
    {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ gossezExt M ↔ simonsF M bStar ≤ 0 :=
  mem_gossezExt_iff_simonsG_nonpos.trans ((hM.tfae_mem_gossezExt bStar).out 1 5)

/-- For a `CMQd` subset `M`, `b* ∈ gossezExt M` if and only if `F_M(b*) = 0`. -/
theorem IsCMQd.mem_gossezExt_iff_simonsF_eq_zero {M : Set (PrimalDualProd E)} (hM : IsCMQd M)
    {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ gossezExt M ↔ simonsF M bStar = 0 :=
  mem_gossezExt_iff_simonsG_nonpos.trans ((hM.tfae_mem_gossezExt bStar).out 1 6)

/-- For a `CMQd` subset `M`, `b* ∈ gossezExt M` if and only if `Φ_M**(L̃ b*) = q̃(b*)`. -/
theorem IsCMQd.mem_gossezExt_iff_simonsBiconj_simonsPhi_eq {M : Set (PrimalDualProd E)}
    (hM : IsCMQd M) {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ gossezExt M ↔ simonsBiconj (simonsPhi M) (simonsL bStar) = (simonsQ bStar : EReal) :=
  mem_gossezExt_iff_simonsG_nonpos.trans ((hM.tfae_mem_gossezExt bStar).out 1 7)

/-- For a `CMQd` subset `M`, `b* ∈ gossezExt M` if and only if `Φ_M**(L̃ b*) ≤ q̃(b*)`. -/
theorem IsCMQd.mem_gossezExt_iff_simonsBiconj_simonsPhi_le {M : Set (PrimalDualProd E)}
    (hM : IsCMQd M) {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ gossezExt M ↔ simonsBiconj (simonsPhi M) (simonsL bStar) ≤ (simonsQ bStar : EReal) :=
  mem_gossezExt_iff_simonsG_nonpos.trans ((hM.tfae_mem_gossezExt bStar).out 1 8)

/-- For a `CMQd` subset `M`, `b* ∈ gossezExt M` if and only if `(F_M □ q̃)(b*) = 0`. -/
theorem IsCMQd.mem_gossezExt_iff_infimalConv_simonsF_simonsQ_eq_zero {M : Set (PrimalDualProd E)}
    (hM : IsCMQd M) {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ gossezExt M ↔
      TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsQ z : EReal)) bStar = 0 :=
  mem_gossezExt_iff_simonsG_nonpos.trans ((hM.tfae_mem_gossezExt bStar).out 1 9)

/-- For a `CMQd` subset `M`, `b* ∈ gossezExt M` if and only if `0 ≤ (F_M □ q̃)(b*)`. -/
theorem IsCMQd.mem_gossezExt_iff_infimalConv_simonsF_simonsQ_nonneg {M : Set (PrimalDualProd E)}
    (hM : IsCMQd M) {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ gossezExt M ↔
      (0 : EReal) ≤ TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsQ z : EReal)) bStar :=
  mem_gossezExt_iff_simonsG_nonpos.trans ((hM.tfae_mem_gossezExt bStar).out 1 10)

end GossezExtCharacterizations

/-! ### Section 13: Approximating nets in `M♯`, Type (D), and Type (WD) -/

section GossezExtApproximatingNet

universe u

/-- **Approximating net lemma for `gossezExt M` when `M` is `CMQd`.** On a real normed space `E`,
for every `CMQd` subset `M` of `PrimalDualProd E` and every `b* ∈ gossezExt M`, there exist a
nonempty directed set `D` and a net `m : D → PrimalDualProd E` of elements of `M` such that
`L(m_α) → b*` in `tnwTopology E` (i.e., `‖(m_α).snd - b*.fst‖ → 0` and `(m_α).fst^ → b*.snd` in
`w(E**, E*)`), `‖m_α‖` is eventually bounded above, and `limsup_α ‖m_α‖ ≤ ‖b*‖`. -/
theorem IsCMQd.exists_net_gossezExt {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)} (hM : IsCMQd M)
    {bStar : PrimalDualProd (StrongDual ℝ E)} (hbStar : bStar ∈ gossezExt M) :
    ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D)
      (m : D → PrimalDualProd E),
      (∀ α, m α ∈ M) ∧
        Filter.Tendsto (fun α ↦ simonsL (m α)) Filter.atTop (@nhds _ (tnwTopology E) bStar) ∧
        Filter.Tendsto (fun α ↦ ‖(m α).snd - bStar.fst‖) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto
          (fun α ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ E (m α).fst))
          Filter.atTop (𝓝 (StrongDual.toWeakDual bStar.snd)) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun α ↦ ‖m α‖) ∧
        Filter.limsup (fun α ↦ ‖m α‖) Filter.atTop ≤ ‖bStar‖ := by
  have hmax : IsMaximalMonotoneSubset M := hM.isMaximalMonotoneSubset
  have hbiconj : simonsBiconj (simonsPhi M) (simonsL bStar) = (simonsQ bStar : EReal) :=
    hM.mem_gossezExt_iff_simonsBiconj_simonsPhi_eq.mp hbStar
  have h0_top : simonsBiconj (simonsPhi M) (simonsL bStar) ≠ ⊤ := hbiconj ▸ EReal.coe_ne_top _
  have h0_bot : simonsBiconj (simonsPhi M) (simonsL bStar) ≠ ⊥ := hbiconj ▸ EReal.coe_ne_bot _
  obtain ⟨D₀, instPre₀, instDir₀, instNe₀, b, hb_phi, -, -, -, -, -, -, hb_tnw, hb_bdd,
    hb_limsup, hb_q⟩ :=
    exists_net_simonsBiconj_simonsL hmax.isPCLSC_simonsPhi bStar h0_top h0_bot
  obtain ⟨d₀⟩ := instNe₀
  let D : Type u := D₀ × ℕ+
  let instDir : IsDirected D (· ≤ ·) :=
    ⟨fun p q ↦ by
      obtain ⟨r, hp, hq⟩ := @exists_ge_ge D₀ _ instDir₀ p.1 q.1
      exact ⟨(r, max p.2 q.2), ⟨hp, le_max_left _ _⟩, ⟨hq, le_max_right _ _⟩⟩⟩
  let instNe : Nonempty D := ⟨(d₀, 1)⟩
  have hfst_atTop : Filter.Tendsto (Prod.fst : D → D₀) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun α₀ ↦
      Filter.eventually_atTop.mpr ⟨(α₀, 1), fun p hp ↦ hp.1⟩
  have hex_m (p : D) : ∃ x ∈ M, simonsR (x - b p.1) < ((p.2 : ℕ) : ℝ)⁻¹ :=
    isQuasidense_iff_forall_pos.mp hM.isQuasidense (b p.1)
      (inv_pos.mpr (Nat.cast_pos.mpr p.2.pos))
  let m : D → PrimalDualProd E := fun p ↦ Classical.choose (hex_m p)
  have hm_mem (p : D) : m p ∈ M := (Classical.choose_spec (hex_m p)).1
  have hm_R (p : D) : simonsR (m p - b p.1) < ((p.2 : ℕ) : ℝ)⁻¹ :=
    (Classical.choose_spec (hex_m p)).2
  have hP_ev {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ α : D₀ in Filter.atTop,
      simonsP M (b α) < ((2 * δ : ℝ) : EReal) := by
    have hphi_ev : ∀ᶠ α : D₀ in Filter.atTop,
        simonsPhi M (b α) < ((simonsQ bStar + δ : ℝ) : EReal) :=
      Filter.eventually_lt_of_limsup_lt
        (hb_phi.trans_lt (hbiconj ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ)))
    filter_upwards [hphi_ev, (tendsto_order.mp hb_q).1 (simonsQ bStar - δ) (sub_lt_self _ hδ)]
      with α hphi hq
    rw [simonsPhi_apply] at hphi
    have hp_top : simonsP M (b α) ≠ ⊤ := fun ht ↦
      not_top_lt ((EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)).symm.trans_lt (ht ▸ hphi))
    have hpα : simonsP M (b α) = ((simonsP M (b α)).toReal : EReal) :=
      (EReal.coe_toReal hp_top (hmax.simonsP_ne_bot (b α))).symm
    rw [hpα, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hphi
    rw [hpα, EReal.coe_lt_coe_iff]; linarith
  have hdiff_sq_tendsto :
      Filter.Tendsto (fun p : D ↦ (1 / 2 : ℝ) * ‖m p - b p.1‖ ^ 2) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    set δ : ℝ := ε / 3
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    obtain ⟨n₀, hn₀⟩ := exists_pnat_inv_lt hδ
    have hn_ev : ∀ᶠ p : D in Filter.atTop, ((p.2 : ℕ) : ℝ)⁻¹ < δ :=
      Filter.eventually_atTop.mpr ⟨(d₀, n₀), fun p hp ↦
        (inv_anti₀ (Nat.cast_pos.mpr n₀.pos) (Nat.cast_le.mpr hp.2)).trans_lt hn₀⟩
    filter_upwards [hfst_atTop.eventually (hP_ev hδ), hn_ev] with p hp_P hp_n
    have hbound := half_norm_sub_sq_le_simonsR_add_simonsP (b := b p.1) (hm_mem p)
    have hsum_lt : (simonsR (m p - b p.1) : EReal) + simonsP M (b p.1) < (ε : EReal) :=
      (EReal.add_lt_add (EReal.coe_lt_coe_iff.mpr ((hm_R p).trans hp_n)) hp_P).trans_le
        (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp only [δ]; linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact EReal.coe_lt_coe_iff.mp (hbound.trans_lt hsum_lt)
  have hdiff_tendsto : Filter.Tendsto (fun p : D ↦ ‖m p - b p.1‖) Filter.atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (show Filter.Tendsto (fun p : D ↦ ‖m p - b p.1‖ ^ 2) Filter.atTop (𝓝 0) by
        simpa using hdiff_sq_tendsto.const_mul 2)
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  obtain ⟨hb_snd, hb_eval⟩ := tendsto_tnwTopology_iff_norm_and_eval.mp hb_tnw
  simp only [simonsL_fst, simonsL_snd, NormedSpace.dual_def] at hb_snd hb_eval
  have hm_snd : Filter.Tendsto (fun p : D ↦ ‖(m p).snd - bStar.fst‖) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdiff_tendsto.add (hb_snd.comp hfst_atTop))
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    calc ‖(m p).snd - bStar.fst‖
        = ‖((m p - b p.1).snd) + ((b p.1).snd - bStar.fst)‖ := by simp [WithLp.sub_snd]
      _ ≤ ‖(m p - b p.1).snd‖ + ‖(b p.1).snd - bStar.fst‖ := norm_add_le _ _
      _ ≤ ‖m p - b p.1‖ + ‖(b p.1).snd - bStar.fst‖ :=
          add_le_add (norm_snd_le (m p - b p.1)) le_rfl
  have hm_tnw :
      Filter.Tendsto (fun p : D ↦ simonsL (m p)) Filter.atTop (@nhds _ (tnwTopology E) bStar) := by
    refine tendsto_tnwTopology_iff_norm_and_eval.mpr ⟨by simpa only [simonsL_fst] using hm_snd,
      fun wStar ↦ ?_⟩
    have hdiff_eval :
        Filter.Tendsto (fun p : D ↦ wStar (m p - b p.1).fst) Filter.atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hdiff_tendsto.const_mul ‖wStar‖) (fun _ ↦ norm_nonneg _) fun p ↦ ?_
      simpa [sub_zero] using (wStar.le_opNorm (m p - b p.1).fst).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (m p - b p.1)) (norm_nonneg wStar))
    have hsum_eval := zero_add (bStar.snd wStar) ▸ hdiff_eval.add ((hb_eval wStar).comp hfst_atTop)
    exact hsum_eval.congr fun p ↦ by simp [WithLp.sub_fst, map_sub, NormedSpace.dual_def]
  have hm_weak := (tendsto_simonsL_tnwTopology_iff.mp hm_tnw).2
  have hnorm_ev {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p : D in Filter.atTop, ‖m p‖ ≤ ‖bStar‖ + ε := by
    have hb_ev := Filter.eventually_lt_of_limsup_lt
      (hb_limsup.trans_lt (lt_add_of_pos_right _ (half_pos hε))) hb_bdd
    filter_upwards [hfst_atTop.eventually hb_ev,
        (tendsto_order.mp hdiff_tendsto).2 (ε / 2) (half_pos hε)] with p hp_b hp_d
    have hpb' : ‖b p.1‖ < ‖bStar‖ + ε / 2 := hp_b
    linarith [norm_le_insert' (m p) (b p.1)]
  have hm_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun p : D ↦ ‖m p‖) :=
    Filter.isBoundedUnder_of_eventually_le (hnorm_ev zero_lt_one)
  have hm_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun p : D ↦ ‖m p‖) :=
    (Filter.isBoundedUnder_of (r := (· ≥ ·)) ⟨0, fun p ↦ norm_nonneg _⟩).isCoboundedUnder_le
  exact ⟨D, inferInstance, instDir, instNe, m, hm_mem, hm_tnw, hm_snd, hm_weak, hm_bdd,
    le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hm_cobdd (hnorm_ev hε)⟩

end GossezExtApproximatingNet

section TypeDAndTypeWD

universe u v

/-- A subset `M` of `PrimalDualProd E` is *of type (D)* if for every `b* ∈ gossezExt M` there exist
a nonempty directed set `D` and a bounded net `m : D → PrimalDualProd E` in `M` such that
`L(m_α) → b*` in `tnwTopology E`. -/
def IsTypeD {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set (PrimalDualProd E)) : Prop :=
  ∀ bStar ∈ gossezExt M,
    ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D)
      (m : D → PrimalDualProd E),
      (∀ α, m α ∈ M) ∧ Bornology.IsBounded (Set.range m) ∧
        Filter.Tendsto (fun α ↦ simonsL (m α)) Filter.atTop (@nhds _ (tnwTopology E) bStar)

theorem isTypeD_def {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set (PrimalDualProd E)) :
    IsTypeD M ↔
      ∀ bStar ∈ gossezExt M,
        ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D)
          (m : D → PrimalDualProd E),
          (∀ α, m α ∈ M) ∧ Bornology.IsBounded (Set.range m) ∧
            Filter.Tendsto (fun α ↦ simonsL (m α)) Filter.atTop (@nhds _ (tnwTopology E) bStar) :=
  (Iff.rfl)

@[grind =]
theorem isTypeD_iff {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)} :
    IsTypeD M ↔
      ∀ bStar ∈ gossezExt M,
        ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D)
          (m : D → PrimalDualProd E),
          (∀ α, m α ∈ M) ∧ Bornology.IsBounded (Set.range m) ∧
            Filter.Tendsto (fun α ↦ simonsL (m α)) Filter.atTop (@nhds _ (tnwTopology E) bStar) :=
  (Iff.rfl)

/-- Explicit norm-bound characterization of `IsTypeD` via `∃ K : ℝ, ∀ α, ‖m α‖ ≤ K`. -/
theorem isTypeD_iff_norm_le {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)} :
    IsTypeD M ↔
      ∀ bStar ∈ gossezExt M,
        ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D)
          (m : D → PrimalDualProd E) (K : ℝ),
          (∀ α, m α ∈ M) ∧ (∀ α, ‖m α‖ ≤ K) ∧
            Filter.Tendsto (fun α ↦ simonsL (m α)) Filter.atTop
              (@nhds _ (tnwTopology E) bStar) := by
  rw [isTypeD_iff]
  refine forall₂_congr fun bStar _ ↦ ?_
  constructor
  · rintro ⟨D, instPre, instDir, instNe, m, hm, hbdd, htend⟩
    obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.mp hbdd
    exact ⟨D, instPre, instDir, instNe, m, K, hm, fun α ↦ hK (m α) (mem_range_self α), htend⟩
  · rintro ⟨D, instPre, instDir, instNe, m, K, hm, hK, htend⟩
    refine ⟨D, instPre, instDir, instNe, m, hm, isBounded_iff_forall_norm_le.mpr ⟨K, ?_⟩, htend⟩
    rintro _ ⟨α, rfl⟩
    exact hK α

/-- Universe-polymorphic constructor for `IsTypeD`: bounded approximating nets indexed in any
universe `Type v` can be reindexed over neighborhoods in `Type u`. -/
theorem IsTypeD.of_forall_exists_net {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)}
    (h : ∀ bStar ∈ gossezExt M,
      ∃ (D' : Type v) (_ : Preorder D') (_ : IsDirected D' (· ≤ ·)) (_ : Nonempty D')
        (m' : D' → PrimalDualProd E),
        (∀ α', m' α' ∈ M) ∧ Bornology.IsBounded (Set.range m') ∧
          Filter.Tendsto (fun α' ↦ simonsL (m' α')) Filter.atTop (@nhds _ (tnwTopology E) bStar)) :
    IsTypeD M := by
  rw [isTypeD_iff]
  intro bStar hbStar
  obtain ⟨D', instPre, instDir, instNe, m', hm', hbdd, htend⟩ := h bStar hbStar
  exact exists_reindex_net hm' hbdd htend

/-- A subset `M` of `PrimalDualProd E` is *of type (WD)* if for every `b* ∈ gossezExt M` there exist
a nonempty directed set `D` and a bounded net `m : D → PrimalDualProd E` in `M` such that
`‖(m_α).snd - b*.fst‖ → 0`. -/
def IsTypeWD {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set (PrimalDualProd E)) : Prop :=
  ∀ bStar ∈ gossezExt M,
    ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D)
      (m : D → PrimalDualProd E),
      (∀ α, m α ∈ M) ∧ Bornology.IsBounded (Set.range m) ∧
        Filter.Tendsto (fun α ↦ ‖(m α).snd - bStar.fst‖) Filter.atTop (𝓝 0)

theorem isTypeWD_def {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set (PrimalDualProd E)) :
    IsTypeWD M ↔
      ∀ bStar ∈ gossezExt M,
        ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D)
          (m : D → PrimalDualProd E),
          (∀ α, m α ∈ M) ∧ Bornology.IsBounded (Set.range m) ∧
            Filter.Tendsto (fun α ↦ ‖(m α).snd - bStar.fst‖) Filter.atTop (𝓝 0) :=
  (Iff.rfl)

@[grind =]
theorem isTypeWD_iff {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)} :
    IsTypeWD M ↔
      ∀ bStar ∈ gossezExt M,
        ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D)
          (m : D → PrimalDualProd E),
          (∀ α, m α ∈ M) ∧ Bornology.IsBounded (Set.range m) ∧
            Filter.Tendsto (fun α ↦ ‖(m α).snd - bStar.fst‖) Filter.atTop (𝓝 0) :=
  (Iff.rfl)

/-- Explicit norm-bound characterization of `IsTypeWD` via `∃ K : ℝ, ∀ α, ‖m α‖ ≤ K`. -/
theorem isTypeWD_iff_norm_le {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)} :
    IsTypeWD M ↔
      ∀ bStar ∈ gossezExt M,
        ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D)
          (m : D → PrimalDualProd E) (K : ℝ),
          (∀ α, m α ∈ M) ∧ (∀ α, ‖m α‖ ≤ K) ∧
            Filter.Tendsto (fun α ↦ ‖(m α).snd - bStar.fst‖) Filter.atTop (𝓝 0) := by
  rw [isTypeWD_iff]
  refine forall₂_congr fun bStar _ ↦ ?_
  constructor
  · rintro ⟨D, instPre, instDir, instNe, m, hm, hbdd, htend⟩
    obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.mp hbdd
    exact ⟨D, instPre, instDir, instNe, m, K, hm, fun α ↦ hK (m α) (mem_range_self α), htend⟩
  · rintro ⟨D, instPre, instDir, instNe, m, K, hm, hK, htend⟩
    refine ⟨D, instPre, instDir, instNe, m, hm, isBounded_iff_forall_norm_le.mpr ⟨K, ?_⟩, htend⟩
    rintro _ ⟨α, rfl⟩
    exact hK α

/-- Universe-polymorphic constructor for `IsTypeWD`: bounded dual-norm-approximating nets indexed in
any universe `Type v` can be reindexed in `Type u`. -/
theorem IsTypeWD.of_forall_exists_net {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)}
    (h : ∀ bStar ∈ gossezExt M,
      ∃ (D' : Type v) (_ : Preorder D') (_ : IsDirected D' (· ≤ ·)) (_ : Nonempty D')
        (m' : D' → PrimalDualProd E),
        (∀ α', m' α' ∈ M) ∧ Bornology.IsBounded (Set.range m') ∧
          Filter.Tendsto (fun α' ↦ ‖(m' α').snd - bStar.fst‖) Filter.atTop (𝓝 0)) :
    IsTypeWD M := by
  rw [isTypeWD_iff]
  intro bStar hbStar
  obtain ⟨D', instPre, instDir, instNe, m', hm', hbdd, htend⟩ := h bStar hbStar
  have htend' : Filter.Tendsto (fun α' ↦ (m' α').snd) Filter.atTop (𝓝 bStar.fst) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend
  obtain ⟨D, instPreD, instDirD, instNeD, m, hm, hbddD, htendD⟩ :=
    exists_reindex_net (f := fun b : PrimalDualProd E ↦ b.snd) hm' hbdd htend'
  exact ⟨D, instPreD, instDirD, instNeD, m, hm, hbddD,
    tendsto_iff_norm_sub_tendsto_zero.mp htendD⟩

/-- Every subset of `PrimalDualProd E` of type `(D)` is also of type `(WD)`. -/
theorem IsTypeD.isTypeWD {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)} (hM : IsTypeD M) : IsTypeWD M := by
  rw [isTypeWD_iff]
  intro bStar hbStar
  obtain ⟨D, instPre, instDir, instNe, m, hm, hbdd, htend⟩ := isTypeD_iff.mp hM bStar hbStar
  exact ⟨D, instPre, instDir, instNe, m, hm, hbdd, (tendsto_simonsL_tnwTopology_iff.mp htend).1⟩

/-- Every subset of `PrimalDualProd E` of type `(WD)` is of type `(NI)`. -/
theorem IsTypeWD.isTypeNI {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)} (hM : IsTypeWD M) : IsTypeNI M := by
  rw [isTypeNI_iff]
  intro bStar
  by_contra! hlt
  obtain ⟨D, instPre, instDir, instNe, m, K, hm, hK, htend⟩ :=
    isTypeWD_iff_norm_le.mp hM bStar (mem_gossezExt_iff_simonsG_nonpos.mpr hlt.le)
  set C : ℝ := max K 0 + ‖bStar.snd‖
  have hq_le (α : D) : simonsQ (simonsL (m α) - bStar) ≤ C * ‖(m α).snd - bStar.fst‖ := by
    rw [simonsQ_def, WithLp.sub_fst, WithLp.sub_snd, simonsL_fst, simonsL_snd]
    have hop :
        (NormedSpace.inclusionInDoubleDual ℝ E (m α).fst - bStar.snd) ((m α).snd - bStar.fst) ≤
          ‖NormedSpace.inclusionInDoubleDual ℝ E (m α).fst - bStar.snd‖ *
            ‖(m α).snd - bStar.fst‖ :=
      (le_abs_self _).trans (Real.norm_eq_abs _ ▸
        (NormedSpace.inclusionInDoubleDual ℝ E (m α).fst - bStar.snd).le_opNorm
          ((m α).snd - bStar.fst))
    have hnorm_bidual : ‖NormedSpace.inclusionInDoubleDual ℝ E (m α).fst - bStar.snd‖ ≤ C := by
      have h1 := norm_sub_le (NormedSpace.inclusionInDoubleDual ℝ E (m α).fst) bStar.snd
      have h2 : ‖NormedSpace.inclusionInDoubleDual ℝ E (m α).fst‖ ≤ max K 0 :=
        ((NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).norm_map (m α).fst).le.trans
          ((norm_fst_le (m α)).trans ((hK α).trans (le_max_left K 0)))
      dsimp only [C]; linarith
    exact hop.trans (mul_le_mul_of_nonneg_right hnorm_bidual (norm_nonneg _))
  refine not_lt_of_ge (ereal_nonneg_of_forall_pos_neg_le fun {ε} hε ↦ ?_) hlt
  have hrhs_tend : Filter.Tendsto (fun α : D ↦ C * ‖(m α).snd - bStar.fst‖) Filter.atTop (𝓝 0) :=
    by simpa using htend.const_mul C
  obtain ⟨α, hα⟩ := ((tendsto_order.mp hrhs_tend).2 ε hε).exists
  have hq_lt := (hq_le α).trans_lt hα
  exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (le_simonsG_of_mem (hm α) bStar)

/-- Every subset of `PrimalDualProd E` of type `(D)` is of type `(NI)`. -/
theorem IsTypeD.isTypeNI {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)} (hM : IsTypeD M) : IsTypeNI M :=
  hM.isTypeWD.isTypeNI

/-- On a real normed space `E`, every `CMQd` subset `M` of `PrimalDualProd E` is of type `(D)`. -/
theorem IsCMQd.isTypeD {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)} (hM : IsCMQd M) : IsTypeD M := by
  refine isTypeD_iff_norm_le.mpr fun bStar hbStar ↦ ?_
  obtain ⟨D, instPre, instDir, instNe, m, hm, htend, -, -, hbdd, hlimsup⟩ :=
    hM.exists_net_gossezExt hbStar
  have hev : ∀ᶠ α : D in Filter.atTop, ‖m α‖ < ‖bStar‖ + 1 :=
    Filter.eventually_lt_of_limsup_lt (hlimsup.trans_lt (lt_add_one ‖bStar‖)) hbdd
  obtain ⟨α₀, hα₀⟩ := Filter.eventually_atTop.mp hev
  let D' : Type u := {α : D // α₀ ≤ α}
  let instDir' : IsDirected D' (· ≤ ·) := ⟨fun x y ↦ by
    obtain ⟨z, hxz, hyz⟩ := exists_ge_ge x.1 y.1
    exact ⟨⟨z, x.2.trans hxz⟩, hxz, hyz⟩⟩
  let instNe' : Nonempty D' := ⟨⟨α₀, le_rfl⟩⟩
  have hval_atTop : Filter.Tendsto (Subtype.val : D' → D) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun γ ↦ ?_
    obtain ⟨δ, hα₀δ, hγδ⟩ := exists_ge_ge α₀ γ
    exact Filter.eventually_atTop.mpr ⟨⟨δ, hα₀δ⟩, fun x hx ↦ hγδ.trans hx⟩
  exact ⟨D', inferInstance, instDir', instNe', fun x ↦ m x.1, ‖bStar‖ + 1,
    fun x ↦ hm x.1, fun x ↦ (hα₀ x.1 x.2).le, htend.comp hval_atTop⟩

/-- On a real normed space `E`, every `CMQd` subset `M` of `PrimalDualProd E` is of type `(WD)`. -/
theorem IsCMQd.isTypeWD {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set (PrimalDualProd E)} (hM : IsCMQd M) : IsTypeWD M :=
  hM.isTypeD.isTypeWD

end TypeDAndTypeWD

/-! ### Equivalence of `CMQd`, Type (D), Type (WD), and Type (NI), and Gossez's theorem -/

section BanachEquivalences

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Equivalence of `CMQd`, type `(D)`, and type `(WD)` on a Banach space.** For any maximally
monotone subset `M` of `PrimalDualProd E` on a real Banach space `E`, the conditions `IsCMQd M`,
`IsTypeD M`, and `IsTypeWD M` are equivalent. -/
theorem IsMaximalMonotoneSubset.tfae_cmqd_typeD_typeWD {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    List.TFAE [IsCMQd M, IsTypeD M, IsTypeWD M] := by
  tfae_have 1 → 2 := fun ha ↦ ha.isTypeD
  tfae_have 2 → 3 := fun hb ↦ hb.isTypeWD
  tfae_have 3 → 1 := fun hc ↦ hM.isCMQd_iff_isTypeNI.mpr hc.isTypeNI
  tfae_finish

/-- On a real Banach space, a maximally monotone subset `M` is `CMQd` if and only if it is of type
`(D)`. -/
theorem IsMaximalMonotoneSubset.isCMQd_iff_isTypeD {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    IsCMQd M ↔ IsTypeD M :=
  hM.tfae_cmqd_typeD_typeWD.out 1 2

/-- On a real Banach space, a maximally monotone subset `M` is `CMQd` if and only if it is of type
`(WD)`. -/
theorem IsMaximalMonotoneSubset.isCMQd_iff_isTypeWD {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    IsCMQd M ↔ IsTypeWD M :=
  hM.tfae_cmqd_typeD_typeWD.out 1 3

/-- On a real Banach space, a maximally monotone subset `M` is of type `(D)` if and only if it is
of type `(WD)`. -/
theorem IsMaximalMonotoneSubset.isTypeD_iff_isTypeWD {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    IsTypeD M ↔ IsTypeWD M :=
  hM.tfae_cmqd_typeD_typeWD.out 2 3

/-- **Marques Alves–Svaiter equivalence**: on a real Banach space, a maximally monotone subset `M`
is of type `(NI)` if and only if it is of type `(D)`. -/
theorem IsMaximalMonotoneSubset.isTypeNI_iff_isTypeD {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    IsTypeNI M ↔ IsTypeD M :=
  hM.isCMQd_iff_isTypeNI.symm.trans hM.isCMQd_iff_isTypeD

/-- **Unified equivalence of all faces of quasidensity on a Banach space.** For any maximally
monotone subset `M` of `PrimalDualProd E` on a real Banach space `E`, the following conditions are
all equivalent: `IsQuasidense M`, `IsCMQd M`, `IsTypeNI M`, `F_M ≥ 0` on `B*`, `P_M □ r ≤ 0` on
`B`, `(F_M □ r̃) ∘ L ≥ 0` on `B`, `IsTypeD M`, and `IsTypeWD M`. -/
theorem IsMaximalMonotoneSubset.tfae_quasidense_all {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    List.TFAE
      [IsQuasidense M,
       IsCMQd M,
       IsTypeNI M,
       ∀ bStar : PrimalDualProd (StrongDual ℝ E), (0 : EReal) ≤ simonsF M bStar,
       ∀ b : PrimalDualProd E,
         TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) b ≤ 0,
       ∀ b : PrimalDualProd E,
         (0 : EReal) ≤
           TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsR z : EReal)) (simonsL b),
       IsTypeD M,
       IsTypeWD M] := by
  tfae_have 1 → 2 := fun h ↦ isCMQd_iff.mpr ⟨hM.isClosed, hM.isMonotoneSubset, h⟩
  tfae_have 2 → 1 := fun h ↦ h.isQuasidense
  tfae_have 1 → 3 := (hM.tfae_quasidense.out 1 2).mp
  tfae_have 3 → 4 := (hM.tfae_quasidense.out 2 3).mp
  tfae_have 4 → 5 := (hM.tfae_quasidense.out 3 4).mp
  tfae_have 5 → 6 := (hM.tfae_quasidense.out 4 5).mp
  tfae_have 6 → 1 := (hM.tfae_quasidense.out 5 1).mp
  tfae_have 2 → 7 := fun h ↦ h.isTypeD
  tfae_have 7 → 8 := fun h ↦ h.isTypeWD
  tfae_have 8 → 3 := fun h ↦ h.isTypeNI
  tfae_finish

end BanachEquivalences

section GossezSurjectivityAndTailWitnesses

/-- **Gossez's surjectivity theorem**: for a multifunction `S : E → Set (StrongDual ℝ E)` whose
graph is maximally monotone and of type `(D)`, `(S♯)⁻¹ + J⁻¹` has range equal to all of `E*`. -/
theorem opRange_opInv_gossezMultifun_add_opInv_dualitySet_eq_univ_of_isTypeD
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → Set (StrongDual ℝ E)} (hS : IsMaximalMonotoneSubset (opGraph S))
    (hD : IsTypeD (opGraph S)) :
    opRange (opAdd (opInv (gossezMultifun S)) (opInv (TauCeti.dualitySet ℝ))) = Set.univ :=
  opRange_opInv_gossezMultifun_add_opInv_dualitySet_eq_univ hS hD.isTypeNI

/-- The predual tail-operator inverse graph `tailOpC0InvGraph` in `PrimalDualProd C₀(ℕ, ℝ)` is
closed, monotone, and quasidense (`CMQd`). -/
theorem isCMQd_tailOpC0InvGraph : IsCMQd tailOpC0InvGraph :=
  isMaximalMonotoneSubset_tailOpC0InvGraph.isCMQd_iff_isTypeNI.mpr isTypeNI_tailOpC0InvGraph

/-- The predual tail-operator inverse graph `tailOpC0InvGraph` is of type `(D)`. -/
theorem isTypeD_tailOpC0InvGraph : IsTypeD tailOpC0InvGraph := isCMQd_tailOpC0InvGraph.isTypeD

/-- The predual tail-operator inverse graph `tailOpC0InvGraph` is of type `(WD)`. -/
theorem isTypeWD_tailOpC0InvGraph : IsTypeWD tailOpC0InvGraph := isTypeD_tailOpC0InvGraph.isTypeWD

/-- The graph of the tail operator `tailOpDual` on `ℓ₁` is not of type `(D)`. -/
theorem not_isTypeD_tailOpDual : ¬ IsTypeD (linearMapGraph tailOpDual.toLinearMap) :=
  fun h ↦ not_isTypeNI_tailOpDual h.isTypeNI

/-- The graph of the tail operator `tailOpDual` on `ℓ₁` is not of type `(WD)`. -/
theorem not_isTypeWD_tailOpDual : ¬ IsTypeWD (linearMapGraph tailOpDual.toLinearMap) :=
  fun h ↦ not_isTypeNI_tailOpDual h.isTypeNI

/-- Although `tailOpC0InvGraph` is maximally monotone of type `(D)` on `C₀(ℕ, ℝ)` and its Gossez
extension `gossezExt tailOpC0InvGraph` is maximally monotone, `gossezExt tailOpC0InvGraph` is not
`CMQd`. -/
theorem not_isCMQd_gossezExt_tailOpC0InvGraph : ¬ IsCMQd (gossezExt tailOpC0InvGraph) :=
  fun h ↦ not_isTypeNI_gossezExt_tailOpC0InvGraph h.isQuasidense.isTypeNI

/-- The Gossez extension `gossezExt tailOpC0InvGraph` is maximally monotone on `StrongDual ℝ
C₀(ℕ, ℝ)` even though `tailOpC0InvGraph` is of type `(D)`, yet `(tailOpC0InvGraph)♯` is not of
type `(D)`. -/
theorem not_isTypeD_gossezExt_tailOpC0InvGraph : ¬ IsTypeD (gossezExt tailOpC0InvGraph) :=
  fun h ↦ not_isTypeNI_gossezExt_tailOpC0InvGraph h.isTypeNI

/-- The Gossez extension `gossezExt tailOpC0InvGraph` is not of type `(WD)`. -/
theorem not_isTypeWD_gossezExt_tailOpC0InvGraph : ¬ IsTypeWD (gossezExt tailOpC0InvGraph) :=
  fun h ↦ not_isTypeNI_gossezExt_tailOpC0InvGraph h.isTypeNI

end GossezSurjectivityAndTailWitnesses

end Papers.arxiv_2407_00479
end
end
