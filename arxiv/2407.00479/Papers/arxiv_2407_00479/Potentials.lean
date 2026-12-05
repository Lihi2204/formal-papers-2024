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

public import Papers.arxiv_2407_00479.Preliminaries

import PaperLib.Analysis.Convex.FenchelRockafellar

/-!
# Potentials $P_M$, $F_M$, $\Phi_M$, and $G_M$, the Gossez Extension, and Type (NI)

Extended-real potential functionals associated with monotone subsets of $B = E \times E^*$, their
Legendre–Fenchel and infimal-convolution dualities, sufficient conditions for `CMQd`, the Gossez
extension $M^\sharp \subseteq B^*$, and the `IsTypeNI` property for Stephen Simons,
*Faces of quasidensity* (`arXiv:2407.00479`, Sections 5, 7, 8, and the opening definition of
Section 9).

For a subset $M \subseteq B = E \times E^*$, we define:
* $P_M \colon B \to [-\infty, \infty]$ by $P_M(b) = -\inf_{m \in M} q(m - b)$, which takes values
  in $[0, \infty]$ with zero-locus $M$ whenever $M$ is maximally monotone;
* $F_M \colon B^* \to [-\infty, \infty]$ by
  $F_M(b^*) = -\inf_{b \in B} (P_M(b) + \widetilde{q}(b^* - L b))$;
* the Fitzpatrick potential $\Phi_M = P_M + q \colon B \to [-\infty, \infty]$, which belongs to
  $\mathcal{PCLSC}(B)$ when $M$ is maximally monotone and satisfies
  $\Phi_M^* = F_M + \widetilde{q}$, $P_M = -(F_M \mathbin{\square} \widetilde{q}) \circ L$, and the
  exact infimal-convolution duality $P_M \mathbin{\square} r = -(F_M \mathbin{\square_e}
  \widetilde{r}) \circ L$;
* $G_M \colon B^* \to [-\infty, \infty]$ by $G_M(b^*) = -\inf_{m \in M} \widetilde{q}(L m - b^*)$,
  the Gossez extension $M^\sharp = \{b^* \in B^* \mid G_M(b^*) \le 0\}$, and the type `(NI)`
  condition $G_M \ge 0$ on $B^*$.

## Main declarations

* `simonsP`, `lowerSemicontinuous_simonsP`,
  `IsMaximalMonotoneSubset.simonsP_nonneg`,
  `IsMaximalMonotoneSubset.simonsP_eq_zero_iff`,
  `IsMaximalMonotoneSubset.simonsP_le_zero_iff`: the primal potential
  $P_M$, its
  lower semicontinuity, nonnegativity, and zero-sublevel characterization of $M$.
* `IsMaximalMonotoneSubset.infimalConv_simonsP_simonsQ_eq_zero`,
  `half_norm_sub_sq_le_simonsR_add_simonsP`,
  `IsMaximalMonotoneSubset.neg_simonsQ_sub_le_two_simonsP`,
  `IsMaximalMonotoneSubset.norm_sub_norm_sq_le_simonsP_simonsR`: quadratic
  and
  infimal-convolution bounds for $P_M$ and $r$.
* `IsMaximalMonotoneSubset.iInf_norm_sub_sq_le_four_simonsP`,
  `IsMaximalMonotoneSubset.sInf_norm_sub_sq_le_four_toReal_simonsP`,
  `IsMaximalMonotoneSubset.isCMQd_of_infimalConv_simonsP_simonsR_nonpos`:
  quantitative squared-distance bound $\inf \|M - c\|^2 \le 4 P_M(c)$ and the `CMQd` sufficiency
  criterion $P_M \mathbin{\square} r \le 0$ on a Banach space.
* `simonsF`, `simonsPhi`,
  `IsMaximalMonotoneSubset.isPCLSC_simonsPhi`,
  `IsMaximalMonotoneSubset.simonsConj_simonsPhi`,
  `IsMaximalMonotoneSubset.simonsBiconj_simonsPhi_simonsL`,
  `IsMaximalMonotoneSubset.simonsP_eq_neg_infimalConv_simonsF_simonsQ_simonsL`:
  the dual potential $F_M$, the Fitzpatrick function $\Phi_M$, its conjugate and biconjugate, and
  the reconstruction $P_M = -(F_M \mathbin{\square} \widetilde{q}) \circ L$.
* `halfNormSubSq`, `simonsConj_halfNormSubSq`,
  `IsMaximalMonotoneSubset.infimalConv_simonsP_simonsR_eq`,
  `IsMaximalMonotoneSubset.isExactInfimalConv_simonsF_simonsR_simonsL`,
  `IsMaximalMonotoneSubset.isCMQd_of_simonsF_nonneg`: conjugate of
  $j_c(b) = \frac{1}{2}\|c - b\|^2$, the exact duality identity
  $P_M \mathbin{\square} r = -(F_M \mathbin{\square_e} \widetilde{r}) \circ L$, and its `CMQd`
  consequences when $F_M \ge 0$.
* `simonsG`, `gossezExt`,
  `IsTypeNI`,
  `isTypeNI_iff_expanded`,
  `isTypeNI_image_dualIdentEquiv`:
  the dual potential $G_M$, the Gossez extension $M^\sharp$, sets of type `(NI)`, and isometric
  dual-identification invariance.

## Source correspondence

Read against `FacesArx07.tex`:

* `\label{Psec}`, `\eqref{P}`, `\eqref{P2}`: `simonsP`,
  `simonsP_eq_iSup_neg`,
  `lowerSemicontinuous_simonsP`,
  `IsMaximalMonotoneSubset.simonsP_nonneg`,
  `IsMaximalMonotoneSubset.simonsP_ne_bot`,
  `IsMaximalMonotoneSubset.simonsP_eq_zero_of_mem`,
  `IsMaximalMonotoneSubset.simonsP_eq_zero_iff`,
  `IsMaximalMonotoneSubset.preimage_simonsP_singleton_zero`,
  `IsMaximalMonotoneSubset.simonsP_le_zero_iff`,
  `IsMaximalMonotoneSubset.preimage_simonsP_Iic_zero`,
  `IsMaximalMonotoneSubset.isProper_simonsP`.
* `\label{Plem}`:
  `IsMaximalMonotoneSubset.infimalConv_simonsP_simonsQ_eq_zero`,
  `half_norm_sub_sq_le_simonsR_add_simonsP`,
  `IsMaximalMonotoneSubset.neg_simonsQ_sub_le_two_simonsP`,
  `IsMaximalMonotoneSubset.norm_sub_norm_sq_le_simonsP_simonsR`.
* `\label{SUFFthm}`, `\eqref{SUFF1}`:
  `IsMaximalMonotoneSubset.iInf_norm_sub_sq_le_four_simonsP`,
  `IsMaximalMonotoneSubset.sInf_norm_sub_sq_le_four_toReal_simonsP`,
  `IsMaximalMonotoneSubset.isCMQd_of_infimalConv_simonsP_simonsR_nonpos`.
* `\label{Fsec}`, `\eqref{DEL}`, `\label{FMLPMq}`:
  `simonsF`,
  `IsMaximalMonotoneSubset.simonsF_ne_bot`,
  `IsMaximalMonotoneSubset.isProper_simonsF`,
  `simonsF_simonsL`,
  `IsMaximalMonotoneSubset.simonsF_simonsL_of_mem`.
* `\label{PHIdef}`, `\label{PHrem}`: `simonsPhi`,
  `IsMaximalMonotoneSubset.simonsQ_le_simonsPhi`,
  `simonsPhi_eq_iSup`, `simonsPhi_toLp_eq_iSup`.
* `\label{Flem}`, `\label{PMFMqt}`:
  `IsMaximalMonotoneSubset.isPCLSC_simonsPhi`,
  `IsMaximalMonotoneSubset.simonsConj_simonsPhi`,
  `IsMaximalMonotoneSubset.simonsBiconj_simonsPhi_simonsL`,
  `IsMaximalMonotoneSubset.simonsP_eq_neg_infimalConv_simonsF_simonsQ_simonsL`.
* `\label{JClem}`, `\label{Signscor}`:
  `halfNormSubSq`,
  `convexOn_halfNormSubSq`,
  `continuous_halfNormSubSq`,
  `simonsConj_halfNormSubSq`,
  `IsMaximalMonotoneSubset.exists_min_simonsF_add_simonsR_simonsL`,
  `IsMaximalMonotoneSubset.infimalConv_simonsP_simonsR_eq`,
  `IsMaximalMonotoneSubset.isExactInfimalConv_simonsF_simonsR_simonsL`,
  `IsMaximalMonotoneSubset.infimalConv_simonsP_simonsR_eq_zero_of_simonsF_nonneg`,
  `IsMaximalMonotoneSubset.infimalConv_simonsF_simonsR_simonsL_eq_zero_of_simonsF_nonneg`,
  `IsMaximalMonotoneSubset.exists_simonsF_eq_zero_and_simonsR_eq_zero`,
  `IsMaximalMonotoneSubset.isCMQd_of_simonsF_nonneg`.
* `\label{Gsec}`, `\eqref{G}`, `\eqref{MG}`,
  `\label{LMMFlem}`: `simonsG`,
  `IsMaximalMonotoneSubset.simonsG_ne_bot`,
  `simonsG_simonsL`,
  `IsMaximalMonotoneSubset.simonsG_le_simonsF`,
  `gossezExt`,
  `mem_gossezExt_iff_simonsG_nonpos`,
  `gossezExt_eq_setOf_simonsG_nonpos`,
  `IsMaximalMonotoneSubset.preimage_simonsL_gossezExt`,
  `IsMonotoneSubset.image_simonsL_subset_gossezExt`.
* `\label{NIdef}`, `\eqref{NIdef2}`, `\eqref{NIdef1}`: `IsTypeNI`,
  `isTypeNI_iff_expanded`,
  `isTypeNI_image_dualIdentEquiv`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators
namespace Papers.arxiv_2407_00479

/-! ### Private `EReal` and seminorm helpers -/

section PrivateHelpers

private lemma ereal_neg_iInf₂_coe {α : Type*} (s : Set α) (f : α → ℝ) :
    - (⨅ a ∈ s, ((f a : ℝ) : EReal)) = ⨆ a ∈ s, ((-f a : ℝ) : EReal) := by
  have h1 : - (⨅ a ∈ s, ((f a : ℝ) : EReal)) = ⨆ a, - (⨅ (_ : a ∈ s), ((f a : ℝ) : EReal)) :=
    OrderIso.map_iInf EReal.negOrderIso _
  rw [h1]
  refine iSup_congr fun a ↦ ?_
  have h2 : - (⨅ (_ : a ∈ s), ((f a : ℝ) : EReal)) =
      ⨆ (_ : a ∈ s), - ((f a : ℝ) : EReal) :=
    OrderIso.map_iInf EReal.negOrderIso _
  exact h2

private lemma biInf_image_eq {α β : Type*} (g : α → β) (s : Set α) (h : β → EReal) :
    (⨅ b ∈ g '' s, h b) = ⨅ a ∈ s, h (g a) :=
  le_antisymm (le_iInf₂ fun a ha ↦ iInf₂_le (g a) (mem_image_of_mem g ha))
    (le_iInf₂ fun _ hb ↦ by rcases hb with ⟨a, ha, rfl⟩; exact iInf₂_le a ha)

private lemma ereal_zero_le_neg_iff {z : EReal} : (0 : EReal) ≤ -z ↔ z ≤ 0 := by
  induction z <;> simp

private lemma le_coe_of_zero_le_coe_sub {a : EReal} {r : ℝ} (h : (0 : EReal) ≤ (r : EReal) - a) :
    a ≤ (r : EReal) := by
  induction a <;> simp_all [← EReal.coe_sub]

private lemma ereal_add_coe_add_coe (x : EReal) (a b : ℝ) :
    x + (a : EReal) + (b : EReal) = x + ((a + b : ℝ) : EReal) := by
  induction x <;> simp [← EReal.coe_add, add_assoc]

private lemma ereal_coe_sub_add_coe_cancel (x : EReal) (r : ℝ) :
    (r : EReal) - (x + (r : EReal)) = -x := by
  induction x with
  | bot => simp
  | coe u => norm_cast; ring
  | top => simp

private lemma ereal_coe_sub_self_sub (x : EReal) (r : ℝ) :
    (r : EReal) - x - (r : EReal) = -x := by
  rw [← EReal.coe_sub_add_coe, ereal_coe_sub_add_coe_cancel]

private lemma ereal_coe_sub_iSup {ι : Sort*} (r : ℝ) (u : ι → EReal) :
    (r : EReal) - (⨆ i, u i) = ⨅ i, ((r : EReal) - u i) := by
  have hneg : - (⨆ i, (u i - (r : EReal))) = ⨅ i, - (u i - (r : EReal)) :=
    OrderIso.map_iSup EReal.negOrderIso _
  rw [← EReal.neg_sub_coe, ← EReal.iSup_sub_coe, hneg]
  exact iInf_congr fun i ↦ EReal.neg_sub_coe (u i) r

private lemma ereal_coe_sub_iInf {ι : Sort*} (r : ℝ) (u : ι → EReal) :
    (r : EReal) - (⨅ i, u i) = ⨆ i, ((r : EReal) - u i) := by
  have hneg : - (⨅ i, (u i - (r : EReal))) = ⨆ i, - (u i - (r : EReal)) :=
    OrderIso.map_iInf EReal.negOrderIso _
  rw [← EReal.neg_sub_coe, ← EReal.iInf_sub_coe, hneg]
  exact iSup_congr fun i ↦ EReal.neg_sub_coe (u i) r

private lemma ereal_eq_zero_and_eq_zero_of_add_eq_zero {x y : EReal}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y = 0) : x = 0 ∧ y = 0 := by
  have hx_bot : x ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hx
  have hy_bot : y ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot hy
  have hx_top : x ≠ ⊤ := fun htop ↦ EReal.top_ne_zero
    ((EReal.top_add_of_ne_bot hy_bot).symm.trans (htop ▸ hsum))
  have hy_top : y ≠ ⊤ := fun htop ↦ EReal.top_ne_zero
    ((EReal.add_top_of_ne_bot hx_bot).symm.trans (htop ▸ hsum))
  lift x to ℝ using ⟨hx_top, hx_bot⟩; lift y to ℝ using ⟨hy_top, hy_bot⟩
  norm_cast at hx hy hsum ⊢; exact ⟨by linarith, by linarith⟩

private lemma exists_norm_le_one_and_sub_le_dual_apply {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (φ : StrongDual ℝ X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : X, ‖v‖ ≤ 1 ∧ ‖φ‖ - δ ≤ φ v := by
  by_cases hφ : ‖φ‖ ≤ δ
  · exact ⟨0, by simp, by simpa using sub_nonpos.mpr hφ⟩
  · push Not at hφ
    have hr_pos : 0 < ‖φ‖ - δ := sub_pos.mpr hφ
    have hnot_le : ¬ ‖φ‖ ≤ ‖φ‖ - δ := by linarith
    obtain ⟨w, hw⟩ : ∃ w : X, (‖φ‖ - δ) * ‖w‖ < ‖φ w‖ := by
      by_contra! hall
      exact hnot_le (φ.opNorm_le_bound hr_pos.le hall)
    have hw_pos : 0 < ‖w‖ := by
      by_contra! hw0
      have hw_eq : ‖w‖ = 0 := le_antisymm hw0 (norm_nonneg w)
      have hφw0 : ‖φ w‖ ≤ 0 := by simpa [hw_eq] using φ.le_opNorm w
      linarith [(mul_nonneg hr_pos.le (norm_nonneg w)).trans_lt hw]
    set s : ℝ := if 0 ≤ φ w then (‖w‖)⁻¹ else -(‖w‖)⁻¹
    refine ⟨s • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs]
      have habs : |s| = (‖w‖)⁻¹ := by
        simp only [s]; split_ifs <;> simp [abs_of_pos (inv_pos.mpr hw_pos)]
      rw [habs, inv_mul_cancel₀ hw_pos.ne']
    · have hs_eq : φ (s • w) = ‖φ w‖ / ‖w‖ := by
        rw [map_smul, smul_eq_mul, Real.norm_eq_abs]; simp only [s]
        split_ifs with hφw
        · rw [abs_of_nonneg hφw, inv_mul_eq_div]
        · push Not at hφw; rw [abs_of_neg hφw, neg_mul, ← mul_neg, inv_mul_eq_div]
      rw [hs_eq, le_div_iff₀ hw_pos]
      exact hw.le

end PrivateHelpers

/-! ### Section 5: The potential $P_M \colon B \to [0, \infty]$ -/

section SimonsP

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The primal potential functional $P_M \colon B \to [-\infty, \infty]$ associated with a subset
`M` of `PrimalDualProd E`, defined by $P_M(b) = -\inf_{m \in M} q(m - b)$. When `M` is maximally
monotone, $P_M$ takes values in $[0, \infty]$ and vanishes precisely on `M`. -/
def simonsP (M : Set (PrimalDualProd E)) (b : PrimalDualProd E) : EReal :=
  - ⨅ m ∈ M, ((simonsQ (m - b) : ℝ) : EReal)

theorem simonsP_def (M : Set (PrimalDualProd E)) :
    simonsP M = fun b ↦ - ⨅ m ∈ M, ((simonsQ (m - b) : ℝ) : EReal) := (rfl)

theorem simonsP_apply (M : Set (PrimalDualProd E)) (b : PrimalDualProd E) :
    simonsP M b = - ⨅ m ∈ M, ((simonsQ (m - b) : ℝ) : EReal) := (rfl)

/-- Supremum representation $P_M(b) = \sup_{m \in M} (-q(m - b))$ in `EReal`. -/
theorem simonsP_eq_iSup_neg (M : Set (PrimalDualProd E)) (b : PrimalDualProd E) :
    simonsP M b = ⨆ m ∈ M, ((-simonsQ (m - b) : ℝ) : EReal) := by
  rw [simonsP_apply, ereal_neg_iInf₂_coe]

/-- Every element `m ∈ M` yields the lower bound `-q(m - b) ≤ P_M(b)`. -/
theorem le_simonsP_of_mem {M : Set (PrimalDualProd E)} {m : PrimalDualProd E} (hm : m ∈ M)
    (b : PrimalDualProd E) :
    ((-simonsQ (m - b) : ℝ) : EReal) ≤ simonsP M b := by
  rw [simonsP_eq_iSup_neg]
  exact le_biSup (fun m' ↦ ((-simonsQ (m' - b) : ℝ) : EReal)) hm

/-- Upper-bound characterization of `simonsP`: `P_M(b) ≤ a` if and only if `-q(m - b) ≤ a` for all
`m ∈ M`. -/
theorem simonsP_le_iff {M : Set (PrimalDualProd E)} {b : PrimalDualProd E} {a : EReal} :
    simonsP M b ≤ a ↔ ∀ ⦃m⦄, m ∈ M → ((-simonsQ (m - b) : ℝ) : EReal) ≤ a := by
  rw [simonsP_eq_iSup_neg, iSup₂_le_iff]

/-- For every subset `M` of `PrimalDualProd E`, `simonsP M` is norm-lower-semicontinuous. -/
theorem lowerSemicontinuous_simonsP (M : Set (PrimalDualProd E)) :
    LowerSemicontinuous (simonsP M) := by
  have heq : simonsP M = fun b ↦ ⨆ m ∈ M, ((-simonsQ (m - b) : ℝ) : EReal) :=
    funext (simonsP_eq_iSup_neg M)
  rw [heq]
  refine lowerSemicontinuous_biSup fun m _ ↦ Continuous.lowerSemicontinuous ?_
  exact continuous_coe_real_ereal.comp
    (continuous_simonsQ.comp (continuous_const.sub continuous_id)).neg

/-- For a maximally monotone subset `M`, `P_M(m) = 0` at every `m ∈ M`. -/
theorem IsMaximalMonotoneSubset.simonsP_eq_zero_of_mem {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) {m : PrimalDualProd E} (hm : m ∈ M) :
    simonsP M m = 0 := by
  refine le_antisymm (simonsP_le_iff.mpr fun m' hm' ↦ ?_)
    (by simpa [sub_self] using le_simonsP_of_mem hm m)
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonpos]
  exact isMonotoneSubset_iff.mp hM.isMonotoneSubset hm' hm

/-- For a maximally monotone subset `M`, `P_M(b) ≤ 0` holds if and only if `b ∈ M`. -/
theorem IsMaximalMonotoneSubset.simonsP_le_zero_iff {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) {b : PrimalDualProd E} :
    simonsP M b ≤ 0 ↔ b ∈ M := by
  rw [simonsP_le_iff, hM.mem_iff]
  exact forall₂_congr fun _ _ ↦ by rw [← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonpos]

/-- For a maximally monotone subset `M`, `P_M` is everywhere nonnegative on `PrimalDualProd E`. -/
theorem IsMaximalMonotoneSubset.simonsP_nonneg {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (b : PrimalDualProd E) :
    (0 : EReal) ≤ simonsP M b := by
  by_contra! hlt
  exact lt_irrefl _ ((hM.simonsP_eq_zero_of_mem (hM.simonsP_le_zero_iff.mp hlt.le)) ▸ hlt)

/-- For a maximally monotone subset `M`, `P_M` never takes the value `⊥`. -/
theorem IsMaximalMonotoneSubset.simonsP_ne_bot {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (b : PrimalDualProd E) :
    simonsP M b ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (hM.simonsP_nonneg b)

/-- For a maximally monotone subset `M`, `P_M(b) = 0` holds if and only if `b ∈ M`. -/
theorem IsMaximalMonotoneSubset.simonsP_eq_zero_iff {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) {b : PrimalDualProd E} :
    simonsP M b = 0 ↔ b ∈ M :=
  ⟨fun h ↦ hM.simonsP_le_zero_iff.mp h.le, hM.simonsP_eq_zero_of_mem⟩

/-- For a maximally monotone subset `M`, the zero preimage `P_M⁻¹({0})` equals `M`. -/
theorem IsMaximalMonotoneSubset.preimage_simonsP_singleton_zero {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    simonsP M ⁻¹' {0} = M := by
  ext b; simp [hM.simonsP_eq_zero_iff]

/-- For a maximally monotone subset `M`, the nonpositive sublevel set `P_M⁻¹(Iic 0)` equals `M`. -/
theorem IsMaximalMonotoneSubset.preimage_simonsP_Iic_zero {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    simonsP M ⁻¹' Iic 0 = M := by
  ext b; simp [hM.simonsP_le_zero_iff]

/-- For a maximally monotone subset `M`, `simonsP M` is a proper extended-real functional. -/
theorem IsMaximalMonotoneSubset.isProper_simonsP {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    TauCeti.IsProper (simonsP M) := by
  obtain ⟨m₀, hm₀⟩ := hM.nonempty
  refine TauCeti.isProper_iff.mpr ⟨hM.simonsP_ne_bot, m₀, ?_⟩
  rw [hM.simonsP_eq_zero_of_mem hm₀]
  exact EReal.zero_ne_top

/-- On any maximally monotone subset `M`, the infimal convolution `P_M □ q` vanishes at every
`m ∈ M`. -/
theorem IsMaximalMonotoneSubset.infimalConv_simonsP_simonsQ_eq_zero {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) {m : PrimalDualProd E} (hm : m ∈ M) :
    TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsQ z : EReal)) m = 0 := by
  refine le_antisymm ?_ ?_
  · have hle := TauCeti.infimalConv_le (simonsP M) (fun z ↦ (simonsQ z : EReal)) m m
    simpa [hM.simonsP_eq_zero_of_mem hm, sub_self] using hle
  · refine TauCeti.le_infimalConv_iff.mpr fun b ↦ ?_
    have hmb := le_simonsP_of_mem hm b
    have hzero : (0 : EReal) = ((-simonsQ (m - b) : ℝ) : EReal) + (simonsQ (m - b) : EReal) := by
      rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
    rw [hzero]
    exact add_le_add hmb le_rfl

/-- For any `b : PrimalDualProd E` and `m ∈ M`,
`(1 / 2) ‖m - b‖² ≤ r(m - b) + P_M(b)` in `EReal`. -/
theorem half_norm_sub_sq_le_simonsR_add_simonsP {M : Set (PrimalDualProd E)}
    {b m : PrimalDualProd E} (hm : m ∈ M) :
    (((1 / 2 : ℝ) * ‖m - b‖ ^ 2 : ℝ) : EReal) ≤ (simonsR (m - b) : EReal) + simonsP M b := by
  have hid : (1 / 2 : ℝ) * ‖m - b‖ ^ 2 = simonsR (m - b) + (-simonsQ (m - b)) := by
    rw [simonsR_apply]; ring
  rw [hid, EReal.coe_add]
  exact add_le_add le_rfl (le_simonsP_of_mem hm b)

/-- Parallelogram bound `-q(b - a) ≤ 2 P_M(a) + 2 P_M(b)` for a maximally monotone subset `M`. -/
theorem IsMaximalMonotoneSubset.neg_simonsQ_sub_le_two_simonsP {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (a b : PrimalDualProd E) :
    ((-simonsQ (b - a) : ℝ) : EReal) ≤ 2 * simonsP M a + 2 * simonsP M b := by
  have h2_pos : (0 : ℝ) < 2 := zero_lt_two
  have h2a_bot : ((2 : ℝ) : EReal) * simonsP M a ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (mul_nonneg zero_le_two (hM.simonsP_nonneg a))
  have h2b_bot : ((2 : ℝ) : EReal) * simonsP M b ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (mul_nonneg zero_le_two (hM.simonsP_nonneg b))
  rcases eq_or_ne (simonsP M a) ⊤ with ha_top | ha_top
  · rw [ha_top, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, EReal.coe_mul_top_of_pos h2_pos,
      EReal.top_add_of_ne_bot h2b_bot]
    exact le_top
  rcases eq_or_ne (simonsP M b) ⊤ with hb_top | hb_top
  · rw [hb_top, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, EReal.coe_mul_top_of_pos h2_pos,
      EReal.add_top_of_ne_bot h2a_bot]
    exact le_top
  set pa : ℝ := (simonsP M a).toReal
  set pb : ℝ := (simonsP M b).toReal
  have hpa : simonsP M a = (pa : EReal) := (EReal.coe_toReal ha_top (hM.simonsP_ne_bot a)).symm
  have hpb : simonsP M b = (pb : EReal) := (EReal.coe_toReal hb_top (hM.simonsP_ne_bot b)).symm
  set mid : PrimalDualProd E := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hmid_le : simonsP M mid ≤ (((2 * pa + 2 * pb + simonsQ (b - a)) / 4 : ℝ) : EReal) := by
    refine simonsP_le_iff.mpr fun m hm ↦ EReal.coe_le_coe_iff.mpr ?_
    have hma : -simonsQ (m - a) ≤ pa := EReal.coe_le_coe_iff.mp (hpa ▸ le_simonsP_of_mem hm a)
    have hmb : -simonsQ (m - b) ≤ pb := EReal.coe_le_coe_iff.mp (hpb ▸ le_simonsP_of_mem hm b)
    have hsum : (m - a) + (m - b) = (2 : ℝ) • (m - mid) := by
      simp only [mid, smul_sub, smul_add, smul_smul]; norm_num
      rw [two_smul ℝ m]; abel
    have hdiff : (m - a) - (m - b) = b - a := by abel
    have hpar := simonsQ_parallelogram (m - a) (m - b)
    rw [hsum, hdiff, simonsQ_smul] at hpar
    linarith
  have hnonneg : 0 ≤ (2 * pa + 2 * pb + simonsQ (b - a)) / 4 :=
    EReal.coe_le_coe_iff.mp ((hM.simonsP_nonneg mid).trans hmid_le)
  rw [hpa, hpb, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl]
  norm_cast; linarith

/-- Norm-difference bound `(‖e‖ - ‖t‖)² ≤ 4 P_M(d - e) + 2 r(e) + 4 P_M(d - t) + 2 r(t)` for a
maximally monotone subset `M`. -/
theorem IsMaximalMonotoneSubset.norm_sub_norm_sq_le_simonsP_simonsR {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (d e t : PrimalDualProd E) :
    (((‖e‖ - ‖t‖) ^ 2 : ℝ) : EReal) ≤
      4 * simonsP M (d - e) + ((2 * simonsR e : ℝ) : EReal) +
        4 * simonsP M (d - t) + ((2 * simonsR t : ℝ) : EReal) := by
  have h4_pos : (0 : ℝ) < 4 := by positivity
  have h1_bot : ((4 : ℝ) : EReal) * simonsP M (d - e) ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (mul_nonneg (by positivity) (hM.simonsP_nonneg (d - e)))
  have h2_bot : ((4 : ℝ) : EReal) * simonsP M (d - t) ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (mul_nonneg (by positivity) (hM.simonsP_nonneg (d - t)))
  rcases eq_or_ne (simonsP M (d - e)) ⊤ with he_top | he_top
  · rw [show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, he_top, EReal.coe_mul_top_of_pos h4_pos,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot h2_bot,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  rcases eq_or_ne (simonsP M (d - t)) ⊤ with ht_top | ht_top
  · have hleft_bot : ((4 : ℝ) : EReal) * simonsP M (d - e) + ((2 * simonsR e : ℝ) : EReal) ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨h1_bot, EReal.coe_ne_bot _⟩
    rw [show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ht_top, EReal.coe_mul_top_of_pos h4_pos,
      EReal.add_top_of_ne_bot hleft_bot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  set pe : ℝ := (simonsP M (d - e)).toReal
  set pt : ℝ := (simonsP M (d - t)).toReal
  have hpe : simonsP M (d - e) = (pe : EReal) :=
    (EReal.coe_toReal he_top (hM.simonsP_ne_bot (d - e))).symm
  have hpt : simonsP M (d - t) = (pt : EReal) :=
    (EReal.coe_toReal ht_top (hM.simonsP_ne_bot (d - t))).symm
  have hqc := hM.neg_simonsQ_sub_le_two_simonsP (d - e) (d - t)
  rw [show (d - t) - (d - e) = e - t by abel, hpe, hpt,
    show (2 : EReal) = ((2 : ℝ) : EReal) from rfl] at hqc
  norm_cast at hqc
  have hpair := neg_abs_le (primalDualPairing E e (simonsL t))
  have hcs := abs_primalDualPairing_simonsL_le e t
  have hqsub := simonsQ_sub e t
  rw [hpe, hpt, show (4 : EReal) = ((4 : ℝ) : EReal) from rfl]
  norm_cast
  rw [simonsR_apply e, simonsR_apply t]
  nlinarith

private lemma exists_step_of_infimalConv_nonpos {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M)
    (hSuff : ∀ b : PrimalDualProd E,
      TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) b ≤ 0)
    (x : PrimalDualProd E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : PrimalDualProd E, simonsP M y < (δ : EReal) ∧ simonsR (y - x) < δ := by
  have hlt : TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) x < (δ : EReal) :=
    (hSuff x).trans_lt (EReal.coe_pos.mpr hδ)
  rw [TauCeti.infimalConv_apply, iInf_lt_iff] at hlt
  obtain ⟨y, hy⟩ := hlt
  have hy_top : simonsP M y ≠ ⊤ := fun ht ↦
    not_top_lt ((EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)).symm.trans_lt (ht ▸ hy))
  set py : ℝ := (simonsP M y).toReal
  have hpy_eq : simonsP M y = (py : EReal) := (EReal.coe_toReal hy_top (hM.simonsP_ne_bot y)).symm
  have hpy_nn : 0 ≤ py := EReal.coe_le_coe_iff.mp (hpy_eq ▸ hM.simonsP_nonneg y)
  rw [hpy_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff, simonsR_sub_comm] at hy
  have hr_nn : 0 ≤ simonsR (y - x) := simonsR_nonneg (y - x)
  exact ⟨y, hpy_eq ▸ EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩

end SimonsP

section SufficiencyTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma exists_mem_norm_sub_lt_two_sqrt {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M)
    (hSuff : ∀ b : PrimalDualProd E,
      TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) b ≤ 0)
    (c : PrimalDualProd E) {Λ : ℝ} (hΛ : simonsP M c < (Λ : EReal)) :
    ∃ m ∈ M, ‖m - c‖ < 2 * Real.sqrt Λ := by
  have hc_top : simonsP M c ≠ ⊤ := ne_top_of_lt hΛ
  set p₀ : ℝ := (simonsP M c).toReal
  have hp₀_eq : simonsP M c = (p₀ : EReal) := (EReal.coe_toReal hc_top (hM.simonsP_ne_bot c)).symm
  have hp₀_nn : 0 ≤ p₀ := by
    have h0 := hM.simonsP_nonneg c
    rwa [hp₀_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
  have hp₀_lt : p₀ < Λ := by rwa [hp₀_eq, EReal.coe_lt_coe_iff] at hΛ
  have hΛ_pos : 0 < Λ := hp₀_nn.trans_lt hp₀_lt
  have hsqrt_lt : Real.sqrt p₀ < Real.sqrt Λ := Real.sqrt_lt_sqrt hp₀_nn hp₀_lt
  set gap : ℝ := 2 * Real.sqrt Λ - 2 * Real.sqrt p₀
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  set η : ℝ := min (1 / 2 : ℝ) (gap / 10)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_gap : η ≤ gap / 10 := min_le_right _ _
  have hη_lt_one : η < 1 := hη_half.trans_lt (by norm_num)
  let step (x : PrimalDualProd E) (k : ℕ) : PrimalDualProd E :=
    Classical.choose
      (exists_step_of_infimalConv_nonpos hM hSuff x (pow_pos hη_pos (2 * k + 4)))
  have hstep_spec (x : PrimalDualProd E) (k : ℕ) :
      simonsP M (step x k) < ((η ^ (2 * k + 4) : ℝ) : EReal) ∧
        simonsR (step x k - x) < η ^ (2 * k + 4) :=
    Classical.choose_spec
      (exists_step_of_infimalConv_nonpos hM hSuff x (pow_pos hη_pos (2 * k + 4)))
  let s : ℕ → PrimalDualProd E := fun n ↦ Nat.rec c (fun k sk ↦ step sk k) n
  let u : ℕ → PrimalDualProd E := fun k ↦ s (k + 1) - s k
  have hs_succ (k : ℕ) : s (k + 1) = step (s k) k := rfl
  have hs_partial (n : ℕ) : s n = c + ∑ k ∈ Finset.range n, u k := by
    induction n with
    | zero => simp [s]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      simp [u]
  have hs_P_lt (k : ℕ) : simonsP M (s (k + 1)) < ((η ^ (2 * k + 4) : ℝ) : EReal) :=
    (hstep_spec (s k) k).1
  have hu_R_lt (k : ℕ) : simonsR (u k) < η ^ (2 * k + 4) :=
    (hstep_spec (s k) k).2
  have hs_ne_top : ∀ n : ℕ, simonsP M (s n) ≠ ⊤
    | 0 => hc_top
    | k + 1 => ne_top_of_lt (hs_P_lt k)
  have hu_sq_bound (k : ℕ) :
      (1 / 2 : ℝ) * ‖u k‖ ^ 2 ≤ 3 * η ^ (2 * k + 4) + 2 * (simonsP M (s k)).toReal := by
    set pk : ℝ := (simonsP M (s k)).toReal
    set pk1 : ℝ := (simonsP M (s (k + 1))).toReal
    have hpk_eq : simonsP M (s k) = (pk : EReal) :=
      (EReal.coe_toReal (hs_ne_top k) (hM.simonsP_ne_bot (s k))).symm
    have hpk1_eq : simonsP M (s (k + 1)) = (pk1 : EReal) :=
      (EReal.coe_toReal (hs_ne_top (k + 1)) (hM.simonsP_ne_bot (s (k + 1)))).symm
    have hpk1_lt : pk1 < η ^ (2 * k + 4) := by
      have h := hs_P_lt k
      rwa [hpk1_eq, EReal.coe_lt_coe_iff] at h
    have hqc := hM.neg_simonsQ_sub_le_two_simonsP (s k) (s (k + 1))
    rw [hpk_eq, hpk1_eq, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl] at hqc
    norm_cast at hqc
    have hr_uk := simonsR_apply (u k)
    have hruk_lt := hu_R_lt k
    dsimp only [u] at hr_uk hruk_lt ⊢
    linarith
  have hu0_norm : ‖u 0‖ ≤ 4 * η + 2 * Real.sqrt p₀ := by
    have h0 := hu_sq_bound 0
    have hη4_le : η ^ 4 ≤ η ^ 2 := pow_le_pow_of_le_one hη_pos.le hη_lt_one.le (by omega)
    have hsq : ‖u 0‖ ^ 2 ≤ (4 * η + 2 * Real.sqrt p₀) ^ 2 := by
      have hsqrt_sq : Real.sqrt p₀ ^ 2 = p₀ := Real.sq_sqrt hp₀_nn
      have hsqrt_nn : 0 ≤ Real.sqrt p₀ := Real.sqrt_nonneg p₀
      change (1 / 2 : ℝ) * ‖u 0‖ ^ 2 ≤ 3 * η ^ 4 + 2 * p₀ at h0
      nlinarith
    have hrhs_nn : 0 ≤ 4 * η + 2 * Real.sqrt p₀ := by positivity
    nlinarith [norm_nonneg (u 0)]
  have hu_succ_norm (j : ℕ) : ‖u (j + 1)‖ ≤ (4 * η ^ 2) * η ^ j := by
    have hj := hu_sq_bound (j + 1)
    have hpj_lt : (simonsP M (s (j + 1))).toReal < η ^ (2 * j + 4) := by
      have h := hs_P_lt j
      rw [← EReal.coe_toReal (hs_ne_top (j + 1)) (hM.simonsP_ne_bot (s (j + 1))),
        EReal.coe_lt_coe_iff] at h
      exact h
    have hpow_le : η ^ (2 * (j + 1) + 4) ≤ η ^ (2 * j + 4) :=
      pow_le_pow_of_le_one hη_pos.le hη_lt_one.le (by omega)
    have hpow_eq : ((4 * η ^ 2) * η ^ j) ^ 2 = 16 * η ^ (2 * j + 4) := by ring
    have hpow_pos : 0 < η ^ (2 * j + 4) := pow_pos hη_pos _
    have hsq : ‖u (j + 1)‖ ^ 2 ≤ ((4 * η ^ 2) * η ^ j) ^ 2 := by nlinarith
    have hrhs_nn : 0 ≤ (4 * η ^ 2) * η ^ j := by positivity
    nlinarith [norm_nonneg (u (j + 1))]
  have hgeom_hasSum : HasSum (fun j : ℕ ↦ (4 * η ^ 2) * η ^ j) ((4 * η ^ 2) * (1 - η)⁻¹) :=
    (hasSum_geometric_of_lt_one hη_pos.le hη_lt_one).mul_left (4 * η ^ 2)
  have hv_norm_summable : Summable (fun j : ℕ ↦ ‖u (j + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_succ_norm hgeom_hasSum.summable
  have hv_summable : Summable (fun j : ℕ ↦ u (j + 1)) := hv_norm_summable.of_norm
  have hu_summable : Summable u := (summable_nat_add_iff 1).mp hv_summable
  set m : PrimalDualProd E := c + ∑' k, u k
  have hs_tendsto : Tendsto s atTop (𝓝 m) :=
    (tendsto_const_nhds.add hu_summable.hasSum.tendsto_sum_nat).congr fun n ↦ (hs_partial n).symm
  have hs_succ_tendsto : Tendsto (fun k ↦ s (k + 1)) atTop (𝓝 m) :=
    hs_tendsto.comp (tendsto_add_atTop_nat 1)
  have hm_mem : m ∈ M := by
    rw [← hM.simonsP_le_zero_iff]
    refine EReal.le_of_forall_lt_iff_le.mp fun ε hε ↦ ?_
    have hε_pos : 0 < ε := EReal.coe_pos.mp hε
    have hclosed : IsClosed {x : PrimalDualProd E | simonsP M x ≤ (ε : EReal)} :=
      (lowerSemicontinuous_iff_isClosed_preimage.mp (lowerSemicontinuous_simonsP M)) (ε : EReal)
    have hpow_tendsto : Tendsto (fun k : ℕ ↦ η ^ (2 * k + 4)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hη_pos.le hη_lt_one).comp
        (Filter.tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 4 by omega) tendsto_id)
    have hev : ∀ᶠ k : ℕ in atTop,
        s (k + 1) ∈ {x : PrimalDualProd E | simonsP M x ≤ (ε : EReal)} :=
      (hpow_tendsto.eventually (gt_mem_nhds hε_pos)).mono fun k hk ↦
        (hs_P_lt k).le.trans (EReal.coe_le_coe_iff.mpr hk.le)
    exact hclosed.mem_of_tendsto hs_succ_tendsto hev
  have htail_norm : ‖∑' j : ℕ, u (j + 1)‖ ≤ (4 * η ^ 2) * (1 - η)⁻¹ :=
    (norm_tsum_le_tsum_norm hv_norm_summable).trans
      ((Summable.tsum_le_tsum hu_succ_norm hv_norm_summable hgeom_hasSum.summable).trans_eq
        hgeom_hasSum.tsum_eq)
  have hmc_eq : m - c = u 0 + ∑' j : ℕ, u (j + 1) := by
    simp only [m, add_sub_cancel_left]
    exact hu_summable.tsum_eq_zero_add
  have hnorm_lt : ‖m - c‖ < 2 * Real.sqrt Λ := by
    have h1 : ‖m - c‖ ≤ ‖u 0‖ + ‖∑' j : ℕ, u (j + 1)‖ := hmc_eq ▸ norm_add_le _ _
    have h1mη_pos : 0 < 1 - η := by linarith
    have hsum_ident : 4 * η + (4 * η ^ 2) * (1 - η)⁻¹ = 4 * η / (1 - η) := by
      field_simp [h1mη_pos.ne']
      ring
    have hdiv_le : 4 * η / (1 - η) ≤ 8 * η := by
      rw [div_le_iff₀ h1mη_pos]
      nlinarith
    calc ‖m - c‖
        ≤ ‖u 0‖ + ‖∑' j : ℕ, u (j + 1)‖ := h1
      _ ≤ (4 * η + 2 * Real.sqrt p₀) + (4 * η ^ 2) * (1 - η)⁻¹ := add_le_add hu0_norm htail_norm
      _ = 4 * η / (1 - η) + 2 * Real.sqrt p₀ := by linarith
      _ ≤ 8 * η + 2 * Real.sqrt p₀ := by linarith
      _ < gap + 2 * Real.sqrt p₀ := by linarith
      _ = 2 * Real.sqrt Λ := by simp [gap]
  exact ⟨m, hm_mem, hnorm_lt⟩

/-- **Quantitative distance bound for `P_M` on a Banach space.** If `M` is maximally monotone and
`P_M □ r ≤ 0` everywhere on `PrimalDualProd E`, then for every `c : PrimalDualProd E`,
`⨅ m ∈ M, ‖m - c‖² ≤ 4 P_M(c)`. -/
theorem IsMaximalMonotoneSubset.iInf_norm_sub_sq_le_four_simonsP {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M)
    (hSuff : ∀ b : PrimalDualProd E,
      TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) b ≤ 0)
    (c : PrimalDualProd E) :
    (⨅ m ∈ M, ((‖m - c‖ ^ 2 : ℝ) : EReal)) ≤ 4 * simonsP M c := by
  rcases eq_or_ne (simonsP M c) ⊤ with hc_top | hc_top
  · rw [hc_top, show (4 : EReal) = ((4 : ℝ) : EReal) from rfl,
      EReal.coe_mul_top_of_pos (by positivity)]
    exact le_top
  · set p₀ : ℝ := (simonsP M c).toReal
    have hp₀_eq : simonsP M c = (p₀ : EReal) :=
      (EReal.coe_toReal hc_top (hM.simonsP_ne_bot c)).symm
    have hp₀_nn : 0 ≤ p₀ := by
      have h0 := hM.simonsP_nonneg c
      rwa [hp₀_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
    rw [hp₀_eq, show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ← EReal.coe_mul]
    refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
    obtain ⟨w, hw_gt, hw_lt⟩ := EReal.exists_between_coe_real hz
    rw [EReal.coe_lt_coe_iff] at hw_gt
    set Λ : ℝ := w / 4
    have hp₀_lt_Λ : p₀ < Λ := by dsimp only [Λ]; linarith
    have hΛ_pos : 0 < Λ := hp₀_nn.trans_lt hp₀_lt_Λ
    obtain ⟨m, hm, hm_norm⟩ := exists_mem_norm_sub_lt_two_sqrt hM hSuff c
      (hp₀_eq ▸ EReal.coe_lt_coe_iff.mpr hp₀_lt_Λ)
    have hsq_lt : ‖m - c‖ ^ 2 < 4 * Λ := by
      have hsq : (2 * Real.sqrt Λ) ^ 2 = 4 * Λ := by
        rw [mul_pow, Real.sq_sqrt hΛ_pos.le]; ring
      nlinarith [norm_nonneg (m - c), Real.sqrt_nonneg Λ]
    have h4Λ_eq : 4 * Λ = w := by dsimp only [Λ]; ring
    rw [h4Λ_eq] at hsq_lt
    exact ((iInf₂_le m hm).trans (EReal.coe_le_coe_iff.mpr hsq_lt.le)).trans hw_lt.le

/-- Real `sInf` form of the squared-distance bound when `P_M(c) ≠ ⊤`:
`sInf ((fun m ↦ ‖m - c‖²) '' M) ≤ 4 (P_M(c)).toReal`. -/
theorem IsMaximalMonotoneSubset.sInf_norm_sub_sq_le_four_toReal_simonsP
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M)
    (hSuff : ∀ b : PrimalDualProd E,
      TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) b ≤ 0)
    {c : PrimalDualProd E} (hc : simonsP M c ≠ ⊤) :
    sInf ((fun m ↦ ‖m - c‖ ^ 2) '' M) ≤ 4 * (simonsP M c).toReal := by
  have hbdd : BddBelow ((fun m ↦ ‖m - c‖ ^ 2) '' M) := by
    refine ⟨0, ?_⟩; rintro _ ⟨m, -, rfl⟩; positivity
  set p₀ : ℝ := (simonsP M c).toReal
  have hp₀_eq : simonsP M c = (p₀ : EReal) := (EReal.coe_toReal hc (hM.simonsP_ne_bot c)).symm
  have hp₀_nn : 0 ≤ p₀ := by
    have h0 := hM.simonsP_nonneg c
    rwa [hp₀_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set Λ : ℝ := p₀ + ε / 4
  have hΛ_pos : 0 < Λ := by dsimp only [Λ]; linarith
  obtain ⟨m, hm, hm_norm⟩ := exists_mem_norm_sub_lt_two_sqrt hM hSuff c
    (hp₀_eq ▸ EReal.coe_lt_coe_iff.mpr (show p₀ < p₀ + ε / 4 by linarith))
  have hsq_lt : ‖m - c‖ ^ 2 < 4 * p₀ + ε := by
    have hsq : (2 * Real.sqrt Λ) ^ 2 = 4 * p₀ + ε := by
      rw [mul_pow, Real.sq_sqrt hΛ_pos.le]; dsimp only [Λ]; ring
    nlinarith [norm_nonneg (m - c), Real.sqrt_nonneg Λ]
  exact (csInf_le hbdd (mem_image_of_mem _ hm)).trans hsq_lt.le

/-- **Sufficient condition for `CMQd` in terms of `P_M □ r`.** On a real Banach space `E`, if `M`
is maximally monotone and `P_M □ r ≤ 0` everywhere on `PrimalDualProd E`, then `M` is closed,
monotone, and quasidense (`IsCMQd M`). -/
theorem IsMaximalMonotoneSubset.isCMQd_of_infimalConv_simonsP_simonsR_nonpos
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M)
    (hSuff : ∀ b : PrimalDualProd E,
      TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) b ≤ 0) :
    IsCMQd M := by
  refine isCMQd_iff.mpr ⟨hM.isClosed, hM.isMonotoneSubset, isQuasidense_iff_forall_pos.mpr ?_⟩
  intro d ε hε
  obtain ⟨y₁, hy₁_P, hy₁_R⟩ :=
    exists_step_of_infimalConv_nonpos hM hSuff d (show (0 : ℝ) < 1 / 16 by norm_num)
  set t : PrimalDualProd E := d - y₁
  have ht_P : simonsP M (d - t) < ((1 / 16 : ℝ) : EReal) := (sub_sub_cancel d y₁).symm ▸ hy₁_P
  have ht_R : simonsR t < 1 / 16 := by simpa [t, simonsR_sub_comm] using hy₁_R
  have hdenom_pos : 0 < 4 * (‖t‖ + 2) := by positivity
  set δ : ℝ := min (1 / 4 : ℝ) (ε / (4 * (‖t‖ + 2)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hdenom_pos)
  have hδ_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_eps : 2 * δ * (δ + ‖t‖ + 1) < ε := by
    have hmul : δ * (4 * (‖t‖ + 2)) ≤ ε := (le_div_iff₀ hdenom_pos).mp (min_le_right _ _)
    nlinarith [norm_nonneg t]
  obtain ⟨y₂, hy₂_P, hy₂_R⟩ :=
    exists_step_of_infimalConv_nonpos hM hSuff d (show 0 < (1 / 4 : ℝ) * δ ^ 2 by positivity)
  set e : PrimalDualProd E := d - y₂
  have he_P : simonsP M (d - e) < (((1 / 4 : ℝ) * δ ^ 2 : ℝ) : EReal) :=
    (sub_sub_cancel d y₂).symm ▸ hy₂_P
  have he_R : simonsR e < (1 / 4 : ℝ) * δ ^ 2 := by simpa [e, simonsR_sub_comm] using hy₂_R
  have he_P_hex : simonsP M (d - e) < ((1 / 16 : ℝ) : EReal) :=
    he_P.trans (EReal.coe_lt_coe_iff.mpr (by nlinarith))
  have he_norm_lt : ‖e‖ < ‖t‖ + 1 := by
    have hbd := hM.norm_sub_norm_sq_le_simonsP_simonsR d e t
    have h4_le1 : 4 * simonsP M (d - e) ≤ ((4 * (1 / 16 : ℝ) : ℝ) : EReal) := by
      rw [show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left he_P_hex.le (by positivity)
    have h4_le2 : 4 * simonsP M (d - t) ≤ ((4 * (1 / 16 : ℝ) : ℝ) : EReal) := by
      rw [show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left ht_P.le (by positivity)
    have h2e : ((2 * simonsR e : ℝ) : EReal) ≤ ((2 * (1 / 16 : ℝ) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by nlinarith)
    have h2t : ((2 * simonsR t : ℝ) : EReal) ≤ ((2 * (1 / 16 : ℝ) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr (by linarith)
    have hsum_le :
        4 * simonsP M (d - e) + ((2 * simonsR e : ℝ) : EReal) +
          4 * simonsP M (d - t) + ((2 * simonsR t : ℝ) : EReal) ≤ (((3 / 4 : ℝ)) : EReal) :=
      (add_le_add (add_le_add (add_le_add h4_le1 h2e) h4_le2) h2t).trans (by norm_cast; norm_num)
    have hsq_le : (‖e‖ - ‖t‖) ^ 2 ≤ 3 / 4 := EReal.coe_le_coe_iff.mp (hbd.trans hsum_le)
    nlinarith
  have hdist_lt : (⨅ m ∈ M, ((‖m - (d - e)‖ ^ 2 : ℝ) : EReal)) < ((δ ^ 2 : ℝ) : EReal) := by
    refine (hM.iInf_norm_sub_sq_le_four_simonsP hSuff (d - e)).trans_lt ?_
    have he_eq := (EReal.coe_toReal (ne_top_of_lt he_P) (hM.simonsP_ne_bot (d - e))).symm
    rw [he_eq] at he_P ⊢
    rw [EReal.coe_lt_coe_iff] at he_P
    rw [show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
    linarith
  simp only [iInf_lt_iff, exists_prop, EReal.coe_lt_coe_iff] at hdist_lt
  obtain ⟨m, hm, hm_sq⟩ := hdist_lt
  have hm_sub : m - (d - e) = m - d + e := by abel
  rw [hm_sub] at hm_sq
  have hm_norm : ‖m - d + e‖ < δ := by nlinarith [norm_nonneg (m - d + e)]
  refine ⟨m, hm, ?_⟩
  have hrmd : m - d = (m - d + e) + (-e) := by abel
  have hr_bound := simonsR_add_le_norm_sq (m - d + e) (-e)
  rw [← hrmd, norm_neg, simonsR_neg] at hr_bound
  nlinarith [norm_nonneg (m - d + e), norm_nonneg e]

end SufficiencyTheorem

/-! ### Section 7: The functions $F_M$, $\Phi_M$, and $j_c$, and exact inf-convolution duality -/

section SimonsFAndPhi

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dual potential functional $F_M \colon B^* \to [-\infty, \infty]$ defined by
$F_M(b^*) = -\inf_{b \in B} (P_M(b) + \widetilde{q}(b^* - L b))$. When `M` is maximally monotone,
$F_M$ avoids the value `⊥`. -/
def simonsF (M : Set (PrimalDualProd E)) (bStar : PrimalDualProd (StrongDual ℝ E)) : EReal :=
  - ⨅ b : PrimalDualProd E, (simonsP M b + ((simonsQ (bStar - simonsL b) : ℝ) : EReal))

theorem simonsF_def (M : Set (PrimalDualProd E)) :
    simonsF M = fun bStar ↦
      - ⨅ b : PrimalDualProd E, (simonsP M b + ((simonsQ (bStar - simonsL b) : ℝ) : EReal)) :=
  (rfl)

theorem simonsF_apply (M : Set (PrimalDualProd E)) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsF M bStar =
      - ⨅ b : PrimalDualProd E, (simonsP M b + ((simonsQ (bStar - simonsL b) : ℝ) : EReal)) :=
  (rfl)

/-- For a maximally monotone subset `M`, `F_M` never takes the value `⊥`. -/
theorem IsMaximalMonotoneSubset.simonsF_ne_bot {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsF M bStar ≠ ⊥ := by
  obtain ⟨m₀, hm₀⟩ := hM.nonempty
  have hle : (⨅ b : PrimalDualProd E,
      (simonsP M b + ((simonsQ (bStar - simonsL b) : ℝ) : EReal))) ≤
        ((simonsQ (bStar - simonsL m₀) : ℝ) : EReal) := by
    refine (iInf_le (fun b ↦ simonsP M b + ((simonsQ (bStar - simonsL b) : ℝ) : EReal)) m₀).trans ?_
    simp [hM.simonsP_eq_zero_of_mem hm₀]
  rw [simonsF_apply, ne_eq, EReal.neg_eq_bot_iff]
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- Composition of `simonsF M` with `simonsL` equals `-(P_M □ q)` on `PrimalDualProd E`. -/
theorem simonsF_simonsL (M : Set (PrimalDualProd E)) (c : PrimalDualProd E) :
    simonsF M (simonsL c) = - TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsQ z : EReal)) c := by
  rw [simonsF_apply, TauCeti.infimalConv_apply]
  congr 1
  refine iInf_congr fun b ↦ ?_
  rw [← map_sub, simonsQ_simonsL]

/-- For a maximally monotone subset `M`, `F_M(L m) = 0` for every `m ∈ M`. -/
theorem IsMaximalMonotoneSubset.simonsF_simonsL_of_mem {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) {m : PrimalDualProd E} (hm : m ∈ M) :
    simonsF M (simonsL m) = 0 := by
  rw [simonsF_simonsL, hM.infimalConv_simonsP_simonsQ_eq_zero hm, neg_zero]

/-- For a maximally monotone subset `M`, `simonsF M` is a proper functional on `B*`. -/
theorem IsMaximalMonotoneSubset.isProper_simonsF {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    TauCeti.IsProper (simonsF M) := by
  obtain ⟨m₀, hm₀⟩ := hM.nonempty
  refine TauCeti.isProper_iff.mpr ⟨hM.simonsF_ne_bot, simonsL m₀, ?_⟩
  rw [hM.simonsF_simonsL_of_mem hm₀]
  exact EReal.zero_ne_top

/-- The Fitzpatrick potential $\Phi_M \colon B \to [-\infty, \infty]$ associated with `M`, defined
by $\Phi_M(b) = P_M(b) + q(b)$. -/
def simonsPhi (M : Set (PrimalDualProd E)) (b : PrimalDualProd E) : EReal :=
  simonsP M b + (simonsQ b : EReal)

theorem simonsPhi_def (M : Set (PrimalDualProd E)) :
    simonsPhi M = fun b ↦ simonsP M b + (simonsQ b : EReal) := (rfl)

theorem simonsPhi_apply (M : Set (PrimalDualProd E)) (b : PrimalDualProd E) :
    simonsPhi M b = simonsP M b + (simonsQ b : EReal) := (rfl)

/-- For a maximally monotone subset `M`, `q(b) ≤ Φ_M(b)` for every `b : PrimalDualProd E`. -/
theorem IsMaximalMonotoneSubset.simonsQ_le_simonsPhi {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (b : PrimalDualProd E) :
    (simonsQ b : EReal) ≤ simonsPhi M b := by
  rw [simonsPhi_apply]
  simpa using add_le_add (hM.simonsP_nonneg b) (le_rfl : (simonsQ b : EReal) ≤ simonsQ b)

/-- For a maximally monotone subset `M`, `Φ_M(m) = q(m)` at every `m ∈ M`. -/
theorem IsMaximalMonotoneSubset.simonsPhi_eq_simonsQ_of_mem {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) {m : PrimalDualProd E} (hm : m ∈ M) :
    simonsPhi M m = (simonsQ m : EReal) := by
  rw [simonsPhi_apply, hM.simonsP_eq_zero_of_mem hm, zero_add]

/-- Representation of `simonsPhi` as a pointwise supremum of continuous affine functionals:
`Φ_M(b) = ⨆ m ∈ M, (⟨b, L m⟩ - q(m))`. -/
theorem simonsPhi_eq_iSup (M : Set (PrimalDualProd E)) (b : PrimalDualProd E) :
    simonsPhi M b = ⨆ m ∈ M, ((primalDualPairing E b (simonsL m) - simonsQ m : ℝ) : EReal) := by
  have hadd : simonsP M b + (simonsQ b : EReal) = simonsP M b - ((-simonsQ b : ℝ) : EReal) := by
    rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
  rw [simonsPhi_apply, hadd, simonsP_eq_iSup_neg, ← EReal.iSup_sub_coe]
  refine iSup_congr fun m ↦ ?_
  by_cases hm : m ∈ M
  · simp only [hm, iSup_pos, ← EReal.coe_sub]
    congr 1; rw [simonsQ_sub, primalDualPairing_simonsL_comm]; ring
  · simp [hm]

/-- Coordinatewise Fitzpatrick formula for `simonsPhi`: for `(x, x*) ∈ E × E*`,
`Φ_M(x, x*) = ⨆ (s, s*) ∈ M, (x*(s) + s*(x) - s*(s))`. -/
theorem simonsPhi_toLp_eq_iSup (M : Set (PrimalDualProd E)) (x : E) (xStar : StrongDual ℝ E) :
    simonsPhi M (WithLp.toLp 2 (x, xStar)) =
      ⨆ m ∈ M, ((xStar m.fst + m.snd x - m.snd m.fst : ℝ) : EReal) := by
  rw [simonsPhi_eq_iSup]
  refine iSup_congr fun m ↦ iSup_congr fun _ ↦ ?_
  congr 1
  rw [primalDualPairing_simonsL, simonsQ_def]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  ring

/-- For a maximally monotone subset `M`, the Fitzpatrick function `Φ_M` is proper, convex, and
lower semicontinuous (`IsPCLSC (simonsPhi M)`). -/
theorem IsMaximalMonotoneSubset.isPCLSC_simonsPhi {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    IsPCLSC (simonsPhi M) := by
  rw [isPCLSC_iff]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := hM.nonempty
    refine TauCeti.isProper_iff.mpr ⟨fun b ↦ ?_, m₀, ?_⟩
    · rw [simonsPhi_apply, ne_eq, EReal.add_eq_bot_iff]
      push Not
      exact ⟨hM.simonsP_ne_bot b, EReal.coe_ne_bot _⟩
    · rw [hM.simonsPhi_eq_simonsQ_of_mem hm₀]
      exact EReal.coe_ne_top _
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, simonsPhi_eq_iSup, iSup₂_le_iff, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    intro m hm
    have h1 := hp₁ m hm
    have h2 := hp₂ m hm
    have hlin : primalDualPairing E (a • p₁.1 + b • p₂.1) (simonsL m) - simonsQ m =
        a * (primalDualPairing E p₁.1 (simonsL m) - simonsQ m) +
          b * (primalDualPairing E p₂.1 (simonsL m) - simonsQ m) := by
      rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      calc a * primalDualPairing E p₁.1 (simonsL m) + b * primalDualPairing E p₂.1 (simonsL m) -
              simonsQ m
          = a * primalDualPairing E p₁.1 (simonsL m) + b * primalDualPairing E p₂.1 (simonsL m) -
              (a + b) * simonsQ m := by rw [hab, one_mul]
        _ = a * (primalDualPairing E p₁.1 (simonsL m) - simonsQ m) +
              b * (primalDualPairing E p₂.1 (simonsL m) - simonsQ m) := by ring
    rw [hlin]
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · have heq : simonsPhi M =
        fun b ↦ ⨆ m ∈ M, ((primalDualPairing E b (simonsL m) - simonsQ m : ℝ) : EReal) :=
      funext (simonsPhi_eq_iSup M)
    rw [heq]
    refine lowerSemicontinuous_biSup fun m _ ↦ Continuous.lowerSemicontinuous ?_
    have hcont_pair : Continuous fun b : PrimalDualProd E ↦ primalDualPairing E b (simonsL m) := by
      have h := (primalDualDualEquiv E (simonsL m)).continuous
      exact h.congr fun b ↦ primalDualDualEquiv_apply (simonsL m) b
    exact continuous_coe_real_ereal.comp (hcont_pair.sub continuous_const)

/-- For a maximally monotone subset `M`, the Fenchel conjugate of `Φ_M` satisfies
`Φ_M*(b*) = F_M(b*) + q̃(b*)` for all `b* ∈ B*`. -/
theorem IsMaximalMonotoneSubset.simonsConj_simonsPhi {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsConj (simonsPhi M) bStar = simonsF M bStar + (simonsQ bStar : EReal) := by
  have hadd : simonsF M bStar + (simonsQ bStar : EReal) =
      simonsF M bStar - ((-simonsQ bStar : ℝ) : EReal) := by
    rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
  have hneg : - (⨅ b : PrimalDualProd E,
      (simonsP M b + ((simonsQ (bStar - simonsL b) : ℝ) : EReal))) =
      ⨆ b : PrimalDualProd E, -(simonsP M b + ((simonsQ (bStar - simonsL b) : ℝ) : EReal)) :=
    OrderIso.map_iInf EReal.negOrderIso _
  rw [simonsConj_apply, hadd, simonsF_apply, hneg, ← EReal.iSup_sub_coe]
  refine iSup_congr fun b ↦ ?_
  have hp_bot := hM.simonsP_ne_bot b
  rw [simonsPhi_apply]
  rcases eq_or_ne (simonsP M b) ⊤ with hp_top | hp_top
  · simp [hp_top]
  · set pb : ℝ := (simonsP M b).toReal
    have hpb : simonsP M b = (pb : EReal) := (EReal.coe_toReal hp_top hp_bot).symm
    rw [hpb, simonsQ_sub_simonsL]
    norm_cast; ring

/-- For a maximally monotone subset `M`, the biconjugate of `Φ_M` along `simonsL` satisfies
`Φ_M**(L̃ b*) = q̃(b*) - (F_M □ q̃)(b*)` for all `b* ∈ B*`. -/
theorem IsMaximalMonotoneSubset.simonsBiconj_simonsPhi_simonsL {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsBiconj (simonsPhi M) (simonsL bStar) =
      (simonsQ bStar : EReal) -
        TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsQ z : EReal)) bStar := by
  rw [simonsBiconj_apply, TauCeti.infimalConv_apply, ereal_coe_sub_iInf]
  refine iSup_congr fun cStar ↦ ?_
  rw [hM.simonsConj_simonsPhi cStar]
  have hf_bot := hM.simonsF_ne_bot cStar
  rcases eq_or_ne (simonsF M cStar) ⊤ with hf_top | hf_top
  · simp [hf_top]
  · set fc : ℝ := (simonsF M cStar).toReal
    have hfc : simonsF M cStar = (fc : EReal) := (EReal.coe_toReal hf_top hf_bot).symm
    rw [hfc, simonsQ_sub bStar cStar, primalDualPairing_simonsL_comm bStar cStar]
    norm_cast; ring

/-- **Reconstruction of `P_M` from `F_M`.** For a maximally monotone subset `M` and every
`b : PrimalDualProd E`, `P_M(b) = -(F_M □ q̃)(L b)`. -/
theorem IsMaximalMonotoneSubset.simonsP_eq_neg_infimalConv_simonsF_simonsQ_simonsL
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M) (b : PrimalDualProd E) :
    simonsP M b =
      - TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsQ z : EReal)) (simonsL b) := by
  have hfm := (simonsBiconj_simonsL_simonsL hM.isPCLSC_simonsPhi b).1
  rw [hM.simonsBiconj_simonsPhi_simonsL (simonsL b), simonsQ_simonsL, simonsPhi_apply] at hfm
  have hsub : simonsP M b + (simonsQ b : EReal) - (simonsQ b : EReal) =
      (simonsQ b : EReal) -
        TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsQ z : EReal)) (simonsL b) -
        (simonsQ b : EReal) :=
    congrArg (fun z : EReal ↦ z - (simonsQ b : EReal)) hfm.symm
  rwa [EReal.add_sub_cancel_right, ereal_coe_sub_self_sub] at hsub

end SimonsFAndPhi

section HalfNormSubSqAndExactDuality

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shifted quadratic norm functional $j_c \colon B \to \mathbb{R}$ defined by
$j_c(b) = \frac{1}{2}\|c - b\|^2$. -/
def halfNormSubSq (c b : PrimalDualProd E) : ℝ := (1 / 2 : ℝ) * ‖c - b‖ ^ 2

theorem halfNormSubSq_def (c : PrimalDualProd E) :
    halfNormSubSq c = fun b ↦ (1 / 2 : ℝ) * ‖c - b‖ ^ 2 := (rfl)

@[simp, grind =]
theorem halfNormSubSq_apply (c b : PrimalDualProd E) :
    halfNormSubSq c b = (1 / 2 : ℝ) * ‖c - b‖ ^ 2 := (rfl)

/-- For every `c : PrimalDualProd E`, `halfNormSubSq c` is convex on `Set.univ`. -/
theorem convexOn_halfNormSubSq (c : PrimalDualProd E) :
    ConvexOn ℝ univ (halfNormSubSq c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [halfNormSubSq_apply, smul_eq_mul]
  have hcomb : c - (a • x + b • y) = a • (c - x) + b • (c - y) := by
    calc c - (a • x + b • y)
        = (a + b) • c - (a • x + b • y) := by rw [hab, one_smul]
      _ = a • (c - x) + b • (c - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖c - (a • x + b • y)‖ ≤ a * ‖c - x‖ + b * ‖c - y‖ := by
    rw [hcomb]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq1 : ‖c - (a • x + b • y)‖ ^ 2 ≤ (a * ‖c - x‖ + b * ‖c - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖c - x‖ ^ 2 + b * ‖c - y‖ ^ 2 - (a * ‖c - x‖ + b * ‖c - y‖) ^ 2 =
      a * b * (‖c - x‖ - ‖c - y‖) ^ 2 := by
    calc a * ‖c - x‖ ^ 2 + b * ‖c - y‖ ^ 2 - (a * ‖c - x‖ + b * ‖c - y‖) ^ 2
        = (a + b) * (a * ‖c - x‖ ^ 2 + b * ‖c - y‖ ^ 2) - (a * ‖c - x‖ + b * ‖c - y‖) ^ 2 := by
          rw [hab, one_mul]
      _ = a * b * (‖c - x‖ - ‖c - y‖) ^ 2 := by ring
  nlinarith [sq_nonneg (‖c - x‖ - ‖c - y‖), mul_nonneg ha hb]

/-- For every `c : PrimalDualProd E`, `halfNormSubSq c` is norm-continuous. -/
theorem continuous_halfNormSubSq (c : PrimalDualProd E) :
    Continuous (halfNormSubSq c) :=
  continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)

/-- Fenchel conjugate of `halfNormSubSq c`: for all `c : PrimalDualProd E` and `a* ∈ B*`,
`j_c*(a*) = (1 / 2) ‖a*‖² + ⟨c, a*⟩`. -/
theorem simonsConj_halfNormSubSq (c : PrimalDualProd E)
    (aStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsConj (fun b ↦ (halfNormSubSq c b : EReal)) aStar =
      (((1 / 2 : ℝ) * ‖aStar‖ ^ 2 + primalDualPairing E c aStar : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine simonsConj_le_iff.mpr fun b ↦ ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, halfNormSubSq_apply]
    have hlin : primalDualPairing E b aStar =
        primalDualPairing E c aStar + primalDualPairing E (c - b) (-aStar) := by
      rw [map_sub, LinearMap.sub_apply, map_neg, map_neg]
      ring
    have hcs := (le_abs_self _).trans (abs_primalDualPairing_le (c - b) (-aStar))
    rw [norm_neg] at hcs
    nlinarith [sq_nonneg (‖c - b‖ - ‖aStar‖)]
  · refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
    rw [EReal.coe_le_coe_iff]
    by_contra! hlt
    set ε : ℝ := (1 / 2 : ℝ) * ‖aStar‖ ^ 2 + primalDualPairing E c aStar - z
    have hε_pos : 0 < ε := sub_pos.mpr hlt
    by_cases ha0 : ‖aStar‖ = 0
    · have hle := sub_le_simonsConj (fun b ↦ (halfNormSubSq c b : EReal)) c aStar
      rw [halfNormSubSq_apply, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
        EReal.coe_zero, sub_zero] at hle
      have hcz : (z : EReal) < (primalDualPairing E c aStar : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by rw [ha0] at hlt; linarith)
      exact (hz.trans hcz).not_ge hle
    · have ha_pos : 0 < ‖aStar‖ := lt_of_le_of_ne (norm_nonneg aStar) (Ne.symm ha0)
      set φ : StrongDual ℝ (PrimalDualProd E) := primalDualDualEquiv E (-aStar)
      have hφ_norm : ‖φ‖ = ‖aStar‖ := by simp [φ]
      obtain ⟨v, hv_norm, hv_val⟩ := exists_norm_le_one_and_sub_le_dual_apply φ
        (show 0 < ε / ‖aStar‖ from div_pos hε_pos ha_pos)
      set u : PrimalDualProd E := ‖aStar‖ • v
      have hu_norm : ‖u‖ ≤ ‖aStar‖ := by
        rw [norm_smul, Real.norm_of_nonneg ha_pos.le]
        exact mul_le_of_le_one_right ha_pos.le hv_norm
      have hu_sq : ‖u‖ ^ 2 ≤ ‖aStar‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_norm 2
      have hφu : ‖aStar‖ ^ 2 - ε ≤ φ u := by
        have hmul := mul_le_mul_of_nonneg_left hv_val ha_pos.le
        rw [hφ_norm, mul_sub, mul_div_cancel₀ ε ha_pos.ne', ← sq] at hmul
        simpa [u, map_smul, smul_eq_mul] using hmul
      have hval : z ≤ primalDualPairing E (c - u) aStar - halfNormSubSq c (c - u) := by
        rw [halfNormSubSq_apply, sub_sub_cancel]
        have hlin : primalDualPairing E (c - u) aStar = primalDualPairing E c aStar + φ u := by
          rw [show φ u = primalDualPairing E u (-aStar) from primalDualDualEquiv_apply (-aStar) u,
            map_sub, LinearMap.sub_apply, map_neg]
          ring
        rw [hlin]; dsimp only [ε] at hφu; linarith
      have hge : (z : EReal) ≤ simonsConj (fun b ↦ (halfNormSubSq c b : EReal)) aStar :=
        (EReal.coe_le_coe_iff.mpr hval).trans (by
          rw [EReal.coe_sub]
          exact sub_le_simonsConj (fun b ↦ (halfNormSubSq c b : EReal)) (c - u) aStar)
      exact hz.not_ge hge

/-- **Exact infimal-convolution duality between `P_M □ r` and `(F_M □ r̃) ∘ L`.** For a maximally
monotone subset `M` and every `c : PrimalDualProd E`, there exists `b* ∈ B*` attaining
`(F_M □ r̃)(L c) = F_M(b*) + r̃(L c - b*)` such that `(P_M □ r)(c) = -(F_M(b*) + r̃(L c - b*))`. -/
theorem IsMaximalMonotoneSubset.exists_min_simonsF_add_simonsR_simonsL
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M) (c : PrimalDualProd E) :
    ∃ bStar : PrimalDualProd (StrongDual ℝ E),
      simonsF M bStar + (simonsR (simonsL c - bStar) : EReal) =
          TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsR z : EReal)) (simonsL c) ∧
        TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) c =
          -(simonsF M bStar + (simonsR (simonsL c - bStar) : EReal)) := by
  let g : PrimalDualProd E → EReal := fun b ↦ (halfNormSubSq c b : EReal)
  have hterm (b : PrimalDualProd E) :
      simonsP M b + (simonsR (c - b) : EReal) =
        (simonsQ c : EReal) -
          ((primalDualPairing E b (simonsL c) : EReal) - (simonsPhi M + g) b) := by
    have hp_bot := hM.simonsP_ne_bot b
    rcases eq_or_ne (simonsP M b) ⊤ with hp_top | hp_top
    · have htop_eq (r₁ r₂ r₃ r₄ r₅ : ℝ) :
          (⊤ : EReal) + (r₁ : EReal) =
            (r₂ : EReal) - ((r₃ : EReal) - ((⊤ : EReal) + (r₄ : EReal) + (r₅ : EReal))) := by simp
      rw [Pi.add_apply, simonsPhi_apply, hp_top]
      exact htop_eq _ _ _ _ _
    · set pb : ℝ := (simonsP M b).toReal
      have hpb : simonsP M b = (pb : EReal) := (EReal.coe_toReal hp_top hp_bot).symm
      simp only [g, Pi.add_apply, simonsPhi_apply, halfNormSubSq_apply, hpb]
      rw [simonsR_apply, simonsQ_sub c b, primalDualPairing_simonsL_comm c b]
      norm_cast; ring
  have hprimal_eq :
      TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) c =
        (simonsQ c : EReal) - simonsConj (simonsPhi M + g) (simonsL c) := by
    rw [TauCeti.infimalConv_apply, simonsConj_apply, ereal_coe_sub_iSup]
    exact iInf_congr hterm
  have hconj_le : simonsConj (simonsPhi M + g) (simonsL c) ≤ (simonsQ c : EReal) := by
    refine simonsConj_le_iff.mpr fun b ↦ ?_
    have hnn : (0 : EReal) ≤ simonsP M b + (simonsR (c - b) : EReal) :=
      add_nonneg (hM.simonsP_nonneg b) (EReal.coe_nonneg.mpr (simonsR_nonneg (c - b)))
    rw [hterm b] at hnn
    exact le_coe_of_zero_le_coe_sub hnn
  have hconj_ne_top :
      TauCeti.fenchelConjugate (topDualPairing ℝ (PrimalDualProd E)).flip
        (simonsPhi M + g) (primalDualDualEquiv E (simonsL c)) ≠ ⊤ := by
    rw [← TauCeti.strongDualPairing_def, ← simonsConj_eq_fenchelConjugate_strongDualPairing]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hconj_le
  have hg_conv : Convex ℝ {q : PrimalDualProd E × ℝ | g q.1 ≤ q.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [g, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    exact ((convexOn_halfNormSubSq c).2 trivial trivial ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb))
  obtain ⟨m₀, hm₀⟩ := hM.nonempty
  have hm₀_top : simonsPhi M m₀ ≠ ⊤ :=
    (hM.simonsPhi_eq_simonsQ_of_mem hm₀) ▸ EReal.coe_ne_top _
  have hqual : ∃ x₀ : PrimalDualProd E,
      simonsPhi M x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ K : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ K :=
    ⟨m₀, hm₀_top, EReal.coe_ne_top _, halfNormSubSq c m₀ + 1,
      ((continuous_halfNormSubSq c).continuousAt.eventually
        (isOpen_Iio.mem_nhds (lt_add_one (halfNormSubSq c m₀)))).mono fun _ hw ↦
          EReal.coe_le_coe_iff.mpr hw.le⟩
  obtain ⟨η, hsum_eq, hexact⟩ := TauCeti.exists_isExactInfimalConvAt_fenchelConjugate_add
    hM.isPCLSC_simonsPhi.convex_epigraph hg_conv hM.isPCLSC_simonsPhi.ne_bot
    (fun w ↦ EReal.coe_ne_bot _) hqual hconj_ne_top
  set bStar : PrimalDualProd (StrongDual ℝ E) := (primalDualDualEquiv E).symm η
  have hη_eq : η = primalDualDualEquiv E bStar :=
    ((primalDualDualEquiv E).apply_symm_apply η).symm
  have hdual_term (dStar : PrimalDualProd (StrongDual ℝ E)) :
      TauCeti.fenchelConjugate (topDualPairing ℝ (PrimalDualProd E)).flip
          (simonsPhi M) (primalDualDualEquiv E dStar) +
        TauCeti.fenchelConjugate (topDualPairing ℝ (PrimalDualProd E)).flip g
          (primalDualDualEquiv E (simonsL c) - primalDualDualEquiv E dStar) =
        simonsF M dStar + (simonsR (simonsL c - dStar) : EReal) + (simonsQ c : EReal) := by
    rw [← map_sub, ← TauCeti.strongDualPairing_def,
      ← simonsConj_eq_fenchelConjugate_strongDualPairing,
      ← simonsConj_eq_fenchelConjugate_strongDualPairing,
      hM.simonsConj_simonsPhi dStar, simonsConj_halfNormSubSq c (simonsL c - dStar),
      ereal_add_coe_add_coe, ereal_add_coe_add_coe]
    congr 1; norm_cast
    rw [map_sub (primalDualPairing E c), primalDualPairing_simonsL_self, simonsR_apply,
      simonsQ_simonsL_sub]
    ring
  have hmin_le (dStar : PrimalDualProd (StrongDual ℝ E)) :
      simonsF M bStar + (simonsR (simonsL c - bStar) : EReal) ≤
        simonsF M dStar + (simonsR (simonsL c - dStar) : EReal) := by
    have hle := (TauCeti.isExactInfimalConvAt_iff_forall_le.mp hexact)
      (primalDualDualEquiv E dStar)
    rw [hη_eq, hdual_term bStar, hdual_term dStar] at hle
    have hsub := EReal.sub_le_sub hle (le_rfl : (simonsQ c : EReal) ≤ simonsQ c)
    rwa [EReal.add_sub_cancel_right, EReal.add_sub_cancel_right] at hsub
  have hexact_F :
      simonsF M bStar + (simonsR (simonsL c - bStar) : EReal) =
        TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsR z : EReal)) (simonsL c) :=
    (TauCeti.isExactInfimalConvAt_iff.mp
      ((TauCeti.isExactInfimalConvAt_iff_forall_le
        (f := simonsF M) (g := fun z ↦ (simonsR z : EReal))).mpr hmin_le)).symm
  have hconj_val :
      simonsConj (simonsPhi M + g) (simonsL c) =
        simonsF M bStar + (simonsR (simonsL c - bStar) : EReal) + (simonsQ c : EReal) := by
    rw [simonsConj_eq_fenchelConjugate_strongDualPairing, TauCeti.strongDualPairing_def,
      hsum_eq, hη_eq, hdual_term bStar]
  refine ⟨bStar, hexact_F, ?_⟩
  rw [hprimal_eq, hconj_val, ereal_coe_sub_add_coe_cancel]

/-- **Duality between `P_M □ r` and `(F_M □ r̃) ∘ L`.** For any maximally monotone subset `M` and
any `c : PrimalDualProd E`, `(P_M □ r)(c) = -(F_M □ r̃)(L c)`. -/
theorem IsMaximalMonotoneSubset.infimalConv_simonsP_simonsR_eq
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M) (c : PrimalDualProd E) :
    TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) c =
      - TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsR z : EReal)) (simonsL c) := by
  obtain ⟨bStar, hexact, hval⟩ := hM.exists_min_simonsF_add_simonsR_simonsL c
  rw [hval, hexact]

/-- **Exactness of `(F_M □ r̃)(L c)`.** For any maximally monotone subset `M` and any
`c : PrimalDualProd E`, the dual infimal convolution `(F_M □ r̃)(L c)` is attained. -/
theorem IsMaximalMonotoneSubset.isExactInfimalConv_simonsF_simonsR_simonsL
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M) (c : PrimalDualProd E) :
    TauCeti.IsExactInfimalConv (simonsF M) (fun z ↦ (simonsR z : EReal)) (simonsL c) := by
  obtain ⟨bStar, hexact, -⟩ := hM.exists_min_simonsF_add_simonsR_simonsL c
  exact TauCeti.isExactInfimalConv_iff.mpr ⟨bStar, hexact.symm⟩

/-- If `M` is maximally monotone and `F_M ≥ 0` everywhere on `B*`, then `(P_M □ r)(c) = 0` for all
`c : PrimalDualProd E`. -/
theorem IsMaximalMonotoneSubset.infimalConv_simonsP_simonsR_eq_zero_of_simonsF_nonneg
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M)
    (hF : ∀ bStar : PrimalDualProd (StrongDual ℝ E), (0 : EReal) ≤ simonsF M bStar)
    (c : PrimalDualProd E) :
    TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) c = 0 := by
  have hprimal_nn :
      (0 : EReal) ≤ TauCeti.infimalConv (simonsP M) (fun z ↦ (simonsR z : EReal)) c :=
    TauCeti.le_infimalConv_iff.mpr fun b ↦
      add_nonneg (hM.simonsP_nonneg b) (EReal.coe_nonneg.mpr (simonsR_nonneg (c - b)))
  have hdual_nn :
      (0 : EReal) ≤
        TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsR z : EReal)) (simonsL c) :=
    TauCeti.le_infimalConv_iff.mpr fun bStar ↦
      add_nonneg (hF bStar) (EReal.coe_nonneg.mpr (simonsR_nonneg (simonsL c - bStar)))
  refine le_antisymm ?_ hprimal_nn
  rw [hM.infimalConv_simonsP_simonsR_eq c]
  exact ereal_zero_le_neg_iff.mp (by rwa [neg_neg])

/-- If `M` is maximally monotone and `F_M ≥ 0` everywhere on `B*`, then `(F_M □ r̃)(L c) = 0` and
the infimal convolution is exact at `L c` for all `c : PrimalDualProd E`. -/
theorem IsMaximalMonotoneSubset.infimalConv_simonsF_simonsR_simonsL_eq_zero_of_simonsF_nonneg
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M)
    (hF : ∀ bStar : PrimalDualProd (StrongDual ℝ E), (0 : EReal) ≤ simonsF M bStar)
    (c : PrimalDualProd E) :
    TauCeti.infimalConv (simonsF M) (fun z ↦ (simonsR z : EReal)) (simonsL c) = 0 ∧
      TauCeti.IsExactInfimalConv (simonsF M) (fun z ↦ (simonsR z : EReal)) (simonsL c) := by
  refine ⟨?_, hM.isExactInfimalConv_simonsF_simonsR_simonsL c⟩
  have h0 := hM.infimalConv_simonsP_simonsR_eq_zero_of_simonsF_nonneg hF c
  rw [hM.infimalConv_simonsP_simonsR_eq c] at h0
  simpa using congrArg Neg.neg h0

/-- If `M` is maximally monotone and `F_M ≥ 0` everywhere on `B*`, then for every
`c : PrimalDualProd E` there exists `b* ∈ B*` with `F_M(b*) = 0` and `r̃(L c - b*) = 0`. -/
theorem IsMaximalMonotoneSubset.exists_simonsF_eq_zero_and_simonsR_eq_zero
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M)
    (hF : ∀ bStar : PrimalDualProd (StrongDual ℝ E), (0 : EReal) ≤ simonsF M bStar)
    (c : PrimalDualProd E) :
    ∃ bStar : PrimalDualProd (StrongDual ℝ E),
      simonsF M bStar = 0 ∧ simonsR (simonsL c - bStar) = 0 := by
  obtain ⟨bStar, hexact, -⟩ := hM.exists_min_simonsF_add_simonsR_simonsL c
  rw [(hM.infimalConv_simonsF_simonsR_simonsL_eq_zero_of_simonsF_nonneg hF c).1] at hexact
  obtain ⟨hf0, hr0⟩ := ereal_eq_zero_and_eq_zero_of_add_eq_zero (hF bStar)
    (EReal.coe_nonneg.mpr (simonsR_nonneg (simonsL c - bStar))) hexact
  exact ⟨bStar, hf0, EReal.coe_eq_zero.mp hr0⟩

end HalfNormSubSqAndExactDuality

section SimonsFNonnegCMQd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a real Banach space `E`, if `M` is maximally monotone and `F_M ≥ 0` everywhere on `B*`, then
`M` is `CMQd`. -/
theorem IsMaximalMonotoneSubset.isCMQd_of_simonsF_nonneg
    {M : Set (PrimalDualProd E)} (hM : IsMaximalMonotoneSubset M)
    (hF : ∀ bStar : PrimalDualProd (StrongDual ℝ E), (0 : EReal) ≤ simonsF M bStar) :
    IsCMQd M :=
  hM.isCMQd_of_infimalConv_simonsP_simonsR_nonpos fun c ↦
    (hM.infimalConv_simonsP_simonsR_eq_zero_of_simonsF_nonneg hF c).le

end SimonsFNonnegCMQd

/-! ### Section 8 & Definition 9.1: $G_M$, the Gossez extension $M^\sharp$, and `IsTypeNI` -/

section SimonsGAndGossez

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dual potential functional $G_M \colon B^* \to [-\infty, \infty]$ defined by
$G_M(b^*) = -\inf_{m \in M} \widetilde{q}(L m - b^*)$. -/
def simonsG (M : Set (PrimalDualProd E)) (bStar : PrimalDualProd (StrongDual ℝ E)) : EReal :=
  - ⨅ m ∈ M, ((simonsQ (simonsL m - bStar) : ℝ) : EReal)

theorem simonsG_def (M : Set (PrimalDualProd E)) :
    simonsG M = fun bStar ↦ - ⨅ m ∈ M, ((simonsQ (simonsL m - bStar) : ℝ) : EReal) := (rfl)

theorem simonsG_apply (M : Set (PrimalDualProd E)) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsG M bStar = - ⨅ m ∈ M, ((simonsQ (simonsL m - bStar) : ℝ) : EReal) := (rfl)

/-- Supremum representation $G_M(b^*) = \sup_{m \in M} (-\widetilde{q}(L m - b^*))$ in `EReal`. -/
theorem simonsG_eq_iSup_neg (M : Set (PrimalDualProd E))
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsG M bStar = ⨆ m ∈ M, ((-simonsQ (simonsL m - bStar) : ℝ) : EReal) := by
  rw [simonsG_apply, ereal_neg_iInf₂_coe]

/-- Identification of `simonsG M` with `simonsP (simonsL '' M)` on `B*`. -/
theorem simonsG_eq_simonsP_image (M : Set (PrimalDualProd E))
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsG M bStar = simonsP (simonsL '' M) bStar := by
  rw [simonsG_apply, simonsP_apply, biInf_image_eq]

/-- Every `m ∈ M` bounds `simonsG M bStar` from below by `-q̃(L m - b*)`. -/
theorem le_simonsG_of_mem {M : Set (PrimalDualProd E)} {m : PrimalDualProd E} (hm : m ∈ M)
    (bStar : PrimalDualProd (StrongDual ℝ E)) :
    ((-simonsQ (simonsL m - bStar) : ℝ) : EReal) ≤ simonsG M bStar := by
  rw [simonsG_eq_iSup_neg]
  exact le_biSup (fun m' ↦ ((-simonsQ (simonsL m' - bStar) : ℝ) : EReal)) hm

/-- Upper-bound characterization of `simonsG`: `G_M(b*) ≤ a` if and only if `-q̃(L m - b*) ≤ a` for
all `m ∈ M`. -/
theorem simonsG_le_iff {M : Set (PrimalDualProd E)} {bStar : PrimalDualProd (StrongDual ℝ E)}
    {a : EReal} :
    simonsG M bStar ≤ a ↔ ∀ ⦃m⦄, m ∈ M → ((-simonsQ (simonsL m - bStar) : ℝ) : EReal) ≤ a := by
  rw [simonsG_eq_iSup_neg, iSup₂_le_iff]

/-- For every subset `M` of `PrimalDualProd E`, `simonsG M` is norm-lower-semicontinuous on `B*`. -/
theorem lowerSemicontinuous_simonsG (M : Set (PrimalDualProd E)) :
    LowerSemicontinuous (simonsG M) :=
  funext (simonsG_eq_simonsP_image M) ▸ lowerSemicontinuous_simonsP (simonsL '' M)

/-- For a maximally monotone subset `M`, `G_M` never takes the value `⊥`. -/
theorem IsMaximalMonotoneSubset.simonsG_ne_bot {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsG M bStar ≠ ⊥ := by
  obtain ⟨m₀, hm₀⟩ := hM.nonempty
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_simonsG_of_mem hm₀ bStar)

/-- Composition of `simonsG M` with `simonsL` recovers `simonsP M` on `PrimalDualProd E`. -/
@[simp, grind =]
theorem simonsG_simonsL (M : Set (PrimalDualProd E)) (b : PrimalDualProd E) :
    simonsG M (simonsL b) = simonsP M b := by
  rw [simonsG_apply, simonsP_apply]
  congr 1; exact iInf_congr fun _ ↦ iInf_congr fun _ ↦ by rw [← map_sub, simonsQ_simonsL]

/-- For a maximally monotone subset `M`, `G_M(b*) ≤ F_M(b*)` for all `b* ∈ B*`. -/
theorem IsMaximalMonotoneSubset.simonsG_le_simonsF {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsG M bStar ≤ simonsF M bStar := by
  refine simonsG_le_iff.mpr fun m hm ↦ ?_
  rw [simonsF_apply]
  have hle :
      (⨅ b : PrimalDualProd E, (simonsP M b + ((simonsQ (bStar - simonsL b) : ℝ) : EReal))) ≤
        ((simonsQ (simonsL m - bStar) : ℝ) : EReal) :=
    (iInf_le (fun b ↦ simonsP M b + ((simonsQ (bStar - simonsL b) : ℝ) : EReal)) m).trans_eq
      (by rw [hM.simonsP_eq_zero_of_mem hm, zero_add, simonsQ_sub_comm])
  exact EReal.coe_neg _ ▸ EReal.neg_le_neg_iff.mpr hle

/-- The *Gossez extension* $M^\sharp \subseteq B^*$ of a subset `M` of `PrimalDualProd E`,
consisting of all `b* ∈ B*` satisfying `0 ≤ q̃(b* - L m)` for every `m ∈ M`. -/
def gossezExt (M : Set (PrimalDualProd E)) : Set (PrimalDualProd (StrongDual ℝ E)) :=
  {bStar | ∀ ⦃m⦄, m ∈ M → 0 ≤ simonsQ (bStar - simonsL m)}

theorem gossezExt_def (M : Set (PrimalDualProd E)) :
    gossezExt M = {bStar | ∀ ⦃m⦄, m ∈ M → 0 ≤ simonsQ (bStar - simonsL m)} := (rfl)

@[simp, grind =]
theorem mem_gossezExt_iff {M : Set (PrimalDualProd E)}
    {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ gossezExt M ↔ ∀ ⦃m⦄, m ∈ M → 0 ≤ simonsQ (bStar - simonsL m) := (Iff.rfl)

/-- Sublevel characterization of the Gossez extension: `b* ∈ M♯` if and only if `G_M(b*) ≤ 0`. -/
theorem mem_gossezExt_iff_simonsG_nonpos {M : Set (PrimalDualProd E)}
    {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ gossezExt M ↔ simonsG M bStar ≤ 0 := by
  rw [mem_gossezExt_iff, simonsG_le_iff]
  exact forall₂_congr fun _ _ ↦ by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonpos, simonsQ_sub_comm]

/-- Equality `M♯ = {b* ∈ B* | G_M(b*) ≤ 0}`. -/
theorem gossezExt_eq_setOf_simonsG_nonpos (M : Set (PrimalDualProd E)) :
    gossezExt M = {bStar | simonsG M bStar ≤ 0} := by
  ext bStar; exact mem_gossezExt_iff_simonsG_nonpos

/-- For every subset `M`, the Gossez extension `gossezExt M` is norm-closed in `B*`. -/
theorem isClosed_gossezExt (M : Set (PrimalDualProd E)) :
    IsClosed (gossezExt M) := by
  rw [gossezExt_eq_setOf_simonsG_nonpos]
  exact (lowerSemicontinuous_iff_isClosed_preimage.mp (lowerSemicontinuous_simonsG M)) 0

/-- If `M` is monotone, then its canonical image `L(M)` is contained in `gossezExt M`. -/
theorem IsMonotoneSubset.image_simonsL_subset_gossezExt {M : Set (PrimalDualProd E)}
    (hM : IsMonotoneSubset M) :
    simonsL '' M ⊆ gossezExt M := by
  rintro _ ⟨b, hb, rfl⟩
  exact mem_gossezExt_iff.mpr fun m hm ↦ by
    rw [← map_sub, simonsQ_simonsL]; exact isMonotoneSubset_iff.mp hM hb hm

/-- For a maximally monotone subset `M`, `L b ∈ M♯` holds if and only if `b ∈ M`. -/
theorem IsMaximalMonotoneSubset.simonsL_mem_gossezExt_iff {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) {b : PrimalDualProd E} :
    simonsL b ∈ gossezExt M ↔ b ∈ M := by
  rw [mem_gossezExt_iff_simonsG_nonpos, simonsG_simonsL, hM.simonsP_le_zero_iff]

/-- For a maximally monotone subset `M`, the preimage `L⁻¹(M♯)` equals `M`. -/
theorem IsMaximalMonotoneSubset.preimage_simonsL_gossezExt {M : Set (PrimalDualProd E)}
    (hM : IsMaximalMonotoneSubset M) :
    simonsL ⁻¹' gossezExt M = M := by
  ext b; exact hM.simonsL_mem_gossezExt_iff

/-- A subset `M` of `PrimalDualProd E` is *of type (NI)* ("negative infimum") if `0 ≤ G_M(b*)` for
every `b* ∈ B*`. -/
def IsTypeNI (M : Set (PrimalDualProd E)) : Prop :=
  ∀ bStar : PrimalDualProd (StrongDual ℝ E), (0 : EReal) ≤ simonsG M bStar

theorem isTypeNI_def (M : Set (PrimalDualProd E)) :
    IsTypeNI M ↔ ∀ bStar : PrimalDualProd (StrongDual ℝ E), (0 : EReal) ≤ simonsG M bStar :=
  (Iff.rfl)

@[grind =]
theorem isTypeNI_iff {M : Set (PrimalDualProd E)} :
    IsTypeNI M ↔ ∀ bStar : PrimalDualProd (StrongDual ℝ E), (0 : EReal) ≤ simonsG M bStar :=
  (Iff.rfl)

/-- Expanded coordinate characterization of `IsTypeNI`: for all `(y*, y**) ∈ E* × E**`,
`⨅ (x, x*) ∈ M, ⟨x* - y*, x̂ - y**⟩ ≤ 0` in `EReal`. -/
theorem isTypeNI_iff_expanded {M : Set (PrimalDualProd E)} :
    IsTypeNI M ↔
      ∀ (yStar : StrongDual ℝ E) (yBidual : StrongDual ℝ (StrongDual ℝ E)),
        (⨅ m ∈ M,
          (((NormedSpace.inclusionInDoubleDual ℝ E m.fst - yBidual) (m.snd - yStar) : ℝ) :
            EReal)) ≤ 0 := by
  rw [isTypeNI_iff]
  have hterm (m : PrimalDualProd E) (yStar : StrongDual ℝ E)
      (yBidual : StrongDual ℝ (StrongDual ℝ E)) :
      simonsQ (simonsL m - WithLp.toLp 2 (yStar, yBidual)) =
        (NormedSpace.inclusionInDoubleDual ℝ E m.fst - yBidual) (m.snd - yStar) := by
    rw [simonsQ_def]
    simp only [WithLp.sub_fst, WithLp.sub_snd, simonsL_fst, simonsL_snd, WithLp.toLp_fst,
      WithLp.toLp_snd]
  constructor
  · intro h yStar yBidual
    have hb := h (WithLp.toLp 2 (yStar, yBidual))
    rw [simonsG_apply, ereal_zero_le_neg_iff] at hb
    simpa only [hterm] using hb
  · intro h bStar
    have hb : bStar = WithLp.toLp 2 (bStar.fst, bStar.snd) := rfl
    rw [hb, simonsG_apply, ereal_zero_le_neg_iff]
    simpa only [hterm] using h bStar.fst bStar.snd

end SimonsGAndGossez

section DualIdentPotentialsTransport

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma opNorm_comp_linearIsometryEquiv {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (φ : StrongDual ℝ Y) :
    ‖φ.comp e.toLinearIsometry.toContinuousLinearMap‖ = ‖φ‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x ↦
      (φ.le_opNorm (e x)).trans_eq (by rw [e.norm_map]))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_)
  have hy : φ y = (φ.comp e.toLinearIsometry.toContinuousLinearMap) (e.symm y) := by
    rw [ContinuousLinearMap.comp_apply]; congr 1; exact (e.apply_symm_apply y).symm
  exact (congrArg norm hy).trans_le
    (((φ.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm y)).trans_eq
      (by rw [e.symm.norm_map]))

private def strongDualCongr (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E) :
    StrongDual ℝ F ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E) where
  toFun ψ := ψ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  map_add' ψ₁ ψ₂ := by ext xStar; simp
  map_smul' c ψ := by ext xStar; simp
  invFun Ψ := Ψ.comp e.toLinearIsometry.toContinuousLinearMap
  left_inv ψ := by ext y; simp
  right_inv Ψ := by ext xStar; simp
  norm_map' ψ := opNorm_comp_linearIsometryEquiv e.symm ψ

private lemma simonsL_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    (mStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsL (dualIdentEquiv e mStar) =
      dualIdentEquiv (strongDualCongr e) (simonsL mStar) := by
  refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
  · change (simonsL (dualIdentEquiv e mStar)).fst =
      (dualIdentEquiv (strongDualCongr e) (simonsL mStar)).fst
    rw [simonsL_fst, dualIdentEquiv_snd, dualIdentEquiv_fst, simonsL_fst]
    rfl
  · change (simonsL (dualIdentEquiv e mStar)).snd =
      (dualIdentEquiv (strongDualCongr e) (simonsL mStar)).snd
    ext ψ
    rw [simonsL_snd, dualIdentEquiv_fst, dualIdentEquiv_snd, simonsL_snd]
    simp [strongDualCongr, NormedSpace.dual_def]

@[simp, grind =]
theorem simonsP_image_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    (N : Set (PrimalDualProd (StrongDual ℝ E))) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsP (dualIdentEquiv e '' N) (dualIdentEquiv e bStar) = simonsP N bStar := by
  rw [simonsP_apply, simonsP_apply, biInf_image_eq]
  congr 1; exact iInf_congr fun _ ↦ iInf_congr fun _ ↦ by rw [← map_sub, simonsQ_dualIdentEquiv]

/-- Invariance of `IsTypeNI` under `dualIdentEquiv e` for subsets of `B*`. -/
@[simp, grind =]
theorem isTypeNI_image_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    {N : Set (PrimalDualProd (StrongDual ℝ E))} :
    IsTypeNI (dualIdentEquiv e '' N) ↔ IsTypeNI N := by
  have hG (wStar : PrimalDualProd (StrongDual ℝ F)) :
      simonsG (dualIdentEquiv e '' N) wStar =
        simonsG N ((dualIdentEquiv (strongDualCongr e)).symm wStar) := by
    rw [simonsG_apply, simonsG_apply, biInf_image_eq]
    congr 1; refine iInf_congr fun mStar ↦ iInf_congr fun _ ↦ ?_
    have hsub :
        simonsL (dualIdentEquiv e mStar) - wStar =
          dualIdentEquiv (strongDualCongr e)
            (simonsL mStar - (dualIdentEquiv (strongDualCongr e)).symm wStar) := by
      rw [simonsL_dualIdentEquiv, map_sub, LinearIsometryEquiv.apply_symm_apply]
    rw [hsub, simonsQ_dualIdentEquiv]
  rw [isTypeNI_iff, isTypeNI_iff]
  exact ⟨fun h cBidual ↦ by
    simpa [hG, LinearIsometryEquiv.symm_apply_apply] using
      h (dualIdentEquiv (strongDualCongr e) cBidual),
    fun h wStar ↦ by rw [hG]; exact h _⟩

/-- Invariance of `IsTypeNI` under preimage by `dualIdentEquiv e`. -/
@[simp, grind =]
theorem isTypeNI_preimage_dualIdentEquiv (e : F ≃ₗᵢ[ℝ] StrongDual ℝ E)
    {K : Set (PrimalDualProd F)} :
    IsTypeNI (dualIdentEquiv e ⁻¹' K) ↔ IsTypeNI K := by
  conv_rhs => rw [← (dualIdentEquiv e).toEquiv.image_preimage K]
  exact (isTypeNI_image_dualIdentEquiv e).symm

end DualIdentPotentialsTransport

end Papers.arxiv_2407_00479
end
end
