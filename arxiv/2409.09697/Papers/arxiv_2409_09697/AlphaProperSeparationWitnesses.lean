module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Golshani, Rouholah Hoseini Naveh,
   "Adding Abraham clubs and $\alpha$-properness", arXiv:2409.09697 (v1),
   https://arxiv.org/abs/2409.09697v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09697.GeneralAbrahamProper

/-!
# Explicit Recall, Degenerate Finite-Ordinal Refutations, and Separation Witnesses

This module supplements `GeneralAbrahamProper.lean` for Section 3 of Mohammad Golshani and
Rouholah Hoseini Naveh, *"Adding Abraham clubs and $\alpha$-properness"* (`arXiv:2409.09697v1`),
under standard Lean axioms:

1. **Limit-step tower preservation (`alphaTower_isZFGenericCond_of_isSuccLimit`)**: explicit recall
   of `ZFSet.IsAlphaTower.isZFGenericCond_of_isSuccLimit` inside `Papers.arxiv_2409_09697`.
2. **Finite-ordinal refutations (`isEmpty_pfilter_generalAbraham_zero`,
   `not_isClub_abrahamGenericClub_one`)**: for $\alpha = 0$ no generic filter exists because
   $\mathbb{P}[0] = \emptyset$, and for $\alpha = 1$ every generic filter $G$ yields a bounded
   subset $C(G) \subseteq \delta_{M^p_0} + 1 < \omega_1$ that fails cofinality in $\omega_1$.
3. **Unconditional non-degenerate intended-domain witnesses (`exists_nontrivial_generalAbrahamCond`,
   `exists_alphaTower_and_cond_mem`)**: inhabits `GeneralAbrahamCond α` with positive length,
   nonempty witness set, and nonempty side condition, and jointly inhabits regular $\lambda$,
   a well-ordering `wo` on $H(\lambda)$, an $\alpha$-tower $\mathcal{N}$, and a condition
   $p \in \mathbb{P}[\alpha] \cap N_0$ with $\gamma_p > 0$ and $\mathcal{W}_p \neq \emptyset$.
4. **Higher separation instance $\alpha = \omega^2$**: proves
   `IsInfAddIndecomposableCountable (Ordinal.omega0 * Ordinal.omega0)` and specializes
   `<α`-properness, non-`α`-properness, and `ω`-properness of $\mathbb{P}[\omega^2]$.
-/

public section

universe u

open scoped Cardinal Ordinal ZFSet

namespace Papers.arxiv_2409_09697

/-! ### 1. Limit-Step Tower Genericity Recall -/

/-- Limit-step preservation along a `ZFSet.IsAlphaTower`: if $\delta \le \alpha$ is a limit ordinal
and $q \in P$ is $(N_\eta, P, \le)$-generic for every $\eta < \delta$, then $q$ is
$(N_\delta, P, \le)$-generic. -/
theorem alphaTower_isZFGenericCond_of_isSuccLimit {lam : Cardinal.{u}}
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : ZFSet.IsAlphaTower lam wo α N) {δ : Ordinal.{u}} (hδ : δ ≤ α)
    (hlim : Order.IsSuccLimit δ) {pSet leSet q : ZFSet.{u}} (hq : q ∈ pSet)
    (hgen : ∀ η < δ, ZFSet.IsZFGenericCond pSet leSet (N η) q) :
    ZFSet.IsZFGenericCond pSet leSet (N δ) q :=
  hN.isZFGenericCond_of_isSuccLimit hδ hlim hq hgen

/-! ### 2. Generic-Filter Refutations for Degenerate Finite Cases $\alpha = 0$ and $\alpha = 1$ -/

/-- For $\alpha = 0$, the forcing poset `ZFSet.ForcingCond (generalAbrahamPoset 0)
(generalAbrahamLe 0)` is empty and hence admits no `Order.PFilter`. -/
theorem isEmpty_pfilter_generalAbraham_zero :
    IsEmpty (Order.PFilter
      (ZFSet.ForcingCond (generalAbrahamPoset (0 : Ordinal.{u}))
        (generalAbrahamLe (0 : Ordinal.{u})))) :=
  ⟨fun G ↦ let ⟨p, _⟩ := G.nonempty; isEmpty_generalAbrahamCond_zero.false
    ((generalAbrahamOrderIso (0 : Ordinal.{u})).symm p)⟩

/-- For $\alpha = 1$, no filter $G$ on `ZFSet.ForcingCond (generalAbrahamPoset 1)
(generalAbrahamLe 1)` produces a club subset `abrahamGenericClub 1 G` in $\omega_1$, because all
conditions in $G$ share `models 0` and hence $C(G)$ is bounded below $\omega_1$. -/
theorem not_isClub_abrahamGenericClub_one
    (G : Order.PFilter
      (ZFSet.ForcingCond (generalAbrahamPoset (1 : Ordinal.{u}))
        (generalAbrahamLe (1 : Ordinal.{u})))) :
    ¬ IsClub (abrahamGenericClub (1 : Ordinal.{u}) G) := by
  intro hclub
  obtain ⟨p₀, hp₀G⟩ := G.nonempty
  let c₀ : GeneralAbrahamCond (1 : Ordinal.{u}) :=
    (generalAbrahamOrderIso (1 : Ordinal.{u})).symm p₀
  let γ₀ : Ordinal.{u} := ZFSet.ordHeight (c₀.models 0)
  have hγ₀_lt : γ₀ < (Cardinal.aleph 1).ord :=
    ZFSet.ordHeight_lt_omega_one (c₀.models_mem 0 zero_le)
  have hγ₀1_lt : γ₀ + 1 < (Cardinal.aleph 1).ord :=
    (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).add_one_lt hγ₀_lt
  obtain ⟨⟨δ, hδ_lt⟩, hδ_mem, hle⟩ := hclub.2 ⟨γ₀ + 1, hγ₀1_lt⟩
  obtain ⟨p, hpG, q, hq_val, ξ, hξ, hδ_eq⟩ := mem_abrahamGenericClub_iff.mp hδ_mem
  have hξ0 : ξ = 0 := le_zero_iff.mp (generalAbrahamCond_one_len_eq_zero q ▸ hξ)
  obtain ⟨r, hrp, hrp₀⟩ := Forcing.compat_iff.mp (G.compat hpG hp₀G)
  let c : GeneralAbrahamCond (1 : Ordinal.{u}) :=
    (generalAbrahamOrderIso (1 : Ordinal.{u})).symm r
  have hcq : c ≤ q := by
    obtain ⟨c', q', hle', hc'eq, hq'eq⟩ :=
      (pair_mem_generalAbrahamLe_iff (α := (1 : Ordinal.{u}))).mp (ZFSet.ForcingCond.le_iff.mp hrp)
    obtain rfl := GeneralAbrahamCond.toZFSet_injective
      (hc'eq.trans (generalAbrahamOrderIso_symm_toZFSet r).symm)
    obtain rfl := GeneralAbrahamCond.toZFSet_injective (hq'eq.trans hq_val.symm)
    exact hle'
  have hcc₀ : c ≤ c₀ := by
    obtain ⟨c', c₀', hle', hc'eq, hc₀'eq⟩ :=
      (pair_mem_generalAbrahamLe_iff (α := (1 : Ordinal.{u}))).mp
        (ZFSet.ForcingCond.le_iff.mp hrp₀)
    obtain rfl := GeneralAbrahamCond.toZFSet_injective
      (hc'eq.trans (generalAbrahamOrderIso_symm_toZFSet r).symm)
    obtain rfl := GeneralAbrahamCond.toZFSet_injective
      (hc₀'eq.trans (generalAbrahamOrderIso_symm_toZFSet p₀).symm)
    exact hle'
  have hq_mod : q.models 0 = c₀.models 0 :=
    (generalAbrahamCond_one_models_zero_eq_of_le hcq).symm.trans
      (generalAbrahamCond_one_models_zero_eq_of_le hcc₀)
  have hδ_le_γ₀ : δ ≤ γ₀ := by
    have hEq : δ = γ₀ := hδ_eq.symm.trans (by rw [hξ0, hq_mod])
    exact hEq.le
  exact (not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl)) ((Subtype.mk_le_mk.mp hle).trans hδ_le_γ₀)

/-! ### 3. Unconditional Non-Degenerate Intended-Domain Witnesses -/

/-- For every infinite additively indecomposable countable ordinal $\alpha$, there exists a
non-trivial condition $p \in \mathbb{P}[\alpha]$ with positive length $\gamma_p > 0$, nonempty
witness set, and nonempty side condition. -/
theorem exists_nontrivial_generalAbrahamCond {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) :
    ∃ p : GeneralAbrahamCond α,
      0 < p.len ∧ p.witness.Nonempty ∧ ∃ ξ ≤ p.len, (p.side ξ).Nonempty := by
  obtain ⟨M₀, hM₀, _⟩ :=
    ZFSet.exists_mem_countableElemSubmodels_of_countable Set.countable_empty (Set.empty_subset _)
  let p₀ : GeneralAbrahamCond α := GeneralAbrahamCond.singleModel hα.pos M₀ hM₀
  have h0_lt : (0 : Ordinal.{u}) < (Cardinal.aleph 1).ord :=
    (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).bot_lt
  obtain ⟨M, hM, hS⟩ := exists_isSubmodelTower h0_lt (Set.countable_singleton p₀.toZFSet)
    (Set.singleton_subset_iff.mpr p₀.toZFSet_mem_hereditarilyLt_aleph_one)
  have hp₀M : p₀.toZFSet ∈ M 0 := hS (Set.mem_singleton _)
  let p : GeneralAbrahamCond α := towerExtension hα p₀ hα.pos hM hp₀M
  have hp_len : p.len = p₀.len + 1 + 0 := towerExtension_len hα p₀ hα.pos hM hp₀M
  have h1_wit : p₀.len + 1 + 0 ∈ p.witness :=
    (mem_towerExtension_witness_iff hα p₀ hα.pos hM hp₀M).mpr
      (.inr ⟨0, le_rfl, Ordinal.not_isSuccLimit_zero, rfl⟩)
  have h1_side : p.side (p₀.len + 1 + 0) = {(ZFSet.ordHeight (M 0) + 1).toZFSet} :=
    towerExtension_side_add hα p₀ hα.pos hM hp₀M (le_rfl : (0 : Ordinal.{u}) ≤ 0)
  refine ⟨p, hp_len ▸ (add_zero (p₀.len + 1)).symm ▸
      zero_le.trans_lt (Order.lt_add_one_iff.mpr le_rfl),
    ⟨p₀.len + 1 + 0, h1_wit⟩, p₀.len + 1 + 0, hp_len ▸ le_rfl,
    (ZFSet.ordHeight (M 0) + 1).toZFSet, ?_⟩
  rw [h1_side]
  exact ZFSet.mem_singleton.mpr rfl

/-- Joint non-vacuity witness for the hypotheses of `exists_star_extension_generalAbraham` and
`isZFAlphaProper_generalAbraham_of_lt`: for every infinite additively indecomposable countable
ordinal $\alpha$ and every $\beta < \alpha$, there exist a large enough regular cardinal
$\lambda$, a well-ordering `wo` on $H(\lambda)$, a `ZFSet.IsAlphaTower lam wo β N`, and a
non-trivial condition $p \in \mathbb{P}[\alpha] \cap N_0$ with $\gamma_p > 0$ and
$\mathcal{W}_p \neq \emptyset$. -/
theorem exists_alphaTower_and_cond_mem {α : Ordinal.{u}}
    (hα : IsInfAddIndecomposableCountable α) {β : Ordinal.{u}} (hβ : β < α) :
    ∃ (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop)
      (N : Ordinal.{u} → ZFSet.{u}) (p : GeneralAbrahamCond α),
      IsWellOrder ↥(H_ lam) wo ∧
      ZFSet.IsLargeEnoughRegCard (generalAbrahamPoset α) lam ∧
      ZFSet.IsAlphaTower lam wo β N ∧
      generalAbrahamPoset α ∈ N 0 ∧
      generalAbrahamLe α ∈ N 0 ∧
      p.toZFSet ∈ generalAbrahamPoset α ∧
      p.toZFSet ∈ N 0 ∧
      0 < p.len ∧
      p.witness.Nonempty := by
  obtain ⟨p, hp_len, hp_wit, _⟩ := exists_nontrivial_generalAbrahamCond hα
  obtain ⟨lam, hlam⟩ := ZFSet.exists_isLargeEnoughRegCard (generalAbrahamPoset α)
  have hlam1 : Cardinal.aleph 1 ≤ lam :=
    (aleph_one_lt_of_isLargeEnoughRegCard_generalAbraham hα.pos hlam).le
  let S : Set ZFSet.{u} := {generalAbrahamPoset α, generalAbrahamLe α, p.toZFSet}
  have hS_sub : S ⊆ H_ lam := by
    rintro z (rfl | rfl | rfl)
    · exact hlam.mem_hereditarilyLt
    · exact hlam.prod_mem_hereditarilyLt (isZFPreorder_generalAbraham α).1
    · exact ZFSet.hereditarilyLt_mono hlam1 p.toZFSet_mem_hereditarilyLt_aleph_one
  obtain ⟨N, hN, hSN⟩ := ZFSet.exists_isAlphaTower hlam.1 hlam1 WellOrderingRel
    (hβ.trans hα.lt_omega_one) (Set.to_countable S) hS_sub
  exact ⟨lam, WellOrderingRel, N, p, inferInstance, hlam, hN,
    hSN (Set.mem_insert _ _),
    hSN (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    mem_generalAbrahamPoset_iff.mpr ⟨p, rfl⟩,
    hSN (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))),
    hp_len, hp_wit⟩

/-! ### 4. Higher Infinite Additively Indecomposable Countable Ordinal $\omega^2$ -/

/-- $\omega \cdot \omega = \omega^2$ is an infinite additively indecomposable countable ordinal. -/
theorem isInfAddIndecomposableCountable_omega0_mul_omega0 :
    IsInfAddIndecomposableCountable (Ordinal.omega0 * Ordinal.omega0) := by
  refine isInfAddIndecomposableCountable_iff_isPrincipal.mpr ⟨?_, ?_, ?_⟩
  · exact Ordinal.le_mul_left Ordinal.omega0 Ordinal.omega0_pos
  · apply Cardinal.lt_ord.mpr
    rw [Ordinal.card_mul, Ordinal.card_omega0, Cardinal.aleph0_mul_aleph0]
    exact Cardinal.aleph0_lt_aleph_one
  · exact Ordinal.isPrincipal_add_mul_of_isPrincipal_add Ordinal.omega0
      (ne_of_gt Ordinal.one_lt_omega0) Ordinal.isPrincipal_add_omega0

private lemma omega0_lt_omega0_mul_omega0 :
    Ordinal.omega0 < Ordinal.omega0 * Ordinal.omega0 :=
  Ordinal.lt_mul_iff.mpr ⟨1, Ordinal.one_lt_omega0, 0, Ordinal.omega0_pos, by simp⟩

/-- Specialization of the main separation theorem to $\alpha = \omega$: $\mathbb{P}[\omega]$ is
$<\omega$-proper and not $\omega$-proper. -/
theorem generalAbraham_lt_alpha_proper_and_not_alpha_proper_omega0 :
    ZFSet.IsZFLtAlphaProper (generalAbrahamPoset (Ordinal.omega0 : Ordinal.{u}))
        (generalAbrahamLe (Ordinal.omega0 : Ordinal.{u})) Ordinal.omega0 ∧
      ¬ ZFSet.IsZFAlphaProper (generalAbrahamPoset (Ordinal.omega0 : Ordinal.{u}))
        (generalAbrahamLe (Ordinal.omega0 : Ordinal.{u})) Ordinal.omega0 :=
  generalAbraham_lt_alpha_proper_and_not_alpha_proper isInfAddIndecomposableCountable_omega0

/-- Specialization of the main separation theorem to $\alpha = \omega^2$: $\mathbb{P}[\omega^2]$
is $<\omega^2$-proper and not $\omega^2$-proper. -/
theorem generalAbraham_lt_alpha_proper_and_not_alpha_proper_omega0_sq :
    ZFSet.IsZFLtAlphaProper
        (generalAbrahamPoset (Ordinal.omega0 * Ordinal.omega0 : Ordinal.{u}))
        (generalAbrahamLe (Ordinal.omega0 * Ordinal.omega0 : Ordinal.{u}))
        (Ordinal.omega0 * Ordinal.omega0) ∧
      ¬ ZFSet.IsZFAlphaProper
        (generalAbrahamPoset (Ordinal.omega0 * Ordinal.omega0 : Ordinal.{u}))
        (generalAbrahamLe (Ordinal.omega0 * Ordinal.omega0 : Ordinal.{u}))
        (Ordinal.omega0 * Ordinal.omega0) :=
  generalAbraham_lt_alpha_proper_and_not_alpha_proper
    isInfAddIndecomposableCountable_omega0_mul_omega0

/-- $\mathbb{P}[\omega^2]$ is $\omega$-proper (an infinite properness degree strictly below
$\omega^2$). -/
theorem isZFAlphaProper_generalAbraham_omega0_sq_omega0 :
    ZFSet.IsZFAlphaProper
      (generalAbrahamPoset (Ordinal.omega0 * Ordinal.omega0 : Ordinal.{u}))
      (generalAbrahamLe (Ordinal.omega0 * Ordinal.omega0 : Ordinal.{u}))
      Ordinal.omega0 :=
  isZFAlphaProper_generalAbraham_of_lt
    isInfAddIndecomposableCountable_omega0_mul_omega0 omega0_lt_omega0_mul_omega0

end Papers.arxiv_2409_09697
