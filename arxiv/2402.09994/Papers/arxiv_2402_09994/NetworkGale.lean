module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09994.Market
public import Papers.arxiv_2402_09994.NetworkFlow
public import Papers.arxiv_2402_09994.MainResult

import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Generalized Network Utilities and Thrifty Equilibria (`arxiv-2402.09994`, Appendix D)

Finite-termination primal-dual algorithms proving budget-decrease (`lem:budget-dec`) and
price-decrease (`lem:price-dec`) monotonicity of the Gale demand correspondence for generalized
network utilities (`thm:network-gale`), together with Farkas-duality Gale demand domination and
the factor-2 thrifty competitive equilibrium bound (`thm::satiate-gale`).

## Main declarations

- **Budget and price decrease (`lem:budget-dec`, `lem:price-dec`)**:
  `GeneralizedNetwork.galeBudgetDec`, `network_galeBudgetDec`, `GeneralizedNetwork.galePriceDec`,
  `network_galePriceDec`.
- **Gale-substitutes (`thm:network-gale`)**: `GeneralizedNetwork.isGaleSubstitutes`,
  `isGaleSubstitutes_of_isGeneralizedNetworkUtility`.
- **Thrifty equilibrium bound (`thm::satiate-gale`)**:
  `exists_mem_galeDemandSet_le_of_thrifty`, `utility_ge_half_thrifty_ce_of_networkUtility`.

## Source correspondence

- `network-utilities.tex`, Appendix D:
  Lemma D.7 & Algorithm 3 (`\label{alg:budget-dec-alg}`,
  lines 132--185: `GeneralizedNetwork.galeBudgetDec`, `network_galeBudgetDec`),
  Lemma D.8 (`\label{lem:price-dec}`, lines 188--210: `GeneralizedNetwork.galePriceDec`,
  `network_galePriceDec`), and lines 214--233 for Theorem 1.5 (`\label{thm:network-gale}`,
  `isGaleSubstitutes_of_isGeneralizedNetworkUtility`, restated from `intro.tex` lines 109--111)
  and Theorem 1.6 (`\label{thm::satiate-gale}`, `exists_mem_galeDemandSet_le_of_thrifty`,
  `utility_ge_half_thrifty_ce_of_networkUtility`, restated from `intro.tex` lines 119--122).

## Formalization notes

- None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2402_09994

section Helpers
private lemma galeDemandSet_congr_on_nonnegOrthant {M : Type*} [Fintype M] {u v : (M → ℝ) → ℝ}
    (huv : ∀ x ∈ nonnegOrthant M, u x = v x) (q : M → ℝ) (b : ℝ) :
    galeDemandSet u q b = galeDemandSet v q b := by
  ext y; simp only [mem_galeDemandSet_iff, galeObj_def]; refine and_congr_right fun hy ↦ ?_
  rw [huv y hy]; exact and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ by rw [huv z hz]
private lemma no_step_of_pot_and_cfg {S C : Type*} [Finite C] (s₀ : S) (pot : S → ℕ) (B : ℕ)
    (isStrict : S → Prop) (cfg : S → C) (rel : S → S → Prop) (hrefl : ∀ s, rel s s)
    (htrans : ∀ {a b c}, rel a b → rel b c → rel a c) (hpot_le : ∀ s, pot s ≤ B)
    (hstep : ∀ s : S, ∃ s' : S, rel s s' ∧ (isStrict s' ∨ pot s < pot s') ∧
      ∀ t, rel s' t → isStrict t → cfg s ≠ cfg t) : False := by
  classical
  cases nonempty_fintype C; choose nxt hrel hprog hno_cfg using hstep
  let seq (n : ℕ) : S := nxt^[n] s₀
  have hsucc (r : ℕ) : seq (r + 1) = nxt (seq r) := Function.iterate_succ_apply' nxt r s₀
  have hrel_le {i j : ℕ} (hij : i ≤ j) : rel (seq i) (seq j) :=
    Nat.le_induction (hrefl _) (fun m _ ih ↦ by rw [hsucc]; exact htrans ih (hrel _)) j hij
  have hex_strict (m : ℕ) : ∃ i, 1 ≤ i ∧ i ≤ B + 1 ∧ isStrict (seq (m + i)) := by
    by_contra hnone; push Not at hnone
    have hgrow : ∀ j ≤ B + 1, j ≤ pot (seq (m + j)) := fun j hj ↦ by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hpr : isStrict (seq (m + j + 1)) ∨ pot (seq (m + j)) < pot (seq (m + j + 1)) := by
          rw [hsucc]; exact hprog _
        have hlt := hpr.resolve_left fun hs ↦
          hnone (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hj (by simpa [Nat.add_assoc] using hs)
        have ih' := ih (Nat.le_of_succ_le hj); rw [← Nat.add_assoc]; omega
    have h1 := hgrow (B + 1) le_rfl; have h2 := hpot_le (seq (m + (B + 1))); omega
  choose offset h1 hB hstr using hex_strict
  let idx (n : ℕ) : ℕ := n * (B + 1) + offset (n * (B + 1))
  have hmono : StrictMono idx := fun a b hab ↦ by
    have ha := hB (a * (B + 1)); have hb := h1 (b * (B + 1))
    have hmul := Nat.mul_le_mul_right (B + 1) hab; dsimp only [idx]; nlinarith
  obtain ⟨a, b, hab_ne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card C + 1) ↦ cfg (seq (idx k))) (by simp)
  have hcontra {i j : ℕ} (hij : i < j) (hsj : isStrict (seq j)) (hc : cfg (seq i) = cfg (seq j)) :
      False := hno_cfg (seq i) (seq j) (by rw [← hsucc]; exact hrel_le hij) hsj hc
  exact (lt_or_gt_of_ne hab_ne).elim (fun h ↦ hcontra (hmono h) (hstr _) heq)
    (fun h ↦ hcontra (hmono h) (hstr _) heq.symm)
private noncomputable def potentialConfig {M V E : Type*} (GN : GeneralizedNetwork M V E)
    (pi : V → ℝ) : (E → Bool × Bool) × (V → Bool) := by
  classical exact (fun e ↦ (decide (GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e) ≤ 0),
    decide (0 ≤ GN.net.gain e * pi (GN.net.dst e) - pi (GN.net.src e))),
    fun v ↦ decide (pi v = 0))
private lemma isFittingPair_of_potentialConfig_eq {M V E : Type*} [Fintype E] [DecidableEq V]
    {GN : GeneralizedNetwork M V E} {x₁ x₂ : M → ℝ} {f₁ f₂ : E → ℝ} {pi₁ pi₂ : V → ℝ}
    (h₁ : IsFittingPair GN x₁ f₁ pi₁) (h₂ : IsFittingPair GN x₂ f₂ pi₂)
    (hcfg : potentialConfig GN pi₁ = potentialConfig GN pi₂) : IsFittingPair GN x₂ f₂ pi₁ := by
  classical
  have he := congr_fun (congrArg Prod.fst hcfg); have hz := congr_fun (congrArg Prod.snd hcfg)
  exact (isFittingPair_iff GN x₂ f₂ pi₁).mpr ⟨h₂.isFeasible, h₁.nonneg, h₁.sink_eq_one,
    fun v hvt hlt ↦ (decide_eq_decide.mp (hz v)).mpr (h₂.eq_zero_of_lt_netFlow hvt hlt),
    fun e hlt ↦ (decide_eq_decide.mp (congrArg Prod.fst (he e))).mpr (h₂.reducedGain_nonpos hlt),
    fun e hp ↦ (decide_eq_decide.mp (congrArg Prod.snd (he e))).mpr (h₂.reducedGain_nonneg hp)⟩
private lemma isFittingPair_scale_on_set {M V E : Type*} [Fintype E] [DecidableEq V]
    {GN : GeneralizedNetwork M V E} {x : M → ℝ} {f : E → ℝ} {pi : V → ℝ}
    (hfit : IsFittingPair GN x f pi) (T : Set V) [DecidablePred (· ∈ T)] (hsink : GN.net.sink ∉ T)
    {c : ℝ} (hc : 0 ≤ c) (h1 : ∀ e, GN.net.src e ∈ T → GN.net.dst e ∉ T → f e < GN.net.cap e →
      GN.net.gain e * pi (GN.net.dst e) ≤ c * pi (GN.net.src e))
    (h2 : ∀ e, GN.net.src e ∉ T → GN.net.dst e ∈ T → f e < GN.net.cap e →
      GN.net.gain e * (c * pi (GN.net.dst e)) ≤ pi (GN.net.src e))
    (h3 : ∀ e, GN.net.src e ∈ T → GN.net.dst e ∉ T → 0 < f e →
      c * pi (GN.net.src e) ≤ GN.net.gain e * pi (GN.net.dst e))
    (h4 : ∀ e, GN.net.src e ∉ T → GN.net.dst e ∈ T → 0 < f e →
      pi (GN.net.src e) ≤ GN.net.gain e * (c * pi (GN.net.dst e))) :
    IsFittingPair GN x f (fun v ↦ if v ∈ T then c * pi v else pi v) := by
  refine (isFittingPair_iff GN x f _).mpr ⟨hfit.isFeasible,
    fun v ↦ by split_ifs <;> positivity [hfit.nonneg v], by simp [hsink, hfit.sink_eq_one],
    fun v hvt hlt ↦ by simp [hfit.eq_zero_of_lt_netFlow hvt hlt], fun e hlt ↦ ?_, fun e hpos ↦ ?_⟩
  · have hrg := hfit.reducedGain_nonpos hlt
    by_cases hs : GN.net.src e ∈ T <;> by_cases hd : GN.net.dst e ∈ T <;>
      simp only [hs, hd, ↓reduceIte] <;>
      [nlinarith; linarith [h1 e hs hd hlt]; linarith [h2 e hs hd hlt]; exact hrg]
  · have hrg := hfit.reducedGain_nonneg hpos
    by_cases hs : GN.net.src e ∈ T <;> by_cases hd : GN.net.dst e ∈ T <;>
      simp only [hs, hd, ↓reduceIte] <;>
      [nlinarith; linarith [h3 e hs hd hpos]; linarith [h4 e hs hd hpos]; exact hrg]
private lemma strict_reducedGain_of_not_auxStep_fwd {M V E : Type*} [Fintype E] [DecidableEq V]
    {GN : GeneralizedNetwork M V E} {x : M → ℝ} {f : E → ℝ} {pi : V → ℝ}
    (hfit : IsFittingPair GN x f pi) {e : E} (hlt : f e < GN.net.cap e)
    (hnot : ¬ AuxStep GN f pi (GN.net.src e) (GN.net.dst e)) :
    0 < pi (GN.net.src e) ∧ GN.net.gain e * pi (GN.net.dst e) < pi (GN.net.src e) := by
  have hst := sub_neg.mp (lt_of_le_of_ne (hfit.reducedGain_nonpos hlt) fun heq ↦
    hnot ((auxStep_iff _ _ _ _ _).mpr (Or.inl ⟨e, rfl, rfl, heq, hlt⟩)))
  exact ⟨lt_of_le_of_lt (mul_nonneg (GN.net.gain_pos e).le (hfit.nonneg _)) hst, hst⟩
private lemma strict_reducedGain_of_not_auxStep_bwd {M V E : Type*} [Fintype E] [DecidableEq V]
    {GN : GeneralizedNetwork M V E} {x : M → ℝ} {f : E → ℝ} {pi : V → ℝ}
    (hfit : IsFittingPair GN x f pi) {e : E} (hpos : 0 < f e)
    (hnot : ¬ AuxStep GN f pi (GN.net.dst e) (GN.net.src e)) :
    0 < pi (GN.net.dst e) ∧ pi (GN.net.src e) < GN.net.gain e * pi (GN.net.dst e) := by
  have hst := sub_pos.mp (lt_of_le_of_ne (hfit.reducedGain_nonneg hpos) fun heq ↦
    hnot ((auxStep_iff _ _ _ _ _).mpr (Or.inr ⟨e, rfl, rfl, heq.symm, hpos⟩)))
  exact ⟨pos_of_mul_pos_right (lt_of_le_of_lt (hfit.nonneg _) hst) (GN.net.gain_pos e).le, hst⟩
private lemma auxStep_scale_of_mem {M V E : Type*} {GN : GeneralizedNetwork M V E} {f : E → ℝ}
    {pi : V → ℝ} {T : Set V} [DecidablePred (· ∈ T)] (c : ℝ) {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (h : AuxStep GN f pi u w) : AuxStep GN f (fun v ↦ if v ∈ T then c * pi v else pi v) u w := by
  rcases (auxStep_iff GN f pi u w).mp h with ⟨e, hs, hd, hrg, h1⟩ | ⟨e, hs, hd, hrg, h1⟩
  · exact (auxStep_iff _ _ _ _ _).mpr (Or.inl ⟨e, hs, hd,
      by simp only [hu, hw, ↓reduceIte]; linear_combination c * hrg, h1⟩)
  · exact (auxStep_iff _ _ _ _ _).mpr (Or.inr ⟨e, hs, hd,
      by simp only [hu, hw, ↓reduceIte]; linear_combination c * hrg, h1⟩)
private lemma card_filter_lt_of_subset {V : Type*} [Fintype V] {T T' : Set V}
    [DecidablePred (· ∈ T)] [DecidablePred (· ∈ T')] (hsub : T ⊆ T') {v : V} (hv' : v ∈ T')
    (hv : v ∉ T) : (Finset.univ.filter (· ∈ T)).card < (Finset.univ.filter (· ∈ T')).card :=
  Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsub (Finset.mem_filter.mp hu).2⟩).mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩, fun hm ↦ hv (Finset.mem_filter.mp hm).2⟩
end Helpers

/-! ### 1. Budget-Decrease Property (`lem:budget-dec`, Lemma D.7) -/
section BudgetDecrease
private structure BudgetLoopState {M V E : Type*} [Fintype E] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) (q : M → ℝ) (b' : ℝ) (x₀ : M → ℝ) where
  (xBar : M → ℝ) (fBar : E → ℝ) (piBar : V → ℝ) (alpha : ℝ)
  (hx_nn : xBar ∈ nonnegOrthant M) (hx_le : xBar ≤ x₀) (hfit : IsFittingPair GN xBar fBar piBar)
  (hux_pos : 0 < GN.utility xBar) (halpha_gt : 1 < alpha)
  hpi_le : ∀ j, piBar (GN.supplyVertex j) ≤ (q j / (alpha * b')) * GN.utility xBar
  hpi_eq : ∀ j, 0 < xBar j → piBar (GN.supplyVertex j) = (q j / (alpha * b')) * GN.utility xBar
private noncomputable def budgetPullbackChoice {M V E : Type*} [Fintype E] [DecidableEq V]
    {GN : GeneralizedNetwork M V E} {q : M → ℝ} {b' : ℝ} {x₀ : M → ℝ}
    (s : BudgetLoopState GN q b' x₀) : (M → ℝ) × (E → ℝ) := by
  classical
  exact if IsPullbackOptimal GN s.xBar s.fBar s.piBar s.xBar s.fBar then (s.xBar, s.fBar)
    else let h := exists_isPullbackOptimal GN s.hx_nn s.hfit; (h.choose, h.choose_spec.choose)
private lemma budgetPullbackChoice_spec {M V E : Type*} [Finite M] [Finite V] [Fintype E]
    [DecidableEq V] {GN : GeneralizedNetwork M V E} {q : M → ℝ} {b' : ℝ} {x₀ : M → ℝ}
    (s : BudgetLoopState GN q b' x₀) : IsPullbackOptimal GN s.xBar s.fBar s.piBar
      (budgetPullbackChoice s).1 (budgetPullbackChoice s).2 ∧
      (budgetPullbackChoice s = (s.xBar, s.fBar) ∨
        GN.utility (budgetPullbackChoice s).1 < GN.utility s.xBar) := by
  classical
  dsimp only [budgetPullbackChoice]; split_ifs with hself; · exact ⟨hself, Or.inl rfl⟩
  have hopt := (exists_isPullbackOptimal GN s.hx_nn s.hfit).choose_spec.choose_spec
  rcases isPullbackOptimal_iff.mp hopt with ⟨_, _, hfit', hle, hmin⟩
  refine ⟨hopt, Or.inr (lt_of_le_of_ne (by rwa [hfit'.utility_eq, s.hfit.utility_eq]) fun heq ↦
    hself (isPullbackOptimal_iff.mpr ⟨s.hx_nn, le_rfl, s.hfit, le_rfl, fun x'' f'' hx'' hl hf'' ↦
      ?_⟩))⟩; rw [← s.hfit.utility_eq, ← heq, hfit'.utility_eq]; exact hmin x'' f'' hx'' hl hf''
private def pullbackReachSet {M V E : Type*} (GN : GeneralizedNetwork M V E) (f' : E → ℝ)
    (pi : V → ℝ) (x' : M → ℝ) : Set V :=
  {v : V | ∃ j : M, 0 < x' j ∧ AuxReachable GN f' pi v (GN.supplyVertex j)}
private lemma pullbackReachSet_subset_scaled {M V E : Type*} (GN : GeneralizedNetwork M V E)
    (f' : E → ℝ) (pi : V → ℝ) (x' : M → ℝ) {δ : ℝ}
    [DecidablePred (· ∈ pullbackReachSet GN f' pi x')] :
    let T := pullbackReachSet GN f' pi x'
    T ⊆ pullbackReachSet GN f' (fun v ↦ if v ∈ T then δ * pi v else pi v) x' := by
  intro T v ⟨j, hj, hreach⟩; rw [auxReachable_def] at hreach
  suffices v ∈ T ∧ v ∈ pullbackReachSet GN f' (fun v ↦ if v ∈ T then δ * pi v else pi v) x' from
    this.2
  refine Relation.ReflTransGen.head_induction_on hreach ⟨⟨j, hj, .refl⟩, ⟨j, hj, .refl⟩⟩
    fun {u w} hst _ ih ↦ ?_
  rcases ih.1 with ⟨j₁, hj₁, hw₁⟩; rcases ih.2 with ⟨j₂, hj₂, hw₂⟩
  exact ⟨⟨j₁, hj₁, .head hst hw₁⟩,
    ⟨j₂, hj₂, .head (auxStep_scale_of_mem δ ⟨j₁, hj₁, .head hst hw₁⟩ ih.1 hst) hw₂⟩⟩
/-- Lowering the budget `0 < b' ≤ b` at any price `q ∈ galePriceDomain GN.utility` preserves
domination by the original Gale demand bundle `x`. -/
theorem GeneralizedNetwork.galeBudgetDec {M V E : Type*} [Fintype M] [Finite V] [Fintype E]
    [DecidableEq V] (GN : GeneralizedNetwork M V E) {b b' : ℝ} (hb' : 0 < b') (hbb' : b' ≤ b)
    {q x : M → ℝ} (hq : q ∈ galePriceDomain GN.utility) (hx : x ∈ galeDemandSet GN.utility q b) :
    ∃ x' ∈ galeDemandSet GN.utility q b', x' ≤ x := by
  classical
  cases nonempty_fintype V; rcases eq_or_lt_of_le hbb' with rfl | hlt_b; · exact ⟨x, hx, le_rfl⟩
  have hx_nn : x ∈ nonnegOrthant M := (mem_galeDemandSet_iff.mp hx).1
  obtain ⟨hux_pos, f₀, pi₀, hfit₀, hpi₀_le, hpi₀_eq⟩ :=
    (mem_galeDemandSet_networkUtility_iff GN hx_nn (lt_trans hb' hlt_b) hq).mp hx
  by_contra hno_sol
  let pot (s : BudgetLoopState GN q b' x) : ℕ := (Finset.univ.filter
    (· ∈ pullbackReachSet GN (budgetPullbackChoice s).2 s.piBar (budgetPullbackChoice s).1)).card
  let s₀ : BudgetLoopState GN q b' x :=
    { xBar := x, fBar := f₀, piBar := pi₀, alpha := b / b', hx_nn := hx_nn, hx_le := le_rfl
      hfit := hfit₀, hux_pos := hux_pos, halpha_gt := (one_lt_div hb').mpr hlt_b
      hpi_le := fun j ↦ by rw [div_mul_cancel₀ b hb'.ne']; exact hpi₀_le j
      hpi_eq := fun j hj ↦ by rw [div_mul_cancel₀ b hb'.ne']; exact hpi₀_eq j hj }
  refine no_step_of_pot_and_cfg s₀ pot (Fintype.card V)
    (fun s ↦ GN.utility (budgetPullbackChoice s).1 < GN.utility s.xBar)
    (fun s ↦ potentialConfig GN s.piBar) (fun a b ↦ b.xBar ≤ a.xBar) (fun _ ↦ le_rfl)
    (fun h₁ h₂ ↦ le_trans h₂ h₁) (fun _ ↦ Finset.card_filter_le _ _) fun s ↦ ?_
  obtain ⟨hopt, _⟩ := budgetPullbackChoice_spec s
  set x' := (budgetPullbackChoice s).1; set f' := (budgetPullbackChoice s).2
  rcases isPullbackOptimal_iff.mp hopt with ⟨hx'_nn, hx'_le_bar, hfit', _, hmin_s⟩
  have halpha_pos : 0 < s.alpha := lt_trans zero_lt_one s.halpha_gt
  set alpha' : ℝ := s.alpha * (GN.utility x' / GN.utility s.xBar)
  rcases le_or_gt alpha' 1 with halpha'_le | halpha'_gt
  · exfalso; have hden : 0 < s.alpha - alpha' := by linarith [s.halpha_gt]
    set lam : ℝ := (s.alpha - 1) / (s.alpha - alpha')
    have hlam_nn : 0 ≤ lam := (div_pos (sub_pos.mpr s.halpha_gt) hden).le
    have h1lam_nn : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
    let x'' := lam • x' + (1 - lam) • s.xBar; let f'' := lam • f' + (1 - lam) • s.fBar
    have hx''_nn := convex_nonnegOrthant M hx'_nn s.hx_nn hlam_nn h1lam_nn (add_sub_cancel lam 1)
    have hx''_le_bar : x'' ≤ s.xBar := fun j ↦ by
      simp only [x'', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx'_le_bar j]
    have hfit'' := hfit'.convex s.hfit hlam_nn h1lam_nn (add_sub_cancel lam 1)
    have hux' : GN.utility x' = (alpha' / s.alpha) * GN.utility s.xBar := by
      dsimp only [alpha']; field_simp [halpha_pos.ne', s.hux_pos.ne']
    have hux'' : GN.utility x'' = GN.utility s.xBar / s.alpha := by
      rw [hfit''.utility_eq]; simp only [GeneralizedFlow.netFlow_add,
        GeneralizedFlow.netFlow_smul, ← hfit'.utility_eq, ← s.hfit.utility_eq, hux']
      dsimp only [lam]; field_simp [hden.ne', halpha_pos.ne']; ring
    have hscale (j : M) :
        (q j / b') * GN.utility x'' = (q j / (s.alpha * b')) * GN.utility s.xBar := by
      rw [hux'']; field_simp [hb'.ne', halpha_pos.ne']
    exact hno_sol ⟨x'', (mem_galeDemandSet_networkUtility_iff GN hx''_nn hb' hq).mpr
      ⟨hux'' ▸ div_pos s.hux_pos halpha_pos, f'', s.piBar, hfit'', fun j ↦ (hscale j).symm ▸
        s.hpi_le j, fun j hj ↦ (hscale j).symm ▸ s.hpi_eq j (lt_of_lt_of_le hj (hx''_le_bar j))⟩,
      le_trans hx''_le_bar s.hx_le⟩
  · have hux'_pos : 0 < GN.utility x' := by
      by_contra hle; push Not at hle; dsimp only [alpha'] at halpha'_gt
      rw [le_antisymm hle (GN.utility_nonneg hx'_nn), zero_div, mul_zero] at halpha'_gt; linarith
    set T : Set V := pullbackReachSet GN f' s.piBar x'
    have hback : ∀ {u w : V}, AuxStep GN f' s.piBar u w → w ∈ T → u ∈ T :=
      fun hst ⟨j, hj, hw⟩ ↦ ⟨j, hj, .head hst hw⟩
    let edgeBnd (e : E) : ℝ :=
      if GN.net.src e ∈ T ∧ GN.net.dst e ∉ T ∧ 0 < f' e ∧ 0 < s.piBar (GN.net.src e) then
        (GN.net.gain e * s.piBar (GN.net.dst e)) / s.piBar (GN.net.src e)
      else if GN.net.src e ∉ T ∧ GN.net.dst e ∈ T ∧ f' e < GN.net.cap e ∧
          0 < s.piBar (GN.net.dst e) then
        s.piBar (GN.net.src e) / (GN.net.gain e * s.piBar (GN.net.dst e)) else alpha'
    let vals := insert alpha' (Finset.univ.image edgeBnd)
    set δ' : ℝ := vals.min' (Finset.insert_nonempty _ _)
    have hδ'_le_edge (e : E) : δ' ≤ edgeBnd e :=
      vals.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
    have hδ'_gt_one : 1 < δ' := by
      rw [Finset.lt_min'_iff]; intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hri; · exact halpha'_gt
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hri; dsimp only [edgeBnd]; split_ifs with hc1 hc2
      · exact (one_lt_div hc1.2.2.2).mpr (strict_reducedGain_of_not_auxStep_bwd hfit' hc1.2.2.1
          fun h ↦ hc1.2.1 (hback h hc1.1)).2
      · exact (one_lt_div (mul_pos (GN.net.gain_pos e) hc2.2.2.2)).mpr
          (strict_reducedGain_of_not_auxStep_fwd hfit' hc2.2.2.1
            fun h ↦ hc2.1 (hback h hc2.2.1)).2
      · exact halpha'_gt
    have hδ'_pos : 0 < δ' := lt_trans zero_lt_one hδ'_gt_one
    let pi' (v : V) : ℝ := if v ∈ T then δ' * s.piBar v else s.piBar v
    have hfit_pi' : IsFittingPair GN x' f' pi' := isFittingPair_scale_on_set hfit' T
      (fun ⟨_, hj, hr⟩ ↦ not_auxReachable_of_isPullbackOptimal hopt hj hr) hδ'_pos.le
      (fun e _ _ hlt ↦ by
        nlinarith [hfit'.reducedGain_nonpos hlt, hfit'.nonneg (GN.net.src e), hδ'_gt_one])
      (fun e hs hd hlt ↦ by
        rcases eq_or_lt_of_le (hfit'.nonneg (GN.net.dst e)) with h0 | hpi_p
        · simp [← h0, hfit'.nonneg (GN.net.src e)]
        · have hb := hδ'_le_edge e; simp only [edgeBnd, hs, hd, hlt, hpi_p, false_and,
            not_false_eq_true, and_self, ↓reduceIte] at hb
          linarith [(le_div_iff₀ (mul_pos (GN.net.gain_pos e) hpi_p)).mp hb])
      (fun e hs hd hpos ↦ by
        rcases eq_or_lt_of_le (hfit'.nonneg (GN.net.src e)) with h0 | hpi_p
        · rw [← h0, mul_zero]; exact mul_nonneg (GN.net.gain_pos e).le (hfit'.nonneg _)
        · have hb := hδ'_le_edge e; simp only [edgeBnd, hs, hd, hpos, hpi_p, not_false_eq_true,
            and_self, ↓reduceIte] at hb; linarith [(le_div_iff₀ hpi_p).mp hb])
      (fun e _ _ hpos ↦ by
        have hgp := mul_nonneg (GN.net.gain_pos e).le (hfit'.nonneg (GN.net.dst e))
        nlinarith [hfit'.reducedGain_nonneg hpos, hδ'_gt_one])
    have hratio_eq (j : M) : δ' * ((q j / (s.alpha * b')) * GN.utility s.xBar) =
        (q j / ((alpha' / δ') * b')) * GN.utility x' := by
      dsimp only [alpha']
      field_simp [hb'.ne', halpha_pos.ne', hδ'_pos.ne', s.hux_pos.ne', hux'_pos.ne']
    have hpi'_le j : pi' (GN.supplyVertex j) ≤ (q j / ((alpha' / δ') * b')) * GN.utility x' := by
      rw [← hratio_eq j]; refine le_trans (by dsimp only [pi']; split_ifs <;>
        [exact le_rfl; nlinarith [s.hfit.nonneg (GN.supplyVertex j), hδ'_gt_one]])
        (mul_le_mul_of_nonneg_left (s.hpi_le j) hδ'_pos.le)
    have hpi'_eq (j : M) (hj : 0 < x' j) :
        pi' (GN.supplyVertex j) = (q j / ((alpha' / δ') * b')) * GN.utility x' := by
      have hjT : GN.supplyVertex j ∈ T := ⟨j, hj, .refl⟩; rw [← hratio_eq j]
      simp only [pi', hjT, ↓reduceIte, s.hpi_eq j (lt_of_lt_of_le hj (hx'_le_bar j))]
    rcases eq_or_lt_of_le (vals.min'_le alpha' (Finset.mem_insert_self _ _)) with hδ'_eq | hδ'_lt
    · exfalso; have hone : alpha' / δ' = 1 := by rw [← hδ'_eq]; exact div_self hδ'_pos.ne'
      exact hno_sol ⟨x', (mem_galeDemandSet_networkUtility_iff GN hx'_nn hb' hq).mpr
        ⟨hux'_pos, f', pi', hfit_pi', fun j ↦ by simpa [hone] using hpi'_le j,
          fun j hj ↦ by simpa [hone] using hpi'_eq j hj⟩, le_trans hx'_le_bar s.hx_le⟩
    · let s' : BudgetLoopState GN q b' x :=
        { xBar := x', fBar := f', piBar := pi', alpha := alpha' / δ', hx_nn := hx'_nn
          hx_le := le_trans hx'_le_bar s.hx_le, hfit := hfit_pi', hux_pos := hux'_pos
          halpha_gt := (one_lt_div hδ'_pos).mpr hδ'_lt, hpi_le := hpi'_le, hpi_eq := hpi'_eq }
      refine ⟨s', hx'_le_bar, ?_, fun t hrel_t hstr_t hcfg ↦ ?_⟩
      · rcases (budgetPullbackChoice_spec s').2 with heq_next | hlt_next
        · right; dsimp only [pot]; rw [heq_next]
          have hsub := pullbackReachSet_subset_scaled GN f' s.piBar x' (δ := δ')
          obtain ⟨e₀, _, he_eq⟩ := Finset.mem_image.mp <|
            (Finset.mem_insert.mp (vals.min'_mem _)).resolve_left hδ'_lt.ne
          change edgeBnd e₀ = δ' at he_eq; dsimp only [edgeBnd] at he_eq
          split_ifs at he_eq with hc1 hc2
          · rcases hc1 with ⟨hs_in, hd_out, hf_pos, hpi_pos⟩; rcases hsub hs_in with ⟨j, hj, hr⟩
            have hrg0 : GN.net.gain e₀ * pi' (GN.net.dst e₀) - pi' (GN.net.src e₀) = 0 := by
              simp only [pi', hs_in, hd_out, ↓reduceIte, ← he_eq]; field_simp [hpi_pos.ne']; ring
            exact card_filter_lt_of_subset hsub ⟨j, hj,
              .head ((auxStep_iff _ _ _ _ _).mpr (Or.inr ⟨e₀, rfl, rfl, hrg0, hf_pos⟩)) hr⟩ hd_out
          · rcases hc2 with ⟨hs_out, hd_in, hf_lt, hpi_pos⟩; rcases hsub hd_in with ⟨j, hj, hr⟩
            have hrg0 : GN.net.gain e₀ * pi' (GN.net.dst e₀) - pi' (GN.net.src e₀) = 0 := by
              simp only [pi', hs_out, hd_in, ↓reduceIte, ← he_eq]
              field_simp [(GN.net.gain_pos e₀).ne', hpi_pos.ne']; ring
            exact card_filter_lt_of_subset hsub ⟨j, hj,
              .head ((auxStep_iff _ _ _ _ _).mpr (Or.inl ⟨e₀, rfl, rfl, hrg0, hf_lt⟩)) hr⟩ hs_out
          · exact absurd he_eq.symm hδ'_lt.ne
        · exact Or.inl hlt_next
      · rcases isPullbackOptimal_iff.mp (budgetPullbackChoice_spec t).1 with
          ⟨hxt_nn, hxt_le, hfit_t, _, _⟩
        have hmin := hmin_s _ _ hxt_nn (le_trans hxt_le (le_trans hrel_t hx'_le_bar))
          (isFittingPair_of_potentialConfig_eq s.hfit hfit_t hcfg)
        rw [← hfit'.utility_eq, ← hfit_t.utility_eq] at hmin
        exact not_le_of_gt (lt_of_lt_of_le hstr_t (GN.utility_mono t.hx_nn hrel_t)) hmin
/-- Budget-decrease property for any generalized network utility function `u`. -/
theorem network_galeBudgetDec {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    (hgn : IsGeneralizedNetworkUtility u) {b b' : ℝ} (hb' : 0 < b') (hbb' : b' ≤ b) {q : M → ℝ}
    (hq : q ∈ galePriceDomain u) {x : M → ℝ} (hx : x ∈ galeDemandSet u q b) :
    ∃ x' ∈ galeDemandSet u q b', x' ≤ x := by
  have hdom_u := galePriceDomain_eq_nonnegOrthant_of_isGeneralizedNetworkUtility hgn
  rcases isGeneralizedNetworkUtility_iff.mp hgn with ⟨nV, nE, GN, _, _, heq⟩
  rw [galeDemandSet_congr_on_nonnegOrthant heq] at hx
  obtain ⟨x', hx', hle⟩ := GN.galeBudgetDec hb' hbb'
    (galePriceDomain_eq_nonnegOrthant_of_network GN ▸ hdom_u ▸ hq) hx
  exact ⟨x', (galeDemandSet_congr_on_nonnegOrthant heq q b').symm ▸ hx', hle⟩
end BudgetDecrease

/-! ### 2. Price-Decrease Property (`lem:price-dec`, Lemma D.8) -/
section PriceDecrease
private structure RerouteLoopState {M V E : Type*} [Fintype E] [DecidableEq V]
    (GN : GeneralizedNetwork M V E) (q' : M → ℝ) (k : M) (beta : ℝ) (x₀ : M → ℝ) where
  (xBar : M → ℝ) (fBar : E → ℝ) (piBar : V → ℝ) (hx_nn : xBar ∈ nonnegOrthant M)
  (hx_other : ∀ j, j ≠ k → xBar j ≤ x₀ j) (hfit : IsFittingPair GN xBar fBar piBar)
  (hutil_ge : GN.utility x₀ ≤ GN.utility xBar) (hpik_gt : beta * q' k < piBar (GN.supplyVertex k))
  hpi_le_other : ∀ j, j ≠ k → piBar (GN.supplyVertex j) ≤ beta * q' j
  hpi_eq_other : ∀ j, j ≠ k → 0 < xBar j → piBar (GN.supplyVertex j) = beta * q' j
private noncomputable def rerouteChoice {M V E : Type*} [Finite M] [Finite V] [Fintype E]
    [DecidableEq V] {GN : GeneralizedNetwork M V E} {q' : M → ℝ} {k : M} {beta : ℝ} {x₀ : M → ℝ}
    (s : RerouteLoopState GN q' k beta x₀) (hq'k : 0 ≤ beta * q' k) : (M → ℝ) × (E → ℝ) := by
  classical
  exact if IsRerouteOptimal GN s.xBar s.fBar s.piBar k s.xBar s.fBar then (s.xBar, s.fBar)
    else let h := exists_isRerouteOptimal GN s.hx_nn s.hfit (lt_of_le_of_lt hq'k s.hpik_gt)
      (h.choose, h.choose_spec.choose)
private lemma rerouteChoice_spec {M V E : Type*} [Finite M] [Finite V] [Fintype E]
    [DecidableEq V] {GN : GeneralizedNetwork M V E} {q' : M → ℝ} {k : M} {beta : ℝ} {x₀ : M → ℝ}
    (s : RerouteLoopState GN q' k beta x₀) (hq'k : 0 ≤ beta * q' k) :
    IsRerouteOptimal GN s.xBar s.fBar s.piBar k (rerouteChoice s hq'k).1
        (rerouteChoice s hq'k).2 ∧ (rerouteChoice s hq'k = (s.xBar, s.fBar) ∨
        s.xBar k < (rerouteChoice s hq'k).1 k) := by
  classical
  dsimp only [rerouteChoice]; split_ifs with hself; · exact ⟨hself, Or.inl rfl⟩
  have hopt := (exists_isRerouteOptimal GN s.hx_nn s.hfit
    (lt_of_le_of_lt hq'k s.hpik_gt)).choose_spec.choose_spec
  rcases isRerouteOptimal_iff.mp hopt with ⟨_, hxk, _, _, _, hmax⟩
  exact ⟨hopt, Or.inr (lt_of_le_of_ne hxk fun heq ↦ hself (isRerouteOptimal_iff.mpr
    ⟨s.hx_nn, le_rfl, fun _ _ ↦ le_rfl, s.hfit, le_rfl,
      fun x'' f'' hx'' hxk'' ho'' hf'' hs'' ↦ heq ▸ hmax x'' f'' hx'' hxk'' ho'' hf'' hs''⟩))⟩
private def rerouteReachSet {M V E : Type*} (GN : GeneralizedNetwork M V E) (f' : E → ℝ)
    (pi : V → ℝ) (k : M) : Set V := {v : V | AuxReachable GN f' pi (GN.supplyVertex k) v}
private lemma rerouteReachSet_subset_scaled {M V E : Type*} (GN : GeneralizedNetwork M V E)
    (f' : E → ℝ) (pi : V → ℝ) (k : M) {lam : ℝ} [DecidablePred (· ∈ rerouteReachSet GN f' pi k)] :
    let T := rerouteReachSet GN f' pi k
    T ⊆ rerouteReachSet GN f' (fun v ↦ if v ∈ T then lam * pi v else pi v) k := by
  intro T v hreach; change AuxReachable GN f' pi (GN.supplyVertex k) v at hreach
  rw [auxReachable_def] at hreach
  suffices v ∈ T ∧ v ∈ rerouteReachSet GN f' (fun v ↦ if v ∈ T then lam * pi v else pi v) k from
    this.2
  induction hreach with | refl => exact ⟨.refl, .refl⟩ | @tail u w hp hst ih =>
    exact ⟨.tail hp hst, .tail ih.2 (auxStep_scale_of_mem lam ih.1 (.tail hp hst) hst)⟩
private lemma galePriceDec_single {M V E : Type*} [Fintype M] [Finite V] [Fintype E]
    [DecidableEq V] (GN : GeneralizedNetwork M V E) {b : ℝ} (hb : 0 < b)
    {q q' : M → ℝ} (hq : q ∈ galePriceDomain GN.utility) (hq' : q' ∈ galePriceDomain GN.utility)
    {k : M} (hqk : q' k < q k) (hq_other : ∀ j, j ≠ k → q' j = q j)
    {x : M → ℝ} (hx : x ∈ galeDemandSet GN.utility q b) :
    ∃ x' ∈ galeDemandSet GN.utility q' b, ∀ j, j ≠ k → x' j ≤ x j := by
  classical
  cases nonempty_fintype V; have hx_nn : x ∈ nonnegOrthant M := (mem_galeDemandSet_iff.mp hx).1
  obtain ⟨hux_pos, f₀, pi₀, hfit₀, hpi₀_le, hpi₀_eq⟩ :=
    (mem_galeDemandSet_networkUtility_iff GN hx_nn hb hq).mp hx
  set beta : ℝ := GN.utility x / b; have hbeta_pos : 0 < beta := div_pos hux_pos hb
  have hbq'k_nn := mul_nonneg hbeta_pos.le ((mem_galePriceDomain_iff.mp hq').1 k)
  have hbeta_mul (p_vec : M → ℝ) (j : M) : (p_vec j / b) * GN.utility x = beta * p_vec j := by
    dsimp only [beta]; ring
  rcases le_or_gt (pi₀ (GN.supplyVertex k)) (beta * q' k) with hpik_le | hpik_gt
  · refine ⟨x, (mem_galeDemandSet_networkUtility_iff GN hx_nn hb hq').mpr
      ⟨hux_pos, f₀, pi₀, hfit₀,
        fun j ↦ by rw [hbeta_mul]; by_cases hjk : j = k <;>
          [exact hjk ▸ hpik_le; (rw [hq_other j hjk, ← hbeta_mul]; exact hpi₀_le j)],
        fun j hj ↦ by
          rw [hbeta_mul]; by_cases hjk : j = k
          · subst hjk; have heq := hpi₀_eq j hj; rw [hbeta_mul] at heq
            linarith [mul_lt_mul_of_pos_left hqk hbeta_pos]
          · rw [hq_other j hjk, ← hbeta_mul]; exact hpi₀_eq j hj⟩, fun _ _ ↦ le_rfl⟩
  · by_contra hno_sol
    let pot (s : RerouteLoopState GN q' k beta x) : ℕ :=
      (Finset.univ.filter (· ∈ rerouteReachSet GN (rerouteChoice s hbq'k_nn).2 s.piBar k)).card
    let s₀ : RerouteLoopState GN q' k beta x :=
      { xBar := x, fBar := f₀, piBar := pi₀, hx_nn := hx_nn, hx_other := fun _ _ ↦ le_rfl
        hfit := hfit₀, hutil_ge := le_rfl, hpik_gt := hpik_gt
        hpi_le_other := fun j hjk ↦ by rw [hq_other j hjk, ← hbeta_mul]; exact hpi₀_le j
        hpi_eq_other := fun j hjk hj ↦ by rw [hq_other j hjk, ← hbeta_mul]; exact hpi₀_eq j hj }
    let rel (a b : RerouteLoopState GN q' k beta x) : Prop := a.xBar k ≤ b.xBar k ∧
      (∀ j, j ≠ k → b.xBar j ≤ a.xBar j) ∧ GN.utility a.xBar ≤ GN.utility b.xBar
    refine no_step_of_pot_and_cfg s₀ pot (Fintype.card V)
      (fun s ↦ s.xBar k < (rerouteChoice s hbq'k_nn).1 k) (fun s ↦ potentialConfig GN s.piBar) rel
      (fun _ ↦ ⟨le_rfl, fun _ _ ↦ le_rfl, le_rfl⟩)
      (fun h₁ h₂ ↦ ⟨le_trans h₁.1 h₂.1, fun j hj ↦ le_trans (h₂.2.1 j hj) (h₁.2.1 j hj),
        le_trans h₁.2.2 h₂.2.2⟩) (fun _ ↦ Finset.card_filter_le _ _) fun s ↦ ?_
    have hpik_pos : 0 < s.piBar (GN.supplyVertex k) := lt_of_le_of_lt hbq'k_nn s.hpik_gt
    obtain ⟨hopt, _⟩ := rerouteChoice_spec s hbq'k_nn
    set x' := (rerouteChoice s hbq'k_nn).1; set f' := (rerouteChoice s hbq'k_nn).2
    rcases isRerouteOptimal_iff.mp hopt with
      ⟨hx'_nn, hxk_le, hx'_other_bar, hfit', hsink_ge, hmax⟩
    have hx'_other_x j (hjk : j ≠ k) := le_trans (hx'_other_bar j hjk) (s.hx_other j hjk)
    have hutil_s_le : GN.utility s.xBar ≤ GN.utility x' := by
      rw [s.hfit.utility_eq, hfit'.utility_eq]; exact hsink_ge
    have hutil_x_le : GN.utility x ≤ GN.utility x' := le_trans s.hutil_ge hutil_s_le
    have hux'_pos : 0 < GN.utility x' := lt_of_lt_of_le hux_pos hutil_x_le
    set T := rerouteReachSet GN f' s.piBar k; have hk_in_T : GN.supplyVertex k ∈ T := .refl
    set lamTarget : ℝ := (beta * q' k) / s.piBar (GN.supplyVertex k)
    have hlamT_nn : 0 ≤ lamTarget := div_nonneg hbq'k_nn hpik_pos.le
    let rEdgeBnd (e : E) : ℝ :=
      if GN.net.src e ∈ T ∧ GN.net.dst e ∉ T ∧ f' e < GN.net.cap e then
        (GN.net.gain e * s.piBar (GN.net.dst e)) / s.piBar (GN.net.src e)
      else if GN.net.src e ∉ T ∧ GN.net.dst e ∈ T ∧ 0 < f' e then
        s.piBar (GN.net.src e) / (GN.net.gain e * s.piBar (GN.net.dst e)) else 0
    let rVals : Finset ℝ := insert lamTarget (Finset.univ.image rEdgeBnd)
    set lam' : ℝ := rVals.max' (Finset.insert_nonempty _ _)
    have hlamT_le : lamTarget ≤ lam' := rVals.le_max' lamTarget (Finset.mem_insert_self _ _)
    have hrEdge_le (e : E) : rEdgeBnd e ≤ lam' :=
      rVals.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
    have hrBnd1 {e : E} (hs : GN.net.src e ∈ T) (hd : GN.net.dst e ∉ T)
        (hlt : f' e < GN.net.cap e) :=
      strict_reducedGain_of_not_auxStep_fwd hfit' hlt fun h ↦ hd (.tail hs h)
    have hrBnd2 {e : E} (hs : GN.net.src e ∉ T) (hd : GN.net.dst e ∈ T) (hpos : 0 < f' e) :=
      strict_reducedGain_of_not_auxStep_bwd hfit' hpos fun h ↦ hs (.tail hd h)
    have hlam'_lt : lam' < 1 := by
      rw [Finset.max'_lt_iff]; intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hri; · exact (div_lt_one hpik_pos).mpr s.hpik_gt
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hri; dsimp only [rEdgeBnd]; split_ifs with hc1 hc2
      · exact (div_lt_one (hrBnd1 hc1.1 hc1.2.1 hc1.2.2).1).mpr (hrBnd1 hc1.1 hc1.2.1 hc1.2.2).2
      · exact (div_lt_one (mul_pos (GN.net.gain_pos e) (hrBnd2 hc2.1 hc2.2.1 hc2.2.2).1)).mpr
          (hrBnd2 hc2.1 hc2.2.1 hc2.2.2).2
      · exact zero_lt_one
    let pi' : V → ℝ := fun v ↦ if v ∈ T then lam' * s.piBar v else s.piBar v
    have hfit_pi' : IsFittingPair GN x' f' pi' := isFittingPair_scale_on_set hfit' T
      (not_auxReachable_of_isRerouteOptimal hopt hpik_pos (Or.inl rfl))
      (le_trans hlamT_nn hlamT_le)
      (fun e hs hd hlt ↦ by
        have hb := hrEdge_le e; simp only [rEdgeBnd, hs, hd, hlt, not_false_eq_true, and_self,
          ↓reduceIte] at hb; exact (div_le_iff₀ (hrBnd1 hs hd hlt).1).mp hb)
      (fun e _ _ hlt ↦ by
        have hgp := mul_nonneg (GN.net.gain_pos e).le (hfit'.nonneg (GN.net.dst e))
        nlinarith [hfit'.reducedGain_nonpos hlt, hlam'_lt])
      (fun e _ _ hpos ↦ by
        nlinarith [hfit'.reducedGain_nonneg hpos, hfit'.nonneg (GN.net.src e), hlam'_lt])
      (fun e hs hd hpos ↦ by
        have hb := hrEdge_le e; simp only [rEdgeBnd, hs, hd, hpos, false_and, not_false_eq_true,
          and_self, ↓reduceIte] at hb
        linarith [(div_le_iff₀ (mul_pos (GN.net.gain_pos e) (hrBnd2 hs hd hpos).1)).mp hb])
    have hpi'_le_other (j : M) (hjk : j ≠ k) : pi' (GN.supplyVertex j) ≤ beta * q' j :=
      le_trans (by dsimp only [pi']; split_ifs <;>
        [nlinarith [s.hfit.nonneg (GN.supplyVertex j), hlam'_lt]; exact le_rfl])
        (s.hpi_le_other j hjk)
    have hpi'_eq_other (j : M) (hjk : j ≠ k) (hj : 0 < x' j) :
        pi' (GN.supplyVertex j) = beta * q' j := by
      have hnm := not_auxReachable_of_isRerouteOptimal hopt hpik_pos (Or.inr ⟨j, hjk, hj, rfl⟩)
      simp only [pi', show GN.supplyVertex j ∉ T from hnm, ↓reduceIte,
        s.hpi_eq_other j hjk (lt_of_lt_of_le hj (hx'_other_bar j hjk))]
    rcases eq_or_lt_of_le hlamT_le with hlam_eq | hlam_gt
    · exfalso; set bHat : ℝ := GN.utility x' / beta
      have hb_le_bHat : b ≤ bHat := by
        dsimp only [bHat, beta]; rw [div_div_eq_mul_div, le_div_iff₀ hux_pos]; nlinarith
      have hbHat_mul (j : M) : (q' j / bHat) * GN.utility x' = beta * q' j := by
        dsimp only [bHat]; field_simp [hbeta_pos.ne', hux'_pos.ne']
      have hpik'_eq : pi' (GN.supplyVertex k) = beta * q' k := by
        simp only [pi', hk_in_T, ↓reduceIte, ← hlam_eq, lamTarget]
        exact div_mul_cancel₀ _ hpik_pos.ne'
      obtain ⟨x'', hx''_dem, hx''_le⟩ := GN.galeBudgetDec hb hb_le_bHat hq' <|
        (mem_galeDemandSet_networkUtility_iff GN hx'_nn (lt_of_lt_of_le hb hb_le_bHat) hq').mpr
          ⟨hux'_pos, f', pi', hfit_pi', fun j ↦ by rw [hbHat_mul]; by_cases hjk : j = k <;>
            [exact hjk ▸ hpik'_eq.le; exact hpi'_le_other j hjk], fun j hj ↦ by
            rw [hbHat_mul]; by_cases hjk : j = k <;>
              [exact hjk ▸ hpik'_eq; exact hpi'_eq_other j hjk hj]⟩
      exact hno_sol ⟨x'', hx''_dem, fun j hjk ↦ le_trans (hx''_le j) (hx'_other_x j hjk)⟩
    · have hlam'_pos : 0 < lam' := lt_of_le_of_lt hlamT_nn hlam_gt
      have hpik'_gt : beta * q' k < pi' (GN.supplyVertex k) := by
        simp only [pi', hk_in_T, ↓reduceIte]; exact (div_lt_iff₀ hpik_pos).mp hlam_gt
      let s' : RerouteLoopState GN q' k beta x :=
        { xBar := x', fBar := f', piBar := pi', hx_nn := hx'_nn, hx_other := hx'_other_x
          hfit := hfit_pi', hutil_ge := hutil_x_le, hpik_gt := hpik'_gt
          hpi_le_other := hpi'_le_other, hpi_eq_other := hpi'_eq_other }
      refine ⟨s', ⟨hxk_le, hx'_other_bar, hutil_s_le⟩, ?_, ?_⟩
      · rcases (rerouteChoice_spec s' hbq'k_nn).2 with heq_next | hlt_next
        · right; dsimp only [pot]; rw [heq_next]
          have hsub := rerouteReachSet_subset_scaled GN f' s.piBar k (lam := lam')
          obtain ⟨e₀, _, he_eq⟩ := Finset.mem_image.mp <|
            (Finset.mem_insert.mp (rVals.max'_mem _)).resolve_left hlam_gt.ne'
          change rEdgeBnd e₀ = lam' at he_eq; dsimp only [rEdgeBnd] at he_eq
          split_ifs at he_eq with hc1 hc2
          · rcases hc1 with ⟨hs_in, hd_out, hf_lt⟩
            have hrg0 : GN.net.gain e₀ * pi' (GN.net.dst e₀) - pi' (GN.net.src e₀) = 0 := by
              simp only [pi', hs_in, hd_out, ↓reduceIte, ← he_eq]
              field_simp [(hrBnd1 hs_in hd_out hf_lt).1.ne']; ring
            exact card_filter_lt_of_subset hsub (.tail (hsub hs_in)
              ((auxStep_iff _ _ _ _ _).mpr (Or.inl ⟨e₀, rfl, rfl, hrg0, hf_lt⟩))) hd_out
          · rcases hc2 with ⟨hs_out, hd_in, hf_pos⟩
            have hrg0 : GN.net.gain e₀ * pi' (GN.net.dst e₀) - pi' (GN.net.src e₀) = 0 := by
              simp only [pi', hs_out, hd_in, ↓reduceIte, ← he_eq]
              field_simp [(GN.net.gain_pos e₀).ne', (hrBnd2 hs_out hd_in hf_pos).1.ne']; ring
            exact card_filter_lt_of_subset hsub (.tail (hsub hd_in)
              ((auxStep_iff _ _ _ _ _).mpr (Or.inr ⟨e₀, rfl, rfl, hrg0, hf_pos⟩))) hs_out
          · exact absurd he_eq hlam'_pos.ne
        · exact Or.inl hlt_next
      · rintro t ⟨ht_k, ht_oth, ht_u⟩ hstr_t hcfg
        rcases isRerouteOptimal_iff.mp (rerouteChoice_spec t hbq'k_nn).1 with
          ⟨hxt_nn, _, hxt_oth, hfit_t, hsink_t, _⟩
        have hsink_le : GeneralizedFlow.netFlow GN.net s.fBar GN.net.sink ≤
            GeneralizedFlow.netFlow GN.net (rerouteChoice t hbq'k_nn).2 GN.net.sink := by
          simpa only [← s.hfit.utility_eq, ← hfit_t.utility_eq] using le_trans hutil_s_le
            (le_trans ht_u (by rwa [t.hfit.utility_eq, hfit_t.utility_eq]))
        have hle_k := hmax _ _ hxt_nn (le_trans hxk_le (le_trans ht_k hstr_t.le))
          (fun j hj ↦ le_trans (hxt_oth j hj) (le_trans (ht_oth j hj) (hx'_other_bar j hj)))
          (isFittingPair_of_potentialConfig_eq s.hfit hfit_t hcfg) hsink_le
        exact not_le_of_gt (lt_of_le_of_lt ht_k hstr_t) hle_k
/-- Lowering prices `q' ≤ q` in `galePriceDomain GN.utility` admits a Gale demand bundle `x'`
whose demand on unchanged-price coordinates is bounded above by `x`. -/
theorem GeneralizedNetwork.galePriceDec {M V E : Type*} [Fintype M] [Finite V] [Fintype E]
    [DecidableEq V] (GN : GeneralizedNetwork M V E) {b : ℝ} (hb : 0 < b)
    {q q' : M → ℝ} (hq : q ∈ galePriceDomain GN.utility) (hq' : q' ∈ galePriceDomain GN.utility)
    (hqq' : q' ≤ q) {x : M → ℝ} (hx : x ∈ galeDemandSet GN.utility q b) :
    ∃ x' ∈ galeDemandSet GN.utility q' b, ∀ j, q' j = q j → x' j ≤ x j := by
  classical
  suffices ∀ n : ℕ, ∀ q : M → ℝ, q ∈ galePriceDomain GN.utility → q' ≤ q →
      (Finset.univ.filter fun j ↦ q' j < q j).card = n → ∀ x ∈ galeDemandSet GN.utility q b,
      ∃ x' ∈ galeDemandSet GN.utility q' b, ∀ j, q' j = q j → x' j ≤ x j from
    this _ q hq hqq' rfl x hx
  intro n; induction n with
  | zero => intro q _ hle hcard x hx
            have heq : q' = q := funext fun j ↦ le_antisymm (hle j) <| not_lt.mp fun hlt ↦
              Finset.notMem_empty j (Finset.card_eq_zero.mp hcard ▸
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
            exact ⟨x, heq ▸ hx, fun _ _ ↦ le_rfl⟩
  | succ m ih =>
    intro q hq_d hle hcard x hx
    obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos m)
    have hqk : q' k < q k := (Finset.mem_filter.mp hk_mem).2
    let qMid := Function.update q k (q' k)
    have hqMid_dom : qMid ∈ galePriceDomain GN.utility := by
      rw [galePriceDomain_eq_nonnegOrthant_of_network]; intro j; by_cases hjk : j = k <;>
        [exact hjk ▸ (by simpa [qMid] using (mem_galePriceDomain_iff.mp hq').1 k);
         simpa [qMid, hjk] using (mem_galePriceDomain_iff.mp hq_d).1 j]
    obtain ⟨xMid, hxMid_dem, hxMid_le⟩ := galePriceDec_single GN hb hq_d hqMid_dom
      (k := k) (by simpa [qMid] using hqk) (fun j hjk ↦ by simp [qMid, hjk]) hx
    have hq'_le_mid : q' ≤ qMid := fun j ↦ by
      by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [qMid, *, hle j]
    have hcard_mid : (Finset.univ.filter fun j ↦ q' j < qMid j).card = m := by
      have hfeq : (Finset.univ.filter fun j ↦ q' j < qMid j) =
          (Finset.univ.filter fun j ↦ q' j < q j).erase k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [qMid, *]
      rw [hfeq, Finset.card_erase_of_mem hk_mem, hcard, Nat.add_sub_cancel]
    obtain ⟨x', hx'_dem, hx'_le⟩ := ih qMid hqMid_dom hq'_le_mid hcard_mid xMid hxMid_dem
    exact ⟨x', hx'_dem, fun j hqj ↦ have hjk : j ≠ k := fun h ↦ hqk.ne (h ▸ hqj)
      le_trans (hx'_le j (by simp [qMid, hjk, hqj])) (hxMid_le j hjk)⟩
/-- Price-decrease property for any generalized network utility function `u`. -/
theorem network_galePriceDec {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    (hgn : IsGeneralizedNetworkUtility u) {b : ℝ} (hb : 0 < b) {q q' x : M → ℝ}
    (hq : q ∈ galePriceDomain u) (hq' : q' ∈ galePriceDomain u) (hqq' : q' ≤ q)
    (hx : x ∈ galeDemandSet u q b) :
    ∃ x' ∈ galeDemandSet u q' b, ∀ j, q' j = q j → x' j ≤ x j := by
  have hdom_u := galePriceDomain_eq_nonnegOrthant_of_isGeneralizedNetworkUtility hgn
  rcases isGeneralizedNetworkUtility_iff.mp hgn with ⟨nV, nE, GN, _, _, heq⟩
  rw [galeDemandSet_congr_on_nonnegOrthant heq] at hx
  obtain ⟨x', hx', hle⟩ := GN.galePriceDec hb
    (galePriceDomain_eq_nonnegOrthant_of_network GN ▸ hdom_u ▸ hq)
    (galePriceDomain_eq_nonnegOrthant_of_network GN ▸ hdom_u ▸ hq') hqq' hx
  exact ⟨x', (galeDemandSet_congr_on_nonnegOrthant heq q' b).symm ▸ hx', hle⟩
end PriceDecrease

/-! ### 3. Generalized Network Utilities are Gale-Substitutes (`thm:network-gale`, Theorem 1.5) -/
section NetworkGaleSubstitutes
/-- The utility function of any finite generalized network is Gale-substitutes. -/
theorem GeneralizedNetwork.isGaleSubstitutes {M V E : Type*} [Fintype M] [Finite V] [Fintype E]
    [DecidableEq V] (GN : GeneralizedNetwork M V E) : IsGaleSubstitutes GN.utility :=
  isGaleSubstitutes_iff.mpr ⟨fun _ hb _ hq _ hq' hqq' _ hy ↦ GN.galePriceDec hb hq hq' hqq' hy,
    fun _ _ hb' hbb' _ hq _ hy ↦ GN.galeBudgetDec hb' hbb' hq hy⟩
/-- Every generalized network utility function is Gale-substitutes. -/
theorem isGaleSubstitutes_of_isGeneralizedNetworkUtility {M : Type*} [Fintype M]
    {u : (M → ℝ) → ℝ} (hgn : IsGeneralizedNetworkUtility u) : IsGaleSubstitutes u :=
  isGaleSubstitutes_iff.mpr ⟨fun _ hb _ hq _ hq' hqq' _ ↦ network_galePriceDec hgn hb hq hq' hqq',
    fun _ _ hb' hbb' _ hq _ ↦ network_galeBudgetDec hgn hb' hbb' hq⟩
end NetworkGaleSubstitutes

/-! ### 4. Thrifty Competitive Equilibria (`thm::satiate-gale`, Theorem 1.6) -/
section ThriftyNetworkBound
private lemma exists_dual_multiplier_of_thrifty_satiated {M : Type*} [Fintype M] {nV nE : ℕ}
    (GN : GeneralizedNetwork M (Fin nV) (Fin nE)) {p x : M → ℝ} (hx_nn : x ∈ nonnegOrthant M)
    (hthrifty_global : ∀ z ∈ nonnegOrthant M, GN.utility x ≤ GN.utility z → p ⬝ᵥ x ≤ p ⬝ᵥ z) :
    ∃ μ : ℝ, 0 ≤ μ ∧
      ∀ z ∈ nonnegOrthant M, p ⬝ᵥ x - p ⬝ᵥ z ≤ μ * (GN.utility x - GN.utility z) := by
  classical
  let V := Fin nV; let E := Fin nE; let Col := M ⊕ E; let Row := Unit ⊕ M ⊕ V ⊕ E ⊕ Col
  let flowC (v : V) (e : E) : ℝ :=
    (if GN.net.dst e = v then GN.net.gain e else 0) - (if GN.net.src e = v then 1 else 0)
  have hflowC (v : V) (f' : E → ℝ) :
      (∑ e : E, flowC v e * f' e) = GeneralizedFlow.netFlow GN.net f' v := by
    simp only [flowC, sub_mul, Finset.sum_sub_distrib, GeneralizedFlow.netFlow_def]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  let A : Matrix Row Col ℝ := Matrix.of fun r col ↦ match r with
    | .inl () => match col with | .inl _ => 0 | .inr e => -flowC GN.net.sink e
    | .inr (.inl j') => match col with
        | .inl j => if j' = j then -1 else 0 | .inr e => -flowC (GN.supplyVertex j') e
    | .inr (.inr (.inl v)) => if v ∉ GN.supplySet ∧ v ≠ GN.net.sink then
        match col with | .inl _ => 0 | .inr e => -flowC v e else 0
    | .inr (.inr (.inr (.inl e'))) =>
      match col with | .inl _ => 0 | .inr e => if e' = e then 1 else 0
    | .inr (.inr (.inr (.inr c'))) => if c' = col then -1 else 0
  let rhs (r : Row) : ℝ := match r with
    | .inl () => -GN.utility x | .inr (.inr (.inr (.inl e))) => GN.net.cap e | _ => 0
  have hmul0 (z : M → ℝ) (f' : E → ℝ) :
      (A *ᵥ Sum.elim z f') (.inl ()) = -GeneralizedFlow.netFlow GN.net f' GN.net.sink := by
    dsimp only [Matrix.mulVec, dotProduct]; rw [Fintype.sum_sum_type]; simp [A, hflowC]
  have hfeas_iff (z : M → ℝ) (f' : E → ℝ) : (∀ r ≠ .inl (), (A *ᵥ Sum.elim z f') r ≤ rhs r) ↔
      z ∈ nonnegOrthant M ∧ GN.IsFeasible z f' := by
    let w : Col → ℝ := Sum.elim z f'
    have hM (j : M) : (A *ᵥ w) (.inr (.inl j)) =
        -z j - GeneralizedFlow.netFlow GN.net f' (GN.supplyVertex j) := by
      dsimp only [A, w, Matrix.mulVec, dotProduct, Matrix.of_apply]; rw [Fintype.sum_sum_type]
      simp [hflowC, sub_eq_add_neg]
    have hV (v : V) : (A *ᵥ w) (.inr (.inr (.inl v))) = if v ∉ GN.supplySet ∧ v ≠ GN.net.sink
        then -GeneralizedFlow.netFlow GN.net f' v else 0 := by
      by_cases hv : v ∉ GN.supplySet ∧ v ≠ GN.net.sink
      · dsimp only [A, w, Matrix.mulVec, dotProduct, Matrix.of_apply]; rw [Fintype.sum_sum_type]
        simp [hv, hflowC]
      · simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, hv, ↓reduceIte, zero_mul,
          Finset.sum_const_zero]
    have hE (e : E) : (A *ᵥ w) (.inr (.inr (.inr (.inl e)))) = f' e := by
      dsimp only [Matrix.mulVec, dotProduct]; rw [Fintype.sum_sum_type]; simp [A, w]
    have hC (c : Col) : (A *ᵥ w) (.inr (.inr (.inr (.inr c)))) = -w c := by
      dsimp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply]; simp
    refine ⟨fun hr ↦ ⟨fun j ↦ ?_, (GN.isFeasible_iff z f').mpr ⟨fun e ↦ ⟨?_, ?_⟩,
      fun j ↦ ?_, fun v hvS hvt ↦ ?_⟩⟩, fun ⟨hz, hf'⟩ r hr ↦ ?_⟩
    · simpa [hC, w, rhs] using hr (.inr (.inr (.inr (.inr (.inl j))))) (by simp)
    · simpa [hC, w, rhs] using hr (.inr (.inr (.inr (.inr (.inr e))))) (by simp)
    · have h := hr (.inr (.inr (.inr (.inl e)))) (by simp); rwa [hE] at h
    · have h := hr (.inr (.inl j)) (by simp); rw [hM] at h; simp only [rhs] at h; linarith
    · have h := hr (.inr (.inr (.inl v))) (by simp); rw [hV] at h; simpa [hvS, hvt, rhs] using h
    · rcases r with ⟨⟩ | j | v | e | (j | e)
      · exact absurd rfl hr
      · rw [hM]; simp only [rhs]; linarith [hf'.supply_le_netFlow j]
      · rw [hV]; simp only [rhs]
        split_ifs with hv <;> [linarith [hf'.zero_le_netFlow hv.1 hv.2]; rfl]
      · rw [hE]; exact hf'.le_cap e
      · rw [hC]; simpa [w, rhs] using hz j
      · rw [hC]; simpa [w, rhs] using hf'.nonneg e
  obtain ⟨f₀, hf₀, hval₀⟩ := GN.exists_optimalFlow hx_nn
  have hne : ∃ w : Col → ℝ, A *ᵥ w ≤ rhs := ⟨Sum.elim x f₀, fun r ↦ by
    by_cases hr : r = .inl () <;> [subst hr; exact (hfeas_iff x f₀).mpr ⟨hx_nn, hf₀⟩ r hr]
    rw [hmul0, hval₀]⟩
  have hopt_lp : ∀ w : Col → ℝ, A *ᵥ w ≤ rhs → Sum.elim (-p) 0 ⬝ᵥ w ≤ -(p ⬝ᵥ x) := fun w hw ↦ by
    let z (j : M) := w (.inl j); let f' (e : E) := w (.inr e)
    have hw_eq : w = Sum.elim z f' := by ext col; rcases col with _ | _ <;> rfl
    rw [hw_eq] at hw ⊢; obtain ⟨hz_nn, hf'_feas⟩ := (hfeas_iff z f').mp fun r _ ↦ hw r
    have h0 := hw (.inl ()); rw [hmul0] at h0; simp only [rhs, neg_le_neg_iff] at h0
    have hp_le := hthrifty_global z hz_nn (le_trans h0 (GN.netFlow_sink_le_utility hf'_feas))
    have hdot : Sum.elim (-p) (0 : E → ℝ) ⬝ᵥ Sum.elim z f' = -(p ⬝ᵥ z) := by
      dsimp only [dotProduct]; rw [Fintype.sum_sum_type]; simp
    rw [hdot]; linarith
  obtain ⟨y, hy_nn, hAy, hy_rhs⟩ :=
    (Matrix.farkas_affine hne (Sum.elim (-p) 0) (-(p ⬝ᵥ x))).mp hopt_lp
  refine ⟨y (.inl ()), hy_nn (.inl ()), fun z hz_nn ↦ ?_⟩
  obtain ⟨f', hf', hval'⟩ := GN.exists_optimalFlow hz_nn; let w' : Col → ℝ := Sum.elim z f'
  have hlhs : y ⬝ᵥ (A *ᵥ w') = -(p ⬝ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAy]
    dsimp only [w', dotProduct]; rw [Fintype.sum_sum_type]; simp
  have hs1 :=
    (Finset.add_sum_erase _ (fun r ↦ y r * (A *ᵥ w') r) (Finset.mem_univ (.inl ()))).symm
  have hs2 := (Finset.add_sum_erase _ (fun r ↦ y r * rhs r) (Finset.mem_univ (.inl ()))).symm
  have her := Finset.sum_le_sum fun r (hr : r ∈ Finset.univ.erase (.inl ())) ↦
    mul_le_mul_of_nonneg_left ((hfeas_iff z f').mpr ⟨hz_nn, hf'⟩ r (Finset.mem_erase.mp hr).1)
      (hy_nn r)
  have hrow0 : y (.inl ()) * (A *ᵥ w') (.inl ()) =
      y (.inl ()) * rhs (.inl ()) + y (.inl ()) * (GN.utility x - GN.utility z) := by
    rw [hmul0, hval']; simp only [rhs]; ring
  rw [dotProduct, hs1, hrow0] at hlhs; rw [dotProduct, hs2] at hy_rhs; linarith
/-- Every expenditure-minimizing bundle `x ∈ demandSet u p b` for a generalized network utility
function `u` dominates some Gale demand bundle `y ∈ galeDemandSet u p b`. -/
theorem exists_mem_galeDemandSet_le_of_thrifty {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    (hgn : IsGeneralizedNetworkUtility u) {p : M → ℝ} {b : ℝ} {x : M → ℝ}
    (hp : p ∈ nonnegOrthant M) (hb : 0 < b) (hx : x ∈ demandSet u p b)
    (hthrifty : ∀ z ∈ demandSet u p b, p ⬝ᵥ x ≤ p ⬝ᵥ z) :
    p ∈ galePriceDomain u ∧ ∃ y ∈ galeDemandSet u p b, y ≤ x := by
  have hu := isUtilityFun_of_isGeneralizedNetworkUtility hgn
  have hp_dom := (galePriceDomain_eq_nonnegOrthant_of_isGeneralizedNetworkUtility hgn).symm ▸ hp
  obtain ⟨hux, lam, hlam_nn, hpx_eq, hg⟩ :=
    exists_kkt_orthantSupergrad_of_mem_demandSet (hu := hu) hp hb hx
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
  · refine ⟨hp_dom, ?_⟩; rcases mem_demandSet_iff.mp hx with ⟨hx_nn, hx_b, _⟩
    have hglobal_max : ∀ z ∈ nonnegOrthant M, u z ≤ u x := fun z hz_nn ↦ by
      simpa [dotProduct] using (mem_orthantSupergrad_iff.mp hg).2 z hz_nn
    have hthrifty_global : ∀ z ∈ nonnegOrthant M, u x ≤ u z → p ⬝ᵥ x ≤ p ⬝ᵥ z := fun z hz huz ↦
      (le_or_gt (p ⬝ᵥ z) b).elim (fun hpz ↦ hthrifty z (mem_demandSet_iff.mpr
        ⟨hz, hpz, fun y hy _ ↦ le_trans (hglobal_max y hy) huz⟩)) (fun hpz ↦ le_trans hx_b hpz.le)
    rcases isGeneralizedNetworkUtility_iff.mp hgn with ⟨nV, nE, GN, _, _, heq⟩
    obtain ⟨μ, hμ_nn, hμ_bound⟩ := exists_dual_multiplier_of_thrifty_satiated GN hx_nn
      fun z hz_nn huz ↦ hthrifty_global z hz_nn (by rwa [heq x hx_nn, heq z hz_nn])
    have hμ_u (z) (hz : z ∈ nonnegOrthant M) : p ⬝ᵥ x - p ⬝ᵥ z ≤ μ * (u x - u z) := by
      rw [heq x hx_nn, heq z hz]; exact hμ_bound z hz
    rcases eq_or_lt_of_le hμ_nn with rfl | hμ_pos
    · have hpx0 : p ⬝ᵥ x = 0 := le_antisymm
        (by simpa [dotProduct_zero] using hμ_u 0 (zero_mem_nonnegOrthant M))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hx_nn j))
      refine ⟨x, mem_galeDemandSet_iff.mpr ⟨hx_nn, hux, fun z hz_nn huz ↦ ?_⟩, le_rfl⟩
      have hpz_nn : 0 ≤ p ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hz_nn j)
      have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log huz (hglobal_max z hz_nn)) hb.le
      rw [galeObj_def, galeObj_def, hpx0]; linarith
    · rcases le_or_gt b (μ * u x) with hb_le | hb_gt
      · have hsuper : (μ⁻¹ • p) ∈ orthantSupergrad u x :=
          mem_orthantSupergrad_iff.mpr ⟨hx_nn, fun z hz_nn ↦ by
            have h1 := (div_le_iff₀' hμ_pos).mpr (hμ_u z hz_nn)
            rw [div_eq_inv_mul] at h1; rw [smul_dotProduct, dotProduct_sub, smul_eq_mul]
            have h2 : μ⁻¹ * (p ⬝ᵥ z - p ⬝ᵥ x) = -(μ⁻¹ * (p ⬝ᵥ x - p ⬝ᵥ z)) := by ring
            linarith⟩
        have hkkt_eq (j : M) : (μ⁻¹ • p) j = p j * (u x / (μ * u x)) := by
          simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hμ_pos.ne', hux.ne']
        exact network_galeBudgetDec hgn hb hb_le hp_dom <|
          (mem_galeDemandSet_iff_exists_orthantSupergrad (hu := hu) (mul_pos hμ_pos hux) hp_dom
            hx_nn).mpr ⟨hux, μ⁻¹ • p, hsuper, fun j ↦ (hkkt_eq j).le, fun j _ ↦ hkkt_eq j⟩
      · refine ⟨x, mem_galeDemandSet_iff.mpr ⟨hx_nn, hux, fun z hz_nn huz ↦ ?_⟩, le_rfl⟩
        rcases eq_or_lt_of_le (hglobal_max z hz_nn) with huz_eq | huz_lt
        · rw [galeObj_def, galeObj_def, huz_eq]; linarith [hthrifty_global z hz_nn huz_eq.symm.le]
        · have h1 : p ⬝ᵥ x - p ⬝ᵥ z < (b / u x) * (u x - u z) := lt_of_le_of_lt (hμ_u z hz_nn)
            (mul_lt_mul_of_pos_right ((lt_div_iff₀ hux).mpr hb_gt) (sub_pos.mpr huz_lt))
          have hlog_div : Real.log (u z) - Real.log (u x) ≤ u z / u x - 1 := by
            rw [← Real.log_div huz.ne' hux.ne']
            exact Real.log_le_sub_one_of_pos (div_pos huz hux)
          have hrhs : (b / u x) * (u x - u z) = -(b * (u z / u x - 1)) := by
            field_simp [hux.ne']; ring
          rw [galeObj_def, galeObj_def]; linarith [mul_le_mul_of_nonneg_left hlog_div hb.le]
  · exact exists_mem_galeDemandSet_le_of_isGaleSubstitutes_of_pos_kkt (hu := hu)
      (isGaleSubstitutes_of_isGeneralizedNetworkUtility hgn) hp hb hlam_pos hux
      (hpx_eq hlam_pos) hg
/-- Every maximum Nash welfare allocation provides every agent at least half of their utility in
any thrifty competitive equilibrium of a Fisher market with generalized network utilities. -/
theorem utility_ge_half_thrifty_ce_of_networkUtility {A M : Type*} [Fintype A] [Fintype M]
    {FM : FisherMarket A M} (hgn : ∀ i, IsGeneralizedNetworkUtility (FM.u i)) {x y : A → M → ℝ}
    {p : M → ℝ} (htce : FM.IsThriftyCompetitiveEquilibrium x p) (hy : FM.IsMaxNashWelfare y) :
    ∀ i, (1 / 2 : ℝ) * FM.u i (x i) ≤ FM.u i (y i) := by
  rcases isThriftyCompetitiveEquilibrium_iff.mp htce with ⟨hce, hthrifty⟩
  have hdom (i : A) := exists_mem_galeDemandSet_le_of_thrifty
    (hgn i) hce.1 (FM.b_pos i) (hce.2.1 i) (hthrifty i)
  exact utility_ge_half_ce_of_exists_isGalePrice_le hce hy <|
    exists_isGalePrice_le_of_mem_galeDemandSet
      (fun i ↦ isGaleSubstitutes_of_isGeneralizedNetworkUtility (hgn i))
      hce (fun i ↦ (hdom i).1) (fun i ↦ (hdom i).2)
end ThriftyNetworkBound

end Papers.arxiv_2402_09994
