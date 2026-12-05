module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Kwan Deok Bae, Do Sang
   Kim, "Optimality conditions at infinity for nonsmooth minimax programming", arXiv:2405.09869,
   https://arxiv.org/abs/2405.09869. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09869.InfinityCalculusPaper

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 2.2–2.3 Optimality Conditions and Maximum Rule at Infinity for `arXiv:2405.09869`

Formalizes the Fermat rule at infinity (`theo56`), the abstract sufficient condition for
nonemptiness and compactness of the global solution set (`abstract-sufficient-theorem`), and
the limiting/singular subdifferential rule at infinity for finite maxima of functions that are
Lipschitz at infinity (`max-rule-theorem`) from Nguyen Van Tuyen, Kwan Deok Bae, and Do Sang Kim,
*"Optimality conditions at infinity for nonsmooth minimax programming"* (`arXiv:2405.09869`).

## Main declarations

- `Papers.arxiv_2405_09869.thm56_fermatRuleAtInfinity` (`theo56`).
- `Papers.arxiv_2405_09869.abstractSufficientCondition` (`abstract-sufficient-theorem`).
- `Papers.arxiv_2405_09869.maxRuleAtInfinity` (`max-rule-theorem`).

## Source correspondence

- `main.tex:295-337`: `thm56_fermatRuleAtInfinity`.
- `main.tex:340-354`: `abstractSufficientCondition`.
- `main.tex:357-370`: `maxRuleAtInfinity`.

## Formalization Notes

None in this module.
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2405_09869

section OptimalityAtInfinity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma lsc_add_ereal {α : Type*} [TopologicalSpace α] {f g : α → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ z, g z ≠ ⊥) :
    LowerSemicontinuous (fun z ↦ f z + g z) := by
  intro x a ha
  cases a with
  | bot =>
    exact Eventually.of_forall fun z ↦
      bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨hf_bot z, hg_bot z⟩)
  | top => exact absurd ha not_top_lt
  | coe r =>
    cases hfx : f x with
    | bot => exact absurd hfx (hf_bot x)
    | top =>
      cases hgx : g x with
      | bot => exact absurd hgx (hg_bot x)
      | top =>
        have hf' := hf x (((r / 2 + 1 : ℝ) : EReal))
          (show ((r / 2 + 1 : ℝ) : EReal) < f x by rw [hfx]; exact EReal.coe_lt_top _)
        have hg' := hg x (((r / 2 + 1 : ℝ) : EReal))
          (show ((r / 2 + 1 : ℝ) : EReal) < g x by rw [hgx]; exact EReal.coe_lt_top _)
        filter_upwards [hf', hg'] with z hfz hgz
        have hsum : ((r : ℝ) : EReal) < ((r / 2 + 1 + (r / 2 + 1) : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.2 (by linarith)
        exact hsum.trans (EReal.add_lt_add hfz hgz)
      | coe gx =>
        have hf' := hf x (((r - gx + 1 : ℝ) : EReal))
          (show ((r - gx + 1 : ℝ) : EReal) < f x by rw [hfx]; exact EReal.coe_lt_top _)
        have hg' := hg x (((gx - 1 / 2 : ℝ) : EReal))
          (show ((gx - 1 / 2 : ℝ) : EReal) < g x by rw [hgx, EReal.coe_lt_coe_iff]; linarith)
        filter_upwards [hf', hg'] with z hfz hgz
        have hsum : ((r : ℝ) : EReal) < (((r - gx + 1) + (gx - 1 / 2) : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.2 (by linarith)
        exact hsum.trans (EReal.add_lt_add hfz hgz)
    | coe fx =>
      cases hgx : g x with
      | bot => exact absurd hgx (hg_bot x)
      | top =>
        have hf' := hf x (((fx - 1 / 2 : ℝ) : EReal))
          (show ((fx - 1 / 2 : ℝ) : EReal) < f x by rw [hfx, EReal.coe_lt_coe_iff]; linarith)
        have hg' := hg x (((r - fx + 1 : ℝ) : EReal))
          (show ((r - fx + 1 : ℝ) : EReal) < g x by rw [hgx]; exact EReal.coe_lt_top _)
        filter_upwards [hf', hg'] with z hfz hgz
        have hsum : ((r : ℝ) : EReal) < (((fx - 1 / 2) + (r - fx + 1) : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.2 (by linarith)
        exact hsum.trans (EReal.add_lt_add hfz hgz)
      | coe gx =>
        have ha' : (r : EReal) < f x + g x := ha
        rw [hfx, hgx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha'
        let δ : ℝ := (fx + gx - r) / 3
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have hf' := hf x (((fx - δ : ℝ) : EReal))
          (show ((fx - δ : ℝ) : EReal) < f x by rw [hfx, EReal.coe_lt_coe_iff]; linarith)
        have hg' := hg x (((gx - δ : ℝ) : EReal))
          (show ((gx - δ : ℝ) : EReal) < g x by rw [hgx, EReal.coe_lt_coe_iff]; linarith)
        filter_upwards [hf', hg'] with z hfz hgz
        have hsum : ((r : ℝ) : EReal) < (((fx - δ) + (gx - δ) : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.2 (by dsimp [δ]; linarith)
        exact hsum.trans (EReal.add_lt_add hfz hgz)

private lemma mem_finset_sum_set_iff {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (S : ι → Set M) (x : M) :
    x ∈ ∑ i ∈ s, S i ↔ ∃ a : ι → M, (∀ i ∈ s, a i ∈ S i) ∧ ∑ i ∈ s, a i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, exists_const]
    exact eq_comm
  | @insert b t hb ih =>
    rw [Finset.sum_insert hb, Set.mem_add]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (ih v).1 hv
      refine ⟨fun i ↦ if i = b then u else a i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hit
        · simpa using hu
        · have hne : i ≠ b := fun h ↦ hb (h ▸ hit)
          simpa [hne] using ha i hit
      · rw [Finset.sum_insert hb]
        simp only [↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun i hit ↦ by
          have hne : i ≠ b := fun h ↦ hb (h ▸ hit)
          simp [hne]
    · rintro ⟨a, ha, rfl⟩
      rw [Finset.sum_insert hb]
      exact ⟨a b, ha b (Finset.mem_insert_self b t), ∑ i ∈ t, a i,
        (ih _).2 ⟨a, fun i hit ↦ ha i (Finset.mem_insert_of_mem hit), rfl⟩, rfl⟩

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma iInf_add_charIndicator_eq {f : H → EReal} (hbot : ∀ z, f z ≠ ⊥) (Ω : Set H) :
    (⨅ z : H, f z + VariationalAnalysis.charIndicator Ω z) = ⨅ y ∈ Ω, f y := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun y hy ↦ ?_
    calc ⨅ z : H, f z + VariationalAnalysis.charIndicator Ω z
        ≤ f y + VariationalAnalysis.charIndicator Ω y := iInf_le _ y
      _ = f y := by simp [hy]
  · refine le_iInf fun z ↦ ?_
    by_cases hz : z ∈ Ω
    · simp only [hz, VariationalAnalysis.charIndicator_of_mem, add_zero]
      exact iInf₂_le z hz
    · rw [VariationalAnalysis.charIndicator_of_notMem hz, EReal.add_top_of_ne_bot (hbot z)]
      exact le_top

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma tendsto_finset_sum' {ι M α : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert b t hb ih =>
    simpa [Finset.sum_insert hb] using
      (hf b (Finset.mem_insert_self b t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [InnerProductSpace ℝ H] in
private lemma isLocallyLipschitzAt_const_mul (c : ℝ) {f : H → ℝ} {xBar : H}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f xBar) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ c * f z) xBar := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, U, hU, fun y hy z hz ↦ ?_⟩
  calc |c * f y - c * f z| = |c| * |f y - f z| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * (K * ‖y - z‖) := mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)
    _ = (|c| * K) * ‖y - z‖ := by ring

/-- **Fermat rule at infinity** (`theo56`, `main.tex:295-337`): if `f : H → EReal` is lower
semicontinuous (taking values in `ℝ ∪ {+∞}`), `Ω` is closed, `dom f ∩ Ω` is unbounded,
`∂^∞ f(∞) ∩ (-N_Ω(∞)) ⊆ {0}` (equivalently `= {0}`), `f` is bounded below on `Ω` with finite
infimum `f_* = ⨅ y ∈ Ω, f y`, and there exists a minimizing sequence `x k ∈ Ω` with `‖x k‖ → ∞`
and `f (x k) → f_*`, then `0 ∈ ∂f(∞) + N_Ω(∞)`. -/
theorem thm56_fermatRuleAtInfinity [FiniteDimensional ℝ H]
    {f : H → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ z, f z ≠ ⊥)
    {Ω : Set H} (hΩ_cl : IsClosed Ω)
    (hdom : ¬ Bornology.IsBounded {x ∈ Ω | f x ≠ ⊤})
    (hcq : VariationalAnalysis.horizonSubdiffAtInfinity f ∩
      (-VariationalAnalysis.normalConeAtInfinity Ω) ⊆ {0})
    (hbdd : ∃ m : ℝ, ∀ x ∈ Ω, (m : EReal) ≤ f x)
    {x : ℕ → H} (hx_mem : ∀ k, x k ∈ Ω)
    (hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop)
    (hfx_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (⨅ y ∈ Ω, f y))) :
    (0 : H) ∈ VariationalAnalysis.limitingSubdiffAtInfinity f +
      VariationalAnalysis.normalConeAtInfinity Ω := by
  have hdom_ne : ({x ∈ Ω | f x ≠ ⊤}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hdom (hemp ▸ Bornology.isBounded_empty)
  obtain ⟨x₀, hx₀Ω, hx₀_top⟩ := hdom_ne
  obtain ⟨m, hm⟩ := hbdd
  let φ : H → EReal := fun z ↦ f z + VariationalAnalysis.charIndicator Ω z
  have hφ_lsc : LowerSemicontinuous φ :=
    lsc_add_ereal hf (VariationalAnalysis.isClosed_lowerSemicontinuous_charIndicator hΩ_cl)
      hbot (VariationalAnalysis.charIndicator_ne_bot Ω)
  have hφ_bot : ∀ z, φ z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.2 ⟨hbot z, VariationalAnalysis.charIndicator_ne_bot Ω z⟩
  have hφ_proper : ∃ z, φ z ≠ ⊤ := ⟨x₀, by simp [φ, hx₀Ω, hx₀_top]⟩
  have hφ_bdd : ∀ z, (m : EReal) ≤ φ z := fun z ↦ by
    dsimp [φ]
    by_cases hz : z ∈ Ω
    · simp only [hz, VariationalAnalysis.charIndicator_of_mem, add_zero]; exact hm z hz
    · rw [VariationalAnalysis.charIndicator_of_notMem hz, EReal.add_top_of_ne_bot (hbot z)]
      exact le_top
  let infE : EReal := ⨅ z : H, φ z
  have hinfE_eq : infE = ⨅ y ∈ Ω, f y := iInf_add_charIndicator_eq hbot Ω
  have hinfE_bot : infE ≠ ⊥ := ne_of_gt <| (EReal.bot_lt_coe m).trans_le (le_iInf hφ_bdd)
  have hinfE_top : infE ≠ ⊤ :=
    ne_of_lt <| (iInf_le φ x₀).trans_lt (lt_top_iff_ne_top.2 (by simp [φ, hx₀Ω, hx₀_top]))
  let fStar : ℝ := infE.toReal
  have hfStar_coe : (fStar : EReal) = infE := EReal.coe_toReal hinfE_top hinfE_bot
  have hlim_coe : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (fStar : EReal)) := by
    rwa [hfStar_coe, hinfE_eq]
  have hlt1 : (fStar : EReal) < ((fStar + 1 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.2 (lt_add_one fStar)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim_coe).2 _ hlt1)
  let x' : ℕ → H := fun k ↦ x (N₀ + k)
  have hx'_top : ∀ k, f (x' k) ≠ ⊤ := fun k ↦
    ne_top_of_lt ((hN₀ (N₀ + k) (Nat.le_add_right _ _)).trans (EReal.coe_lt_top _))
  let ε : ℕ → ℝ := fun k ↦ (f (x' k)).toReal - fStar + (1 : ℝ) / ((k : ℝ) + 1)
  have hinf_le_x' : ∀ k, (fStar : EReal) ≤ f (x' k) := fun k ↦ by
    rw [hfStar_coe, hinfE_eq]
    exact iInf₂_le (x' k) (hx_mem (N₀ + k))
  have hle_toReal : ∀ k, fStar ≤ (f (x' k)).toReal := fun k ↦ by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hx'_top k) (hbot (x' k))]
    exact hinf_le_x' k
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by
    have h1 : 0 ≤ (f (x' k)).toReal - fStar := sub_nonneg.2 (hle_toReal k)
    have h2 : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    dsimp [ε]
    linarith
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hlt_d : (fStar : EReal) < ((fStar + δ / 2 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((tendsto_order.1 hlim_coe).2 _ hlt_d)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (half_pos hδ)))
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos k)]
    have hf_lt : f (x' k) < ((fStar + δ / 2 : ℝ) : EReal) :=
      hN₁ (N₀ + k) (by have := le_max_left N₁ N₂; omega)
    have htoReal_lt : (f (x' k)).toReal < fStar + δ / 2 := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (hx'_top k) (hbot (x' k))]
      exact hf_lt
    have hinv_lt : (1 : ℝ) / ((k : ℝ) + 1) < δ / 2 :=
      hN₂ k (le_trans (le_max_right N₁ N₂) hk)
    dsimp [ε]
    linarith
  let lam : ℕ → ℝ := fun k ↦ Real.sqrt (ε k)
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ Real.sqrt_pos.2 (hε_pos k)
  have hlam_lim : Tendsto lam atTop (𝓝 0) := by
    simpa [lam, Real.sqrt_zero] using hε_lim.sqrt
  have hek : ∀ k : ℕ, ∃ y : H, φ y ≤ φ (x' k) ∧ ‖y - x' k‖ ≤ lam k ∧
      ∀ z : H, φ y ≤ φ z + (((ε k / lam k) * ‖z - y‖ : ℝ) : EReal) := fun k ↦ by
    refine lemma26_ekeland hφ_lsc hφ_bot hφ_proper hφ_bdd (hε_pos k) (hlam_pos k) ?_
    have hφx : φ (x' k) = ((f (x' k)).toReal : EReal) := by
      dsimp [φ]
      rw [VariationalAnalysis.charIndicator_of_mem (hx_mem (N₀ + k)), add_zero,
        EReal.coe_toReal (hx'_top k) (hbot (x' k))]
    rw [hφx, EReal.coe_le_coe_iff]
    change (f (x' k)).toReal ≤ fStar + ((f (x' k)).toReal - fStar + (1 : ℝ) / ((k : ℝ) + 1))
    linarith [(by positivity : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1))]
  choose y hy_le hy_dist hy_min using hek
  have hy_inf : Tendsto (fun k ↦ ‖y k‖) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (B + 1))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hlam_lim.eventually (Iio_mem_nhds zero_lt_one))
    refine eventually_atTop.2 ⟨N₁ + N₂, fun k hk ↦ ?_⟩
    have hxk : B + 1 ≤ ‖x' k‖ := hN₁ (N₀ + k) (by omega)
    have hlamk : lam k < 1 := hN₂ k (by omega)
    have htri : ‖x' k‖ ≤ ‖y k‖ + ‖y k - x' k‖ := by
      calc ‖x' k‖ = ‖y k - (y k - x' k)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖y k‖ + ‖y k - x' k‖ := norm_sub_le _ _
    linarith [hy_dist k]
  have hy_sub_ex : ∀ k : ℕ, ∃ u ∈ VariationalAnalysis.innerLimitingSubdiff φ (y k),
      ‖u‖ ≤ lam k := by
    intro k
    have hdiv : ε k / lam k = lam k := (div_eq_iff (hlam_pos k).ne').2
      (Real.mul_self_sqrt (hε_pos k).le).symm
    let gNorm : H → ℝ := fun z ↦ lam k * ‖z - y k‖
    have hmin_y : IsLocalMin (fun z ↦ φ z + (gNorm z : EReal)) (y k) := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards with z
      simpa [gNorm, hdiv] using hy_min k z
    have hφy_top : φ (y k) ≠ ⊤ := by
      have hφx_lt : φ (x' k) < ⊤ := by
        dsimp [φ]
        rw [VariationalAnalysis.charIndicator_of_mem (hx_mem (N₀ + k)), add_zero]
        exact lt_top_iff_ne_top.2 (hx'_top k)
      exact ne_top_of_lt ((hy_le k).trans_lt hφx_lt)
    have h0_lim : (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z ↦ φ z + (gNorm z : EReal)) (y k) := by
      refine (lemma22_fermatRule ?_ ?_ hmin_y).2
        (lemma22_fermatRule ?_ ?_ hmin_y).1
      · exact EReal.add_ne_bot_iff.2 ⟨hφ_bot (y k), EReal.coe_ne_bot _⟩
      · simpa [gNorm] using hφy_top
      · exact EReal.add_ne_bot_iff.2 ⟨hφ_bot (y k), EReal.coe_ne_bot _⟩
      · simpa [gNorm] using hφy_top
    have hg_lip : VariationalAnalysis.IsLocallyLipschitzAt gNorm (y k) := by
      refine ⟨lam k, (hlam_pos k).le, Set.univ, Filter.univ_mem, fun z₁ _ z₂ _ ↦ ?_⟩
      dsimp [gNorm]
      rw [← mul_sub, abs_mul, abs_of_pos (hlam_pos k)]
      have hsub : ‖(z₁ - y k) - (z₂ - y k)‖ = ‖z₁ - z₂‖ := by rw [sub_sub_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left
        ((abs_norm_sub_norm_le (z₁ - y k) (z₂ - y k)).trans_eq hsub) (hlam_pos k).le
    have hsum_mem := VariationalAnalysis.innerLimitingSubdiff_add_coe_subset_of_lowerSemicontinuous
      hφ_lsc (Eventually.of_forall hφ_bot) hg_lip h0_lim
    obtain ⟨u, hu, v, hv, huv⟩ := hsum_mem
    have hnorm_lip : VariationalAnalysis.IsLocallyLipschitzAt (fun z : H ↦ ‖z - y k‖) (y k) :=
      ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun z₁ _ z₂ _ ↦ by
        have hsub : ‖(z₁ - y k) - (z₂ - y k)‖ = ‖z₁ - z₂‖ := by rw [sub_sub_sub_cancel_right]
        simpa [one_mul] using (abs_norm_sub_norm_le (z₁ - y k) (z₂ - y k)).trans_eq hsub⟩
    change v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ ((lam k * ‖z - y k‖ : ℝ) : EReal))
      (y k) at hv
    rw [VariationalAnalysis.innerLimitingSubdiff_smul_of_nonneg (hlam_pos k).le hnorm_lip,
      VariationalAnalysis.innerLimitingSubdiff_norm_sub_self_eq_closedBall] at hv
    obtain ⟨e, he_ball, rfl⟩ := hv
    rw [mem_closedBall_zero_iff] at he_ball
    have hu_eq : u = -(lam k • e) := eq_neg_of_add_eq_zero_left huv
    refine ⟨u, hu, ?_⟩
    rw [hu_eq, norm_neg, norm_smul, Real.norm_of_nonneg (hlam_pos k).le]
    exact mul_le_of_le_one_right (hlam_pos k).le he_ball
  choose u hu_mem hu_norm using hy_sub_ex
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [sub_zero] using hu_norm k) hlam_lim
  have h0_phi : (0 : H) ∈ VariationalAnalysis.limitingSubdiffAtInfinity φ := by
    rw [prop42_limitingSubdiff]
    exact ⟨y, u, hu_mem, hy_inf, hu_lim⟩
  let fPair : Bool → H → EReal := fun b ↦ bif b then f else VariationalAnalysis.charIndicator Ω
  have hcq_pair : ∀ w : Bool → H,
      (∀ b, w b ∈ VariationalAnalysis.horizonSubdiffAtInfinity (fPair b)) →
      ∑ b, w b = 0 → ∀ b, w b = 0 := by
    intro w hw hsum b
    rw [Fintype.sum_bool] at hsum
    have htrue : w true ∈ VariationalAnalysis.horizonSubdiffAtInfinity f := hw true
    have hfalse : w false ∈ VariationalAnalysis.normalConeAtInfinity Ω := by
      have h1 : w false ∈
          VariationalAnalysis.horizonSubdiffAtInfinity (VariationalAnalysis.charIndicator Ω) :=
        hw false
      rwa [(remark_charIndicator_infinity Ω).2] at h1
    have hneg : w true = -w false := eq_neg_of_add_eq_zero_left hsum
    have h0_true : w true = 0 := hcq ⟨htrue, by rw [Set.mem_neg, hneg, neg_neg]; exact hfalse⟩
    have h0_false : w false = 0 := by
      have : -w false = 0 := hneg ▸ h0_true
      exact neg_eq_zero.1 this
    cases b <;> assumption
  have hsum_rule := (prop54_sum_rule
    (f := fPair)
    (fun b ↦ by
      cases b <;>
        simp [fPair, hf, VariationalAnalysis.isClosed_lowerSemicontinuous_charIndicator hΩ_cl])
    (fun b z ↦ by cases b <;> simp [fPair, hbot z, VariationalAnalysis.charIndicator_ne_bot Ω z])
    hcq_pair).1
  have hφ_eq_sum : (fun z ↦ ∑ b : Bool, fPair b z) = φ := funext fun z ↦ by
    simp [fPair, φ]
  rw [hφ_eq_sum] at hsum_rule
  have h0_sum := hsum_rule h0_phi
  rw [Fintype.sum_bool] at h0_sum
  simpa [fPair, (remark_charIndicator_infinity Ω).1] using h0_sum

/-- **Abstract sufficient condition at infinity** (`abstract-sufficient-theorem`,
`main.tex:340-354`): under the singular qualification condition
`∂^∞ f(∞) ∩ (-N_Ω(∞)) ⊆ {0}` for proper bounded-below l.s.c. `f` on closed `Ω`, if
`0 ∉ ∂f(∞) + N_Ω(∞)`, then the global solution set `{x ∈ Ω | IsMinOn f Ω x}` is nonempty and
compact. -/
theorem abstractSufficientCondition [FiniteDimensional ℝ H]
    {f : H → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ z, f z ≠ ⊥)
    {Ω : Set H} (hΩ_cl : IsClosed Ω)
    (hproper : ∃ x ∈ Ω, f x ≠ ⊤)
    (hcq : VariationalAnalysis.horizonSubdiffAtInfinity f ∩
      (-VariationalAnalysis.normalConeAtInfinity Ω) ⊆ {0})
    (hbdd : ∃ m : ℝ, ∀ x ∈ Ω, (m : EReal) ≤ f x)
    (hno0 : (0 : H) ∉ VariationalAnalysis.limitingSubdiffAtInfinity f +
      VariationalAnalysis.normalConeAtInfinity Ω) :
    let sol : Set H := {x ∈ Ω | IsMinOn f Ω x}
    sol.Nonempty ∧ IsCompact sol := by
  intro sol
  obtain ⟨x₀, hx₀Ω, hx₀_top⟩ := hproper
  obtain ⟨m, hm⟩ := hbdd
  let infE : EReal := ⨅ y ∈ Ω, f y
  have hinfE_bot : infE ≠ ⊥ := ne_of_gt <| (EReal.bot_lt_coe m).trans_le (le_iInf₂ hm)
  have hinfE_top : infE ≠ ⊤ :=
    ne_of_lt <| (iInf₂_le x₀ hx₀Ω).trans_lt (lt_top_iff_ne_top.2 hx₀_top)
  let fStar : ℝ := infE.toReal
  have hfStar_coe : (fStar : EReal) = infE := EReal.coe_toReal hinfE_top hinfE_bot
  have hseq_bdd : ∀ (x : ℕ → H), (∀ k, x k ∈ Ω) →
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 infE) → ∃ R : ℝ, ∀ k, ‖x k‖ ≤ R := by
    intro x hxΩ hfx
    by_contra hno
    push Not at hno
    have hfar : ∀ (N : ℕ) (B : ℝ), ∃ k ≥ N, B < ‖x k‖ := by
      intro N B
      by_contra hnone
      push Not at hnone
      obtain ⟨k, hk⟩ := hno (max B (∑ j ∈ Finset.range N, ‖x j‖))
      by_cases hkN : N ≤ k
      · exact (lt_of_le_of_lt (le_max_left _ _) hk).not_ge (hnone k hkN)
      · have hk_lt : k ∈ Finset.range N := Finset.mem_range.2 (Nat.lt_of_not_le hkN)
        exact (lt_of_le_of_lt (le_max_right _ _) hk).not_ge
          (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) hk_lt)
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hfar 0 1))
      fun k prev ↦ Classical.choose (hfar (prev + 1) ((k : ℝ) + 2))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
      have hge := (Classical.choose_spec (hfar (ψ k + 1) ((k : ℝ) + 2))).1
      change ψ k < Classical.choose (hfar (ψ k + 1) ((k : ℝ) + 2))
      omega
    have hψ_norm : ∀ k : ℕ, (k : ℝ) + 1 < ‖x (ψ k)‖ := by
      intro k
      cases k with
      | zero => dsimp [ψ]; simpa using (Classical.choose_spec (hfar 0 1)).2
      | succ k =>
        simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using
          (Classical.choose_spec (hfar (ψ k + 1) ((k : ℝ) + 2))).2
    have hx_inf : Tendsto (fun k ↦ ‖x (ψ k)‖) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hψ_norm k).le)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfx_sub : Tendsto (fun k ↦ f (x (ψ k))) atTop (𝓝 infE) :=
      hfx.comp hψ_mono.tendsto_atTop
    have hlt1 : infE < ((fStar + 1 : ℝ) : EReal) := by
      rw [← hfStar_coe, EReal.coe_lt_coe_iff]; exact lt_add_one fStar
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((tendsto_order.1 hfx_sub).2 _ hlt1)
    have hdom : ¬ Bornology.IsBounded {z ∈ Ω | f z ≠ ⊤} := by
      intro hb
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (R + 1))
      let k : ℕ := max N₁ N₂
      have hfk_top : f (x (ψ k)) ≠ ⊤ :=
        ne_top_of_lt ((hN₁ k (le_max_left _ _)).trans (EReal.coe_lt_top _))
      have hmem : x (ψ k) ∈ {z ∈ Ω | f z ≠ ⊤} := ⟨hxΩ (ψ k), hfk_top⟩
      linarith [hR (x (ψ k)) hmem, hN₂ k (le_max_right _ _)]
    exact hno0 (thm56_fermatRuleAtInfinity hf hbot hΩ_cl hdom hcq ⟨m, hm⟩
      (fun k ↦ hxΩ (ψ k)) hx_inf hfx_sub)
  have hex_min_seq : ∃ x : ℕ → H, (∀ k, x k ∈ Ω) ∧
      (∀ k, f (x k) < ((fStar + (1 : ℝ) / ((k : ℝ) + 1) : ℝ) : EReal)) := by
    have hex_k : ∀ k : ℕ, ∃ y ∈ Ω, f y < ((fStar + (1 : ℝ) / ((k : ℝ) + 1) : ℝ) : EReal) := by
      intro k
      by_contra hno
      push Not at hno
      have hle : ((fStar + (1 : ℝ) / ((k : ℝ) + 1) : ℝ) : EReal) ≤ infE := le_iInf₂ hno
      rw [← hfStar_coe, EReal.coe_le_coe_iff] at hle
      have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      linarith
    choose x hxΩ hfx_lt using hex_k
    exact ⟨x, hxΩ, hfx_lt⟩
  obtain ⟨x, hxΩ, hfx_lt⟩ := hex_min_seq
  have hfx_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 infE) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (iInf₂_le (x k) (hxΩ k)),
      fun b hb ↦ ?_⟩
    cases b with
    | bot => exact absurd hb not_lt_bot
    | top => exact Eventually.of_forall fun k ↦ (hfx_lt k).trans (EReal.coe_lt_top _)
    | coe r =>
      rw [← hfStar_coe] at hb
      have hb' : fStar < r := EReal.coe_lt_coe_iff.1 hb
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (sub_pos.2 hb')))
      refine eventually_atTop.2 ⟨N, fun k hk ↦ (hfx_lt k).trans (EReal.coe_lt_coe_iff.2 ?_)⟩
      have h1 := hN k hk
      linarith
  obtain ⟨R, hR⟩ := hseq_bdd x hxΩ hfx_lim
  have hx_cpt : ∀ k : ℕ, x k ∈ Ω ∩ Metric.closedBall (0 : H) R := fun k ↦
    ⟨hxΩ k, mem_closedBall_zero_iff.2 (hR k)⟩
  have hK_cpt : IsCompact (Ω ∩ Metric.closedBall (0 : H) R) :=
    (isCompact_closedBall (0 : H) R).inter_left hΩ_cl
  obtain ⟨xBar, hxBar_mem, φ, hφ_mono, hx_lim⟩ := hK_cpt.tendsto_subseq hx_cpt
  have hfxBar_le : f xBar ≤ infE := by
    by_contra hlt
    push Not at hlt
    cases hfxBar : f xBar with
    | bot => exact hbot xBar hfxBar
    | top =>
      let b : EReal := ((fStar + 1 : ℝ) : EReal)
      have hb_lt : b < f xBar := by rw [hfxBar]; exact EReal.coe_lt_top _
      have hb_gt : infE < b := by rw [← hfStar_coe, EReal.coe_lt_coe_iff]; exact lt_add_one fStar
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx_lim.eventually (hf xBar b hb_lt))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        ((tendsto_order.1 (hfx_lim.comp hφ_mono.tendsto_atTop)).2 b hb_gt)
      exact (lt_asymm (hN₁ (max N₁ N₂) (le_max_left _ _))
        (hN₂ (max N₁ N₂) (le_max_right _ _))).elim
    | coe fx =>
      rw [← hfStar_coe, hfxBar, EReal.coe_lt_coe_iff] at hlt
      let mid : ℝ := (fStar + fx) / 2
      have hmid_lt : (mid : EReal) < f xBar := by
        rw [hfxBar, EReal.coe_lt_coe_iff]; dsimp [mid]; linarith
      have hmid_gt : infE < (mid : EReal) := by
        rw [← hfStar_coe, EReal.coe_lt_coe_iff]; dsimp [mid]; linarith
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx_lim.eventually (hf xBar mid hmid_lt))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        ((tendsto_order.1 (hfx_lim.comp hφ_mono.tendsto_atTop)).2 mid hmid_gt)
      exact (lt_asymm (hN₁ (max N₁ N₂) (le_max_left _ _))
        (hN₂ (max N₁ N₂) (le_max_right _ _))).elim
  have hxBar_sol : xBar ∈ sol := ⟨hxBar_mem.1, fun y hy ↦ hfxBar_le.trans (iInf₂_le y hy)⟩
  have hsol_eq : sol = Ω ∩ {z | f z ≤ infE} := by
    ext z
    constructor
    · rintro ⟨hzΩ, hmin⟩
      exact ⟨hzΩ, show f z ≤ infE from le_iInf₂ fun y hy ↦ hmin hy⟩
    · rintro ⟨hzΩ, hle⟩
      exact ⟨hzΩ, show IsMinOn f Ω z from fun y hy ↦ (show f z ≤ infE from hle).trans
        (iInf₂_le y hy)⟩
  have hsol_cl : IsClosed sol := by
    rw [hsol_eq]
    exact hΩ_cl.inter (hf.isClosed_preimage infE)
  have hsol_bdd : Bornology.IsBounded sol := by
    rw [isBounded_iff_forall_norm_le]
    by_contra hno
    push Not at hno
    have hex_seq : ∀ k : ℕ, ∃ z ∈ sol, (k : ℝ) + 1 < ‖z‖ := fun k ↦ hno ((k : ℝ) + 1)
    choose z hz_sol hz_norm using hex_seq
    have hfz_eq : ∀ k, f (z k) = infE := fun k ↦
      le_antisymm (le_iInf₂ fun y hy ↦ (hz_sol k).2 hy) (iInf₂_le (z k) (hz_sol k).1)
    obtain ⟨R', hR'⟩ := hseq_bdd z (fun k ↦ (hz_sol k).1)
      (by simp only [hfz_eq]; exact tendsto_const_nhds)
    obtain ⟨k, hk⟩ := exists_nat_gt R'
    linarith [hz_norm k, hR' k]
  exact ⟨⟨xBar, hxBar_sol⟩, Metric.isCompact_iff_isClosed_bounded.2 ⟨hsol_cl, hsol_bdd⟩⟩

/-- **Maximum subdifferential rule at infinity** (`max-rule-theorem`, `main.tex:357-370`):
if `f i : H → ℝ` (`i : ι`, `[Fintype ι] [Nonempty ι]`) are Lipschitz at infinity on a nontrivial
finite-dimensional inner product space, then
`∂ (max_i f_i)(∞) ⊆ co {∂ f_i(∞) | i}` and `∂^∞ (max_i f_i)(∞) = {0}`. -/
theorem maxRuleAtInfinity [FiniteDimensional ℝ H] [Nontrivial H]
    {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → H → ℝ}
    (hf : ∀ i, VariationalAnalysis.IsLipschitzAtInfinity (f i)) :
    VariationalAnalysis.limitingSubdiffAtInfinity
        (fun z ↦ ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z) : ℝ) : EReal)) ⊆
      coFamily (fun i ↦ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (f i z : EReal))) ∧
    VariationalAnalysis.horizonSubdiffAtInfinity
        (fun z ↦ ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z) : ℝ) : EReal)) =
      {0} := by
  refine ⟨?_,
    VariationalAnalysis.horizonSubdiffAtInfinity_coe_eq_singleton_zero_of_isLipschitzAtInfinity
      (VariationalAnalysis.isLipschitzAtInfinity_finset_sup' hf)⟩
  intro z hz
  obtain ⟨x, d, hd, hx_inf, hd_lim⟩ :=
    VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.1 hz
  choose Li hLi Ri hRi hloc using fun i ↦ (hf i).isLocallyLipschitzAt_of_norm_gt
  let L : ℝ := Finset.univ.sup' Finset.univ_nonempty Li
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty Ri
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hL : 0 < L := lt_of_lt_of_le (hLi i₀) (Finset.le_sup' Li (Finset.mem_univ i₀))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (R + 2))
  have hsplit : ∀ k : ℕ, ∃ (w : ι → ℝ) (u : ι → H),
      N₀ ≤ k →
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        (∀ i, u i ∈ VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (f i y : EReal)) (x k)) ∧
        (∀ i, ‖u i‖ ≤ L) ∧
        d k = ∑ i, w i • u i := by
    intro k
    by_cases hk : N₀ ≤ k
    · have hxk_gt : R + 1 < ‖x k‖ := by linarith [hN₀ k hk]
      have hloc_k : ∀ i, VariationalAnalysis.IsLocallyLipschitzAt (f i) (x k) := fun i ↦
        (hloc i (x k) (lt_of_le_of_lt (Finset.le_sup' Ri (Finset.mem_univ i))
          (by linarith))).1
      obtain ⟨w, hw_mem, hdw⟩ := Set.mem_iUnion₂.1
        (VariationalAnalysis.innerLimitingSubdiff_sup'_subset hloc_k (hd k))
      rcases hw_mem with ⟨hw_nn, hw_sum, _⟩
      let g : ι → H → ℝ := fun i y ↦ w i * f i y
      have hg_lip : ∀ i ∈ Finset.univ, VariationalAnalysis.IsLocallyLipschitzAt (g i) (x k) :=
        fun i _ ↦ isLocallyLipschitzAt_const_mul (w i) (hloc_k i)
      have hdw_sum := VariationalAnalysis.innerLimitingSubdiff_sum_subset_of_isLocallyLipschitzAt
        Finset.univ hg_lip (by simpa [g] using hdw)
      obtain ⟨a, ha_mem, ha_sum⟩ := (mem_finset_sum_set_iff Finset.univ _ (d k)).1 hdw_sum
      have hu_ex : ∀ i : ι, ∃ u ∈ VariationalAnalysis.innerLimitingSubdiff
          (fun y ↦ (f i y : EReal)) (x k), w i • u = a i := fun i ↦ by
        have hi := ha_mem i (Finset.mem_univ i)
        have hfun : (fun y ↦ ((g i y : ℝ) : EReal)) = fun y ↦ ((w i * f i y : ℝ) : EReal) := rfl
        rw [hfun, VariationalAnalysis.innerLimitingSubdiff_smul_of_nonneg (hw_nn i) (hloc_k i)]
          at hi
        exact hi
      choose u hu_mem hu_eq using hu_ex
      have hu_norm : ∀ i, ‖u i‖ ≤ L := fun i ↦ by
        have hwith : VariationalAnalysis.IsLocallyLipschitzWithAt L (f i) (x k) := by
          refine ⟨hL.le, Metric.ball (x k) 1, Metric.ball_mem_nhds _ zero_lt_one,
            fun y hy z' hz' ↦ ?_⟩
          have hRi_lt : Ri i < ‖x k‖ :=
            lt_of_le_of_lt (Finset.le_sup' Ri (Finset.mem_univ i)) (by linarith)
          have hball_sub : Metric.ball (x k) 1 ⊆ Metric.ball (x k) (‖x k‖ - Ri i) :=
            Metric.ball_subset_ball (by
              have := Finset.le_sup' Ri (Finset.mem_univ i)
              linarith)
          have hbound := (hloc i (x k) hRi_lt).2 y (hball_sub hy) z' (hball_sub hz')
          exact hbound.trans (mul_le_mul_of_nonneg_right
            (Finset.le_sup' Li (Finset.mem_univ i)) (norm_nonneg _))
        have hclarke : u i ∈ VariationalAnalysis.clarkeGradSubdiff (f i) (x k) := by
          rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff (hloc_k i)]
          exact subset_convexHull ℝ _ (hu_mem i)
        exact hwith.norm_le_of_mem_clarkeGradSubdiff hclarke
      refine ⟨w, u, fun _ ↦ ⟨hw_nn, hw_sum, hu_mem, hu_norm, ?_⟩⟩
      rw [← ha_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hu_eq i).symm
    · exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun h ↦ absurd h hk⟩
  choose w u hwu using hsplit
  let w' : ℕ → ι → ℝ := fun k ↦ w (N₀ + k)
  let u' : ℕ → ι → H := fun k ↦ u (N₀ + k)
  have hw'_mem : ∀ k : ℕ, w' k ∈ {μ : ι → ℝ | ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1} := by
    intro k i
    have hk := hwu (N₀ + k) (Nat.le_add_right _ _)
    refine ⟨hk.1 i, ?_⟩
    rw [← hk.2.1]
    exact Finset.single_le_sum (fun j _ ↦ hk.1 j) (Finset.mem_univ i)
  obtain ⟨lam, hlam_mem, φ₁, hφ₁_mono, hw_lim⟩ :=
    (isCompact_pi_infinite fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      hw'_mem
  have hu'_mem : ∀ k : ℕ, u' (φ₁ k) ∈ {v : ι → H | ∀ i, v i ∈ Metric.closedBall (0 : H) L} := by
    intro k i
    rw [mem_closedBall_zero_iff]
    exact (hwu (N₀ + φ₁ k) (Nat.le_add_right _ _)).2.2.2.1 i
  obtain ⟨v, _, φ₂, hφ₂_mono, hu_lim⟩ :=
    (isCompact_pi_infinite fun _ : ι ↦ isCompact_closedBall (0 : H) L).tendsto_subseq hu'_mem
  let ρ : ℕ → ℕ := fun k ↦ N₀ + φ₁ (φ₂ k)
  have hρ_mono : StrictMono ρ := fun a b hab ↦
    Nat.add_lt_add_left (hφ₁_mono (hφ₂_mono hab)) N₀
  have hρ_ge : ∀ k, N₀ ≤ ρ k := fun k ↦ Nat.le_add_right _ _
  have hw_lim_i : ∀ i : ι, Tendsto (fun k ↦ w (ρ k) i) atTop (𝓝 (lam i)) := fun i ↦
    ((continuous_apply i).tendsto lam).comp (hw_lim.comp hφ₂_mono.tendsto_atTop)
  have hu_lim_i : ∀ i : ι, Tendsto (fun k ↦ u (ρ k) i) atTop (𝓝 (v i)) := fun i ↦
    ((continuous_apply i).tendsto v).comp hu_lim
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ (hlam_mem i).1
  have hlam_sum : ∑ i, lam i = 1 := by
    have hsum_lim : Tendsto (fun k ↦ ∑ i, w (ρ k) i) atTop (𝓝 (∑ i, lam i)) :=
      tendsto_finset_sum' Finset.univ fun i _ ↦ hw_lim_i i
    have hconst : (fun k ↦ ∑ i, w (ρ k) i) = fun _ ↦ (1 : ℝ) := funext fun k ↦
      (hwu (ρ k) (hρ_ge k)).2.1
    rw [hconst] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  have hv_mem : ∀ i : ι, v i ∈ VariationalAnalysis.limitingSubdiffAtInfinity
      (fun y ↦ (f i y : EReal)) := fun i ↦
    VariationalAnalysis.mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.2
      ⟨x ∘ ρ, fun k ↦ u (ρ k) i, fun k ↦ (hwu (ρ k) (hρ_ge k)).2.2.1 i,
        hx_inf.comp hρ_mono.tendsto_atTop, hu_lim_i i⟩
  have hz_eq : z = ∑ i, lam i • v i := by
    have hsum_lim : Tendsto (fun k ↦ ∑ i, w (ρ k) i • u (ρ k) i) atTop
        (𝓝 (∑ i, lam i • v i)) :=
      tendsto_finset_sum' Finset.univ fun i _ ↦ (hw_lim_i i).smul (hu_lim_i i)
    have hseq_eq : (fun k ↦ ∑ i, w (ρ k) i • u (ρ k) i) = d ∘ ρ := funext fun k ↦
      ((hwu (ρ k) (hρ_ge k)).2.2.2.2).symm
    rw [hseq_eq] at hsum_lim
    exact tendsto_nhds_unique (hd_lim.comp hρ_mono.tendsto_atTop) hsum_lim
  exact ⟨lam, v, hlam_nn, hlam_sum, hv_mem, hz_eq⟩

end OptimalityAtInfinity

end Papers.arxiv_2405_09869
