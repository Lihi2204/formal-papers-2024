module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Łukasz Cholewa, Fryderyk
   Falniowski, "The emergence of chaos in population game dynamics induced by comparisons",
   arXiv:2412.06037, https://arxiv.org/abs/2412.06037. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06037.PerturbedPPI

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Truncated Pairwise Proportional Imitation Chaos (`arXiv:2412.06037`)

Formalization of Section 6 (`\label{sec:thm3}`) and Appendix D (`\label{app:proof-thm3}`) of
Jakub Bielawski, Łukasz Cholewa, and Fryderyk Falniowski, *The emergence of chaos in population
game dynamics induced by comparisons* (`arXiv:2412.06037`, `revchaos-rev2.tex`): truncated
conditional imitation rates, extended self-mapping parameter regions $\Delta^*_p$ and $\Gamma^*_p$,
extremal bimodal structure, explicit chaos and repelling equilibrium thresholds across
$p \in (0, 1/2)$, $p = 1/2$, and $p \in (1/2, 1)$, and the full-range existence theorem for all
$2 \times 2$ anti-coordination games.

## Main declarations

- **Truncated PPI protocol & update maps**:
  `GameTheory.truncatedPpiRate` (`_def`, `_zero_zero`, `_one_one`, `_zero_one_of_lt`,
  `_one_zero_of_lt`, `_zero_one_of_le`, `_one_zero_of_le`, `_zero_eq_perturbedPpiRate`,
  `_one_eq_perturbedPpiRate`), `GameTheory.isImitativeProtocol_truncatedPpiRate`,
  `GameTheory.imitUpdateMap_truncatedPpiRate_of_lt`,
  `GameTheory.imitUpdateMap_truncatedPpiRate_of_gt`.
- **Extended parameter domains $\Delta^*_p$ and $\Gamma^*_p$**:
  `GameTheory.truncatedPpiDelta` (`_def`, `mem_truncatedPpiDelta_iff`),
  `GameTheory.truncatedPpiGamma` (`_def`, `mem_truncatedPpiGamma_iff`),
  `GameTheory.truncatedPpiDelta_dualMatrix_iff`.
- **Extremal map & interval self-maps for $p \in (0, 1/2)$**:
  `GameTheory.truncatedPpiMax_properties`, `GameTheory.truncatedPpi_interval_map`.
- **Chaos and repelling equilibrium for $p \in (0, 1/2)$**:
  `GameTheory.truncatedPpiThresholdLtHalf` (`_def`, `_mem_Ioo`),
  `GameTheory.prop_truncatedPPI_chaos_lt_half`.
- **Dual regime $p \in (1/2, 1)$, $p = 1/2$, and general theorem**:
  `GameTheory.truncatedPpiDualMap` (`_def`, `_zero`, `_one`, `_eq_imitUpdateMap`),
  `GameTheory.prop_truncatedPPI_chaos_gt_half`,
  `GameTheory.prop_truncatedPPI_chaos_eq_half`,
  `GameTheory.theorem_truncatedPPIchaos`.

## Source correspondence (`revchaos-rev2.tex`, `arXiv:2412.06037`, Section 6 & Appendix D)

- `\eqref{eq:truncated_cond_imit_rate}`–`\eqref{eq:PPI_truncated_map2}`:
  `GameTheory.truncatedPpiRate`, `GameTheory.isImitativeProtocol_truncatedPpiRate`,
  `GameTheory.imitUpdateMap_truncatedPpiRate_of_lt`,
  `GameTheory.imitUpdateMap_truncatedPpiRate_of_gt`.
- $\Delta^*_p$, $\Gamma^*_p$:
  `GameTheory.truncatedPpiDelta`, `GameTheory.truncatedPpiGamma`,
  `GameTheory.truncatedPpiDelta_dualMatrix_iff`.
- `\label{prop:f_max_truncated}`, `\label{cor:f_maps_truncated}`:
  `GameTheory.truncatedPpiMax_properties`, `GameTheory.truncatedPpi_interval_map`.
- `\label{Thm3:step2}`:
  `GameTheory.truncatedPpiThresholdLtHalf`, `GameTheory.prop_truncatedPPI_chaos_lt_half`.
- `\label{Thm3:step3}`, `\eqref{eq:thm3_conjugacy}`, `\eqref{thm3:step3:update_map}`:
  `GameTheory.truncatedPpiDualMap`, `GameTheory.prop_truncatedPPI_chaos_gt_half`.
- `\label{thm:truncatedPPIchaos}`:
  `GameTheory.prop_truncatedPPI_chaos_eq_half`, `GameTheory.theorem_truncatedPPIchaos`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2412_06037

namespace GameTheory

section Helpers

private lemma continuousOn_imitUpdateMap_Icc {M : Matrix (Fin 2) (Fin 2) ℝ}
    {r : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r) (δ : ℝ) :
    ContinuousOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) := by
  obtain ⟨_, h10⟩ := hr.lipschitzOnWith 1 0
  obtain ⟨_, h01⟩ := hr.lipschitzOnWith 0 1
  have hc : ContinuousOn (fun x : ℝ ↦ x * (1 + δ * (1 - x) * (r 1 0 x - r 0 1 x)))
      (Icc 0 1) :=
    continuousOn_id.mul (continuousOn_const.add ((continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id)).mul (h10.continuousOn.sub h01.continuousOn)))
  exact hc.congr fun x _ ↦ imitUpdateMap_def r δ x

private lemma isLocalMax_of_strictMonoOn_strictAntiOn {f : ℝ → ℝ} {u a v : ℝ}
    (hua : u < a) (hav : a < v)
    (hmono : StrictMonoOn f (Icc u a)) (hanti : StrictAntiOn f (Icc a v)) :
    IsLocalMax f a :=
  Filter.eventually_of_mem (Ioo_mem_nhds hua hav) fun _ hx ↦ (le_or_gt _ a).elim
    (fun h ↦ hmono.monotoneOn ⟨hx.1.le, h⟩ ⟨hua.le, le_rfl⟩ h)
    (fun h ↦ hanti.antitoneOn ⟨le_rfl, hav.le⟩ ⟨h.le, hx.2.le⟩ h.le)

private lemma isLocalMin_of_strictAntiOn_strictMonoOn {f : ℝ → ℝ} {u a v : ℝ}
    (hua : u < a) (hav : a < v)
    (hanti : StrictAntiOn f (Icc u a)) (hmono : StrictMonoOn f (Icc a v)) :
    IsLocalMin f a :=
  Filter.eventually_of_mem (Ioo_mem_nhds hua hav) fun _ hx ↦ (le_or_gt _ a).elim
    (fun h ↦ hanti.antitoneOn ⟨hx.1.le, h⟩ ⟨hua.le, le_rfl⟩ h)
    (fun h ↦ hmono.monotoneOn ⟨le_rfl, hav.le⟩ ⟨h.le, hx.2.le⟩ h.le)

private lemma strictAntiOn_Icc_trans {f : ℝ → ℝ} {a b c : ℝ}
    (hab : StrictAntiOn f (Icc a b)) (hbc : StrictAntiOn f (Icc b c)) :
    StrictAntiOn f (Icc a c) := fun x hx y hy hxy ↦ by
  rcases le_total y b with hyb | hby
  · exact hab ⟨hx.1, hxy.le.trans hyb⟩ ⟨hx.1.trans hxy.le, hyb⟩ hxy
  · rcases le_total x b with hxb | hbx
    · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
      · exact hbc ⟨le_rfl, hx.2⟩ ⟨hby, hy.2⟩ hxy
      · rcases eq_or_lt_of_le hby with rfl | hby_lt
        · exact hab ⟨hx.1, hxb_lt.le⟩ ⟨hy.1, le_rfl⟩ hxy
        · exact (hbc ⟨le_rfl, hby.trans hy.2⟩ ⟨hby, hy.2⟩ hby_lt).trans
            (hab ⟨hx.1, hxb⟩ ⟨hx.1.trans hxb, le_rfl⟩ hxb_lt)
    · exact hbc ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy

private lemma strictMonoOn_Icc_of_hasDerivAt_pos {f g g' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfg : ∀ x ∈ Ioo a b, f x = g x)
    (hg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) (hpos : ∀ x ∈ Ioo a b, 0 < g' x) :
    StrictMonoOn f (Icc a b) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g') (convex_Icc a b) hf
    (fun x hx ↦ ?_) (fun x hx ↦ by rw [interior_Icc] at hx; exact hpos x hx)
  rw [interior_Icc] at hx
  exact ((hg x hx).hasDerivWithinAt).congr
    (fun y hy ↦ by rw [interior_Icc] at hy; exact hfg y hy) (hfg x hx)

private lemma strictAntiOn_Icc_of_hasDerivAt_neg {f g g' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfg : ∀ x ∈ Ioo a b, f x = g x)
    (hg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) (hneg : ∀ x ∈ Ioo a b, g' x < 0) :
    StrictAntiOn f (Icc a b) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := g') (convex_Icc a b) hf
    (fun x hx ↦ ?_) (fun x hx ↦ by rw [interior_Icc] at hx; exact hneg x hx)
  rw [interior_Icc] at hx
  exact ((hg x hx).hasDerivWithinAt).congr
    (fun y hy ↦ by rw [interior_Icc] at hy; exact hfg y hy) (hfg x hx)

private lemma lipschitzOnWith_max_clamp {f : ℝ → ℝ} {K : NNReal} {γ : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hf : LipschitzOnWith K f (Icc (0 : ℝ) 1)) :
    LipschitzOnWith K (fun x ↦ if x ≤ γ then f γ else f x) (Icc (0 : ℝ) 1) := by
  intro x hx y hy
  have hmem : ∀ z ∈ Icc (0 : ℝ) 1, max γ z ∈ Icc (0 : ℝ) 1 := fun z hz ↦
    ⟨le_max_of_le_left hγ.1, max_le hγ.2 hz.2⟩
  have heq : ∀ z : ℝ, (if z ≤ γ then f γ else f z) = f (max γ z) := fun z ↦ by
    split_ifs with h
    · rw [max_eq_left h]
    · rw [max_eq_right (not_le.mp h).le]
  dsimp only; rw [heq x, heq y]
  refine (hf (hmem x hx) (hmem y hy)).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  simp only [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total γ x with hgx | hxg <;> rcases le_total γ y with hgy | hyg
  · rw [max_eq_right hgx, max_eq_right hgy, abs_le]
    exact ⟨neg_le.mp (neg_le_abs _), le_abs_self _⟩
  · rw [max_eq_right hgx, max_eq_left hyg, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [max_eq_left hxg, max_eq_right hgy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [max_eq_left hxg, max_eq_left hyg, sub_self, abs_zero]; exact abs_nonneg _

private lemma lipschitzOnWith_min_clamp {f : ℝ → ℝ} {K : NNReal} {γ : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hf : LipschitzOnWith K f (Icc (0 : ℝ) 1)) :
    LipschitzOnWith K (fun x ↦ if x < γ then f x else f γ) (Icc (0 : ℝ) 1) := by
  intro x hx y hy
  have hmem : ∀ z ∈ Icc (0 : ℝ) 1, min γ z ∈ Icc (0 : ℝ) 1 := fun z hz ↦
    ⟨le_min hγ.1 hz.1, min_le_of_left_le hγ.2⟩
  have heq : ∀ z : ℝ, (if z < γ then f z else f γ) = f (min γ z) := fun z ↦ by
    split_ifs with h
    · rw [min_eq_right h.le]
    · rw [min_eq_left (not_lt.mp h)]
  dsimp only; rw [heq x, heq y]
  refine (hf (hmem x hx) (hmem y hy)).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  simp only [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total γ x with hgx | hxg <;> rcases le_total γ y with hgy | hyg
  · rw [min_eq_left hgx, min_eq_left hgy, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hgx, min_eq_right hyg, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [min_eq_right hxg, min_eq_left hgy, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  · rw [min_eq_right hxg, min_eq_right hyg, abs_le]
    exact ⟨neg_le.mp (neg_le_abs _), le_abs_self _⟩

private lemma antiCoordEqProb_cross_mul {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    antiCoordEqProb M * (M 1 0 - M 0 0) = (1 - antiCoordEqProb M) * (M 0 1 - M 1 1) := by
  obtain ⟨hac, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  rw [antiCoordEqProb_def]; field_simp [(by linarith : M 1 0 - M 0 0 + M 0 1 - M 1 1 ≠ 0)]; ring

private lemma dualMatrix_payoff_ratio {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    (dualMatrix M 0 1 - dualMatrix M 1 1) / antiCoordEqProb (dualMatrix M) =
      (M 0 1 - M 1 1) / antiCoordEqProb M := by
  have hp := antiCoordEqProb_mem_Ioo hM
  have hcross := antiCoordEqProb_cross_mul hM
  rw [antiCoordEqProb_dualMatrix hM, dualMatrix_apply, dualMatrix_apply]
  simp only [show (1 - 0 : Fin 2) = 1 by decide, show (1 - 1 : Fin 2) = 0 by decide]
  field_simp [(by linarith [hp.2] : 1 - antiCoordEqProb M ≠ 0), hp.1.ne']; linarith [hcross]

private lemma exists_simplex_minimalPeriod_of_imitUpdateMap {r : Fin 2 → Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hmaps : MapsTo (imitUpdateMap r δ) (Icc 0 1) (Icc 0 1))
    (hper : ∀ n : ℕ, 1 ≤ n →
      ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (imitUpdateMap r δ) z = n) :
    ∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
      Function.minimalPeriod
        (simplexUpdateMap (imitativeSwitchRate r) δ
          (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n := by
  intro n hn; obtain ⟨z, hz, hmz⟩ := hper n hn
  let hmaps' : MapsTo (updateMap (imitativeSwitchRate r) δ) (Icc 0 1) (Icc 0 1) :=
    fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx
  let G := simplexUpdateMap (imitativeSwitchRate r) δ hmaps'
  have hiter : ∀ m : ℕ,
      G^[m] (toSimplex z hz) = toSimplex ((imitUpdateMap r δ)^[m] z) ((hmaps.iterate m) hz) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, show G (toSimplex ((imitUpdateMap r δ)^[m] z)
        ((hmaps.iterate m) hz)) = simplexUpdateMap (imitativeSwitchRate r) δ hmaps' _ from rfl,
        simplexUpdateMap_def, toSimplex_eq_iff, toSimplex_weights_zero,
        updateMap_imitativeSwitchRate]
      exact (Function.iterate_succ_apply' (imitUpdateMap r δ) m z).symm
  refine ⟨toSimplex z hz, (Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun m ↦ ?_).trans hmz⟩
  change G^[m] (toSimplex z hz) = toSimplex z hz ↔ (imitUpdateMap r δ)^[m] z = z
  rw [hiter m, toSimplex_eq_iff]

end Helpers

/-! ### Section 6 (Part 1): Truncated conditional imitation rates and update maps -/

section TruncatedPpiProtocol

/-- Truncated perturbed pairwise proportional imitation (PPI) conditional imitation rates with
multipliers $\eta, \xi$ and truncation level $\gamma$. When $\gamma < p$, $r^*_{10}$ is capped at
$r_{10}(\gamma)$ on $[0, \gamma]$; when $p \le \gamma$, $r^*_{01}$ is capped at $r_{01}(\gamma)$
on $[\gamma, 1]$. -/
noncomputable def truncatedPpiRate (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ γ : ℝ)
    (i j : Fin 2) (x : ℝ) : ℝ :=
  if γ < antiCoordEqProb M then
    if i = 0 ∧ j = 1 then perturbedPpiRate M η ξ 0 1 x
    else if i = 1 ∧ j = 0 then
      if x ≤ γ then perturbedPpiRate M η ξ 1 0 γ else perturbedPpiRate M η ξ 1 0 x
    else 0
  else
    if i = 0 ∧ j = 1 then
      if x < γ then perturbedPpiRate M η ξ 0 1 x else perturbedPpiRate M η ξ 0 1 γ
    else if i = 1 ∧ j = 0 then perturbedPpiRate M η ξ 1 0 x
    else 0

/-- Definitional equality for `GameTheory.truncatedPpiRate`. -/
theorem truncatedPpiRate_def (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ γ : ℝ)
    (i j : Fin 2) (x : ℝ) :
    truncatedPpiRate M η ξ γ i j x =
      if γ < antiCoordEqProb M then
        if i = 0 ∧ j = 1 then perturbedPpiRate M η ξ 0 1 x
        else if i = 1 ∧ j = 0 then
          if x ≤ γ then perturbedPpiRate M η ξ 1 0 γ else perturbedPpiRate M η ξ 1 0 x
        else 0
      else
        if i = 0 ∧ j = 1 then
          if x < γ then perturbedPpiRate M η ξ 0 1 x else perturbedPpiRate M η ξ 0 1 γ
        else if i = 1 ∧ j = 0 then perturbedPpiRate M η ξ 1 0 x
        else 0 := rfl

/-- Diagonal $(0, 0)$ evaluation of `GameTheory.truncatedPpiRate`. -/
@[simp, grind =]
theorem truncatedPpiRate_zero_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ γ x : ℝ) :
    truncatedPpiRate M η ξ γ 0 0 x = 0 := by
  rw [truncatedPpiRate_def]; split_ifs with h1 h2 h3 h4 h5 <;> simp_all

/-- Diagonal $(1, 1)$ evaluation of `GameTheory.truncatedPpiRate`. -/
@[simp, grind =]
theorem truncatedPpiRate_one_one (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ γ x : ℝ) :
    truncatedPpiRate M η ξ γ 1 1 x = 0 := by
  rw [truncatedPpiRate_def]; split_ifs with h1 h2 h3 h4 h5 <;> simp_all

/-- Strategy $A \to B$ evaluation of `GameTheory.truncatedPpiRate` when $\gamma < p$. -/
theorem truncatedPpiRate_zero_one_of_lt {M : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ}
    (hγ : γ < antiCoordEqProb M) (η ξ x : ℝ) :
    truncatedPpiRate M η ξ γ 0 1 x = perturbedPpiRate M η ξ 0 1 x := by
  simp only [truncatedPpiRate_def, hγ, ↓reduceIte, and_self]

/-- Strategy $B \to A$ evaluation of `GameTheory.truncatedPpiRate` when $\gamma < p$. -/
theorem truncatedPpiRate_one_zero_of_lt {M : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ}
    (hγ : γ < antiCoordEqProb M) (η ξ x : ℝ) :
    truncatedPpiRate M η ξ γ 1 0 x =
      if x ≤ γ then perturbedPpiRate M η ξ 1 0 γ else perturbedPpiRate M η ξ 1 0 x := by
  simp only [truncatedPpiRate_def, hγ, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
    Fin.zero_eq_one_iff, and_self]

/-- Strategy $A \to B$ evaluation of `GameTheory.truncatedPpiRate` when $p \le \gamma$. -/
theorem truncatedPpiRate_zero_one_of_le {M : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ}
    (hγ : antiCoordEqProb M ≤ γ) (η ξ x : ℝ) :
    truncatedPpiRate M η ξ γ 0 1 x =
      if x < γ then perturbedPpiRate M η ξ 0 1 x else perturbedPpiRate M η ξ 0 1 γ := by
  simp only [truncatedPpiRate_def, not_lt.mpr hγ, ↓reduceIte, and_self]

/-- Strategy $B \to A$ evaluation of `GameTheory.truncatedPpiRate` when $p \le \gamma$. -/
theorem truncatedPpiRate_one_zero_of_le {M : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ}
    (hγ : antiCoordEqProb M ≤ γ) (η ξ x : ℝ) :
    truncatedPpiRate M η ξ γ 1 0 x = perturbedPpiRate M η ξ 1 0 x := by
  simp only [truncatedPpiRate_def, not_lt.mpr hγ, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff, Fin.zero_eq_one_iff, and_self]

/-- Endpoint agreement at $\gamma = 0$: `truncatedPpiRate M η ξ 0` matches `perturbedPpiRate` on
$[0, 1]$ whenever `antiCoordEqProb M ∈ Ioo 0 1`. -/
theorem truncatedPpiRate_zero_eq_perturbedPpiRate {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : antiCoordEqProb M ∈ Ioo (0 : ℝ) 1) (η ξ : ℝ) (i j : Fin 2) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    truncatedPpiRate M η ξ 0 i j x = perturbedPpiRate M η ξ i j x := by
  revert i j; simp only [Fin.forall_fin_two]
  refine ⟨⟨by simp [truncatedPpiRate_zero_zero], truncatedPpiRate_zero_one_of_lt hp.1 η ξ x⟩,
    ⟨?_, by simp [truncatedPpiRate_one_one]⟩⟩
  rw [truncatedPpiRate_one_zero_of_lt hp.1]
  split_ifs with h0
  · rw [le_antisymm h0 hx.1]
  · rfl

/-- Endpoint agreement at $\gamma = 1$: `truncatedPpiRate M η ξ 1` matches `perturbedPpiRate` on
$[0, 1]$ whenever `antiCoordEqProb M ∈ Ioo 0 1`. -/
theorem truncatedPpiRate_one_eq_perturbedPpiRate {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : antiCoordEqProb M ∈ Ioo (0 : ℝ) 1) (η ξ : ℝ) (i j : Fin 2) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    truncatedPpiRate M η ξ 1 i j x = perturbedPpiRate M η ξ i j x := by
  revert i j; simp only [Fin.forall_fin_two]
  refine ⟨⟨by simp [truncatedPpiRate_zero_zero], ?_⟩,
    ⟨truncatedPpiRate_one_zero_of_le hp.2.le η ξ x, by simp [truncatedPpiRate_one_one]⟩⟩
  rw [truncatedPpiRate_zero_one_of_le hp.2.le]
  split_ifs with h1
  · rfl
  · rw [le_antisymm hx.2 (not_lt.mp h1)]

/-- For any anti-coordination matrix $M$, $\eta, \xi > 0$, and $\gamma \in [0, 1] \setminus \{p\}$,
`truncatedPpiRate M η ξ γ` forms an imitative revision protocol for $M$. -/
theorem isImitativeProtocol_truncatedPpiRate {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {η ξ γ : ℝ} (hη : 0 < η) (hξ : 0 < ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγne : γ ≠ antiCoordEqProb M) :
    IsImitativeProtocol M (truncatedPpiRate M η ξ γ) := by
  have hppi := isImitativeProtocol_perturbedPpiRate M hη hξ
  have hγ_mem : γ ∈ Icc (0 : ℝ) 1 := ⟨hγ0, hγ1⟩
  have hK : 0 < (M 0 1 - M 1 1) / antiCoordEqProb M :=
    div_pos (sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2) (antiCoordEqProb_mem_Ioo hM).1
  rw [isImitativeProtocol_iff_of_isAntiCoordMatrix hM]
  rcases lt_or_gt_of_ne hγne with hγ_lt | hγ_gt
  · refine ⟨fun i j x hx ↦ ?_, fun i j ↦ ?_, fun x _ ↦ ?_⟩
    · revert i j; simp only [Fin.forall_fin_two]
      refine ⟨⟨by simp, by rw [truncatedPpiRate_zero_one_of_lt hγ_lt]; exact hppi.nonneg 0 1 hx⟩,
        ⟨?_, by simp⟩⟩
      rw [truncatedPpiRate_one_zero_of_lt hγ_lt]; split_ifs
      exacts [hppi.nonneg 1 0 hγ_mem, hppi.nonneg 1 0 hx]
    · revert i j; simp only [Fin.forall_fin_two]
      refine ⟨⟨⟨0, fun _ _ _ _ ↦ by simp⟩, ?_⟩, ⟨?_, ⟨0, fun _ _ _ _ ↦ by simp⟩⟩⟩
      · obtain ⟨K, hK_lip⟩ := hppi.lipschitzOnWith 0 1
        exact ⟨K, fun x hx y hy ↦ by
          simp only [truncatedPpiRate_zero_one_of_lt hγ_lt]; exact hK_lip hx hy⟩
      · obtain ⟨K, hK_lip⟩ := hppi.lipschitzOnWith 1 0
        exact ⟨K, fun x hx y hy ↦ by
          simp only [truncatedPpiRate_one_zero_of_lt hγ_lt]
          exact lipschitzOnWith_max_clamp hγ_mem hK_lip hx hy⟩
    · rw [truncatedPpiRate_zero_one_of_lt hγ_lt, truncatedPpiRate_one_zero_of_lt hγ_lt,
        perturbedPpiRate_zero_one_eq hM, perturbedPpiRate_one_zero_eq hM,
        perturbedPpiRate_one_zero_eq hM]
      refine ⟨fun hxp ↦ ?_, fun heq ↦ ?_, fun hpx ↦ ?_⟩
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hxp.le)), mul_zero]
        split_ifs
        · exact mul_pos hξ (lt_max_of_lt_left (mul_pos hK (sub_pos.mpr hγ_lt)))
        · exact mul_pos hξ (lt_max_of_lt_left (mul_pos hK (sub_pos.mpr hxp)))
      · subst heq
        simp only [not_le.mpr hγ_lt, ↓reduceIte, sub_self, mul_zero, max_self]
      · simp only [not_le.mpr (hγ_lt.trans hpx), ↓reduceIte,
          max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hpx.le)), mul_zero]
        exact mul_pos hη (lt_max_of_lt_left (mul_pos hK (sub_pos.mpr hpx)))
  · refine ⟨fun i j x hx ↦ ?_, fun i j ↦ ?_, fun x _ ↦ ?_⟩
    · revert i j; simp only [Fin.forall_fin_two]
      refine ⟨⟨by simp, ?_⟩,
        ⟨by rw [truncatedPpiRate_one_zero_of_le hγ_gt.le]; exact hppi.nonneg 1 0 hx, by simp⟩⟩
      rw [truncatedPpiRate_zero_one_of_le hγ_gt.le]; split_ifs
      exacts [hppi.nonneg 0 1 hx, hppi.nonneg 0 1 hγ_mem]
    · revert i j; simp only [Fin.forall_fin_two]
      refine ⟨⟨⟨0, fun _ _ _ _ ↦ by simp⟩, ?_⟩, ⟨?_, ⟨0, fun _ _ _ _ ↦ by simp⟩⟩⟩
      · obtain ⟨K, hK_lip⟩ := hppi.lipschitzOnWith 0 1
        exact ⟨K, fun x hx y hy ↦ by
          simp only [truncatedPpiRate_zero_one_of_le hγ_gt.le]
          exact lipschitzOnWith_min_clamp hγ_mem hK_lip hx hy⟩
      · obtain ⟨K, hK_lip⟩ := hppi.lipschitzOnWith 1 0
        exact ⟨K, fun x hx y hy ↦ by
          simp only [truncatedPpiRate_one_zero_of_le hγ_gt.le]; exact hK_lip hx hy⟩
    · rw [truncatedPpiRate_zero_one_of_le hγ_gt.le, truncatedPpiRate_one_zero_of_le hγ_gt.le,
        perturbedPpiRate_zero_one_eq hM, perturbedPpiRate_zero_one_eq hM,
        perturbedPpiRate_one_zero_eq hM]
      refine ⟨fun hxp ↦ ?_, fun heq ↦ ?_, fun hpx ↦ ?_⟩
      · simp only [hxp.trans hγ_gt, ↓reduceIte,
          max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hxp.le)), mul_zero]
        exact mul_pos hξ (lt_max_of_lt_left (mul_pos hK (sub_pos.mpr hxp)))
      · subst heq
        simp only [hγ_gt, ↓reduceIte, sub_self, mul_zero, max_self]
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hpx.le)), mul_zero]
        split_ifs
        · exact mul_pos hη (lt_max_of_lt_left (mul_pos hK (sub_pos.mpr hpx)))
        · exact mul_pos hη (lt_max_of_lt_left (mul_pos hK (sub_pos.mpr hγ_gt)))

/-- Piecewise closed form of `imitUpdateMap (truncatedPpiRate M η ξ γ) δ x` when $\gamma < p$. -/
theorem imitUpdateMap_truncatedPpiRate_of_lt {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {γ : ℝ} (hγ : γ < antiCoordEqProb M) (η ξ δ x : ℝ) :
    let p := antiCoordEqProb M
    let bd := M 0 1 - M 1 1
    imitUpdateMap (truncatedPpiRate M η ξ γ) δ x =
      if x ≤ γ then x * (1 + δ * ξ * (bd / p) * (1 - x) * (p - γ))
      else imitUpdateMap (perturbedPpiRate M η ξ) δ x := by
  have hK : 0 < (M 0 1 - M 1 1) / antiCoordEqProb M :=
    div_pos (sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2) (antiCoordEqProb_mem_Ioo hM).1
  rw [imitUpdateMap_def, truncatedPpiRate_one_zero_of_lt hγ, truncatedPpiRate_zero_one_of_lt hγ]
  split_ifs with hx
  · rw [perturbedPpiRate_one_zero_eq hM, perturbedPpiRate_zero_one_eq hM,
      max_eq_left (mul_nonneg hK.le (sub_nonneg.mpr hγ.le)),
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr (hx.trans hγ.le))),
      mul_zero, sub_zero]
    ring
  · exact (imitUpdateMap_def (perturbedPpiRate M η ξ) δ x).symm

/-- Piecewise closed form of `imitUpdateMap (truncatedPpiRate M η ξ γ) δ x` when $p < \gamma$. -/
theorem imitUpdateMap_truncatedPpiRate_of_gt {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {γ : ℝ} (hγ : antiCoordEqProb M < γ) (η ξ δ x : ℝ) :
    let p := antiCoordEqProb M
    let bd := M 0 1 - M 1 1
    imitUpdateMap (truncatedPpiRate M η ξ γ) δ x =
      if x < γ then imitUpdateMap (perturbedPpiRate M η ξ) δ x
      else x * (1 - δ * η * (bd / p) * (1 - x) * (γ - p)) := by
  have hK : 0 < (M 0 1 - M 1 1) / antiCoordEqProb M :=
    div_pos (sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2) (antiCoordEqProb_mem_Ioo hM).1
  rw [imitUpdateMap_def, truncatedPpiRate_one_zero_of_le hγ.le,
    truncatedPpiRate_zero_one_of_le hγ.le]
  split_ifs with hx
  · exact (imitUpdateMap_def (perturbedPpiRate M η ξ) δ x).symm
  · have hpx : antiCoordEqProb M ≤ x := hγ.le.trans (not_lt.mp hx)
    rw [perturbedPpiRate_one_zero_eq hM, perturbedPpiRate_zero_one_eq hM,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hpx)),
      max_eq_left (mul_nonneg hK.le (sub_nonneg.mpr hγ.le)), mul_zero, zero_sub]
    ring

end TruncatedPpiProtocol

/-! ### Section 6 (Part 2): Extended parameter domains $\Delta^*_p$ and $\Gamma^*_p$ -/

section ExtendedParameterDomains

/-- Extended parameter domain $\Delta^*_p$ of triples $(\eta, \xi, \delta) \in (0, \infty)^2 \times
(0, 1]$ with $\eta \le \frac{4}{p(2 - 2p - p^2)(M_{01} - M_{11})}$ and
$\xi \le \frac{4}{p(M_{01} - M_{11})}$. -/
noncomputable def truncatedPpiDelta (M : Matrix (Fin 2) (Fin 2) ℝ) : Set (ℝ × ℝ × ℝ) :=
  let p := antiCoordEqProb M
  let bd := M 0 1 - M 1 1
  {t | 0 < t.1 ∧ t.1 ≤ 4 / (p * (2 - 2 * p - p ^ 2) * bd) ∧
       0 < t.2.1 ∧ t.2.1 ≤ 4 / (p * bd) ∧
       0 < t.2.2 ∧ t.2.2 ≤ 1}

/-- Definitional equality for `GameTheory.truncatedPpiDelta`. -/
theorem truncatedPpiDelta_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    truncatedPpiDelta M =
      let p := antiCoordEqProb M
      let bd := M 0 1 - M 1 1
      {t | 0 < t.1 ∧ t.1 ≤ 4 / (p * (2 - 2 * p - p ^ 2) * bd) ∧
           0 < t.2.1 ∧ t.2.1 ≤ 4 / (p * bd) ∧
           0 < t.2.2 ∧ t.2.2 ≤ 1} := rfl

/-- Membership characterization for `GameTheory.truncatedPpiDelta`. -/
@[simp, grind =]
theorem mem_truncatedPpiDelta_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ × ℝ × ℝ} :
    t ∈ truncatedPpiDelta M ↔
      0 < t.1 ∧ t.1 ≤ 4 / (antiCoordEqProb M * (2 - 2 * antiCoordEqProb M -
        antiCoordEqProb M ^ 2) * (M 0 1 - M 1 1)) ∧
      0 < t.2.1 ∧ t.2.1 ≤ 4 / (antiCoordEqProb M * (M 0 1 - M 1 1)) ∧
      0 < t.2.2 ∧ t.2.2 ≤ 1 := Iff.rfl

/-- Dual extended parameter domain $\Gamma^*_p$ of triples $(\eta, \xi, \delta) \in (0, \infty)^2
\times (0, 1]$ with $\eta \le \frac{4p}{(1 - p)^2 (M_{01} - M_{11})}$ and
$\xi \le \frac{4p}{(1 - p)^2 (-1 + 4p - p^2)(M_{01} - M_{11})}$. -/
noncomputable def truncatedPpiGamma (M : Matrix (Fin 2) (Fin 2) ℝ) : Set (ℝ × ℝ × ℝ) :=
  let p := antiCoordEqProb M
  let bd := M 0 1 - M 1 1
  {t | 0 < t.1 ∧ t.1 ≤ 4 * p / ((1 - p) ^ 2 * bd) ∧
       0 < t.2.1 ∧ t.2.1 ≤ 4 * p / ((1 - p) ^ 2 * (-1 + 4 * p - p ^ 2) * bd) ∧
       0 < t.2.2 ∧ t.2.2 ≤ 1}

/-- Definitional equality for `GameTheory.truncatedPpiGamma`. -/
theorem truncatedPpiGamma_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    truncatedPpiGamma M =
      let p := antiCoordEqProb M
      let bd := M 0 1 - M 1 1
      {t | 0 < t.1 ∧ t.1 ≤ 4 * p / ((1 - p) ^ 2 * bd) ∧
           0 < t.2.1 ∧ t.2.1 ≤ 4 * p / ((1 - p) ^ 2 * (-1 + 4 * p - p ^ 2) * bd) ∧
           0 < t.2.2 ∧ t.2.2 ≤ 1} := rfl

/-- Membership characterization for `GameTheory.truncatedPpiGamma`. -/
@[simp, grind =]
theorem mem_truncatedPpiGamma_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ × ℝ × ℝ} :
    t ∈ truncatedPpiGamma M ↔
      0 < t.1 ∧ t.1 ≤ 4 * antiCoordEqProb M / ((1 - antiCoordEqProb M) ^ 2 * (M 0 1 - M 1 1)) ∧
      0 < t.2.1 ∧ t.2.1 ≤ 4 * antiCoordEqProb M / ((1 - antiCoordEqProb M) ^ 2 *
        (-1 + 4 * antiCoordEqProb M - antiCoordEqProb M ^ 2) * (M 0 1 - M 1 1)) ∧
      0 < t.2.2 ∧ t.2.2 ≤ 1 := Iff.rfl

private lemma dualMatrix_trunc_bound_eta {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    4 / (antiCoordEqProb (dualMatrix M) * (2 - 2 * antiCoordEqProb (dualMatrix M) -
      antiCoordEqProb (dualMatrix M) ^ 2) * (dualMatrix M 0 1 - dualMatrix M 1 1)) =
      4 * antiCoordEqProb M / ((1 - antiCoordEqProb M) ^ 2 *
        (-1 + 4 * antiCoordEqProb M - antiCoordEqProb M ^ 2) * (M 0 1 - M 1 1)) := by
  obtain ⟨hac, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hp := antiCoordEqProb_mem_Ioo hM
  have hcross := antiCoordEqProb_cross_mul hM
  rw [antiCoordEqProb_dualMatrix hM, dualMatrix_apply, dualMatrix_apply]
  simp only [show (1 - 0 : Fin 2) = 1 by decide, show (1 - 1 : Fin 2) = 0 by decide]
  have hid : 2 - 2 * (1 - antiCoordEqProb M) - (1 - antiCoordEqProb M) ^ 2 =
      -1 + 4 * antiCoordEqProb M - antiCoordEqProb M ^ 2 := by ring
  rw [hid]
  by_cases hzero : -1 + 4 * antiCoordEqProb M - antiCoordEqProb M ^ 2 = 0
  · simp [hzero]
  · field_simp [(by linarith [hp.2] : 1 - antiCoordEqProb M ≠ 0),
      (by linarith : M 0 1 - M 1 1 ≠ 0), (by linarith : M 1 0 - M 0 0 ≠ 0), hzero]
    nlinarith [hcross]

private lemma dualMatrix_trunc_bound_xi {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    4 / (antiCoordEqProb (dualMatrix M) * (dualMatrix M 0 1 - dualMatrix M 1 1)) =
      4 * antiCoordEqProb M / ((1 - antiCoordEqProb M) ^ 2 * (M 0 1 - M 1 1)) := by
  obtain ⟨hac, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hp := antiCoordEqProb_mem_Ioo hM
  have hcross := antiCoordEqProb_cross_mul hM
  rw [antiCoordEqProb_dualMatrix hM, dualMatrix_apply, dualMatrix_apply]
  simp only [show (1 - 0 : Fin 2) = 1 by decide, show (1 - 1 : Fin 2) = 0 by decide]
  field_simp [(by linarith [hp.2] : 1 - antiCoordEqProb M ≠ 0),
    (by linarith : M 0 1 - M 1 1 ≠ 0), (by linarith : M 1 0 - M 0 0 ≠ 0)]
  nlinarith [hcross]

/-- Parameter-domain duality under strategy swap `dualMatrix`:
$(\eta, \xi, \delta) \in \Delta^*_{\widetilde{p}}$ iff $(\xi, \eta, \delta) \in \Gamma^*_p$. -/
theorem truncatedPpiDelta_dualMatrix_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (η ξ δ : ℝ) :
    (η, ξ, δ) ∈ truncatedPpiDelta (dualMatrix M) ↔ (ξ, η, δ) ∈ truncatedPpiGamma M := by
  simp only [mem_truncatedPpiDelta_iff, mem_truncatedPpiGamma_iff,
    dualMatrix_trunc_bound_eta hM, dualMatrix_trunc_bound_xi hM]
  tauto

end ExtendedParameterDomains

/-! ### Section 6 (Part 3): Extremal map and interval self-maps for $p \in (0, 1/2)$ -/

section MaximalAndIntervalMap

private noncomputable def truncMaxBranch (c x p : ℝ) : ℝ :=
  x + c * (x * x * x - (p + 1) * (x * x) + p * x)

private lemma hasDerivAt_truncMaxBranch (c p x : ℝ) :
    HasDerivAt (fun t ↦ truncMaxBranch c t p)
      (1 + c * (3 * x ^ 2 - 2 * (p + 1) * x + p)) x := by
  have hx := hasDerivAt_id x; have hx2 := hx.mul hx
  have hpoly := ((hx2.mul hx).sub (hx2.const_mul (p + 1))).add (hx.const_mul p)
  convert hx.add (hpoly.const_mul c) using 1
  · ext t; simp only [truncMaxBranch, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
  · simp only [Pi.mul_apply, id_eq]; ring

private lemma truncMax_left_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioo (0 : ℝ) (1 / 2)) {δ x : ℝ} (hx : x ≤ antiCoordEqProb M) :
    let p := antiCoordEqProb M
    let γ := p + p ^ 2 / 2
    let η := 4 / (p * (2 - 2 * p - p ^ 2) * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    imitUpdateMap (truncatedPpiRate M η ξ γ) δ x = truncMaxBranch (4 * δ / p ^ 2) x p := by
  obtain ⟨_, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  dsimp only
  have hpg : antiCoordEqProb M < antiCoordEqProb M + antiCoordEqProb M ^ 2 / 2 := by
    nlinarith [hp.1]
  rw [imitUpdateMap_truncatedPpiRate_of_gt hM hpg]
  simp only [lt_of_le_of_lt hx hpg, ↓reduceIte, imitUpdateMap_perturbedPpiRate_eq hM]
  dsimp only [truncMaxBranch]
  split_ifs with hlt
  · field_simp [(by linarith : M 0 1 - M 1 1 ≠ 0), hp.1.ne']; ring
  · rw [le_antisymm hx (not_lt.mp hlt)]; ring

private lemma truncMax_mid_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioo (0 : ℝ) (1 / 2)) {δ x : ℝ}
    (hpx : antiCoordEqProb M ≤ x) (hxγ : x ≤ antiCoordEqProb M + antiCoordEqProb M ^ 2 / 2) :
    let p := antiCoordEqProb M
    let γ := p + p ^ 2 / 2
    let η := 4 / (p * (2 - 2 * p - p ^ 2) * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    imitUpdateMap (truncatedPpiRate M η ξ γ) δ x =
      truncMaxBranch (4 * δ / (p ^ 2 * (2 - 2 * p - p ^ 2))) x p := by
  obtain ⟨_, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  dsimp only
  have hpg : antiCoordEqProb M < antiCoordEqProb M + antiCoordEqProb M ^ 2 / 2 := by
    nlinarith [hp.1]
  have hc_pos : 0 < 2 - 2 * antiCoordEqProb M - antiCoordEqProb M ^ 2 := by nlinarith [hp.1, hp.2]
  rw [imitUpdateMap_truncatedPpiRate_of_gt hM hpg]
  dsimp only [truncMaxBranch]
  split_ifs with hlt
  · rw [imitUpdateMap_perturbedPpiRate_eq hM]
    simp only [not_lt.mpr hpx, ↓reduceIte]
    field_simp [(by linarith : M 0 1 - M 1 1 ≠ 0), hp.1.ne', hc_pos.ne']; ring
  · rw [le_antisymm hxγ (not_lt.mp hlt)]
    field_simp [(by linarith : M 0 1 - M 1 1 ≠ 0), hp.1.ne', hc_pos.ne']; ring

private lemma truncMax_right_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioo (0 : ℝ) (1 / 2)) {δ x : ℝ}
    (hxγ : antiCoordEqProb M + antiCoordEqProb M ^ 2 / 2 ≤ x) :
    let p := antiCoordEqProb M
    let γ := p + p ^ 2 / 2
    let η := 4 / (p * (2 - 2 * p - p ^ 2) * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    imitUpdateMap (truncatedPpiRate M η ξ γ) δ x =
      x * (1 - 2 * δ / (2 - 2 * p - p ^ 2) * (1 - x)) := by
  obtain ⟨_, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  dsimp only
  have hpg : antiCoordEqProb M < antiCoordEqProb M + antiCoordEqProb M ^ 2 / 2 := by
    nlinarith [hp.1]
  have hc_pos : 0 < 2 - 2 * antiCoordEqProb M - antiCoordEqProb M ^ 2 := by nlinarith [hp.1, hp.2]
  rw [imitUpdateMap_truncatedPpiRate_of_gt hM hpg]
  split_ifs with hlt
  · exact absurd hxγ hlt.not_ge
  · field_simp [(by linarith : M 0 1 - M 1 1 ≠ 0), hp.1.ne', hc_pos.ne']; ring

private lemma deriv_truncMax_mid_eq (C p x : ℝ) (hp : p ≠ 0) (hC : C ≠ 0) :
    1 + 4 * 1 / (p ^ 2 * C) * (3 * x ^ 2 - 2 * (p + 1) * x + p) =
      (12 * x ^ 2 - 8 * (p + 1) * x + p ^ 2 * C + 4 * p) / (p ^ 2 * C) := by
  field_simp [hp, hC]; ring

private lemma deriv_truncMax_right_eq (C p x : ℝ) (hC : C ≠ 0) (hCp : C = 2 - 2 * p - p ^ 2) :
    1 * (1 - 2 * 1 / C * (1 - x)) + x * (2 / C) = (4 * x - 2 * p - p ^ 2) / C := by
  field_simp [hC]; rw [hCp]; ring

/-- **Extremal truncated PPI map**: for an anti-coordination matrix $M$ with interior Nash
equilibrium $p \in (0, 1/2)$, truncation level $\gamma = p + p^2 / 2$, and maximal multipliers
$\eta = \frac{4}{p(2 - 2p - p^2)(M_{01} - M_{11})}$, $\xi = \frac{4}{p(M_{01} - M_{11})}$ at
$\delta = 1$, `imitUpdateMap (truncatedPpiRate M η ξ γ) 1` maps $[0, 1]$ continuously onto $[0, 1]$
as a bimodal map with local maximum $1$ at $p / 2$ and local minimum $0$ at $\gamma$. -/
theorem truncatedPpiMax_properties {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioo (0 : ℝ) (1 / 2)) :
    let p := antiCoordEqProb M
    let γ := p + p ^ 2 / 2
    let η := 4 / (p * (2 - 2 * p - p ^ 2) * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    let F_max := imitUpdateMap (truncatedPpiRate M η ξ γ) 1
    F_max '' Icc 0 1 = Icc 0 1 ∧ ContinuousOn F_max (Icc 0 1) ∧
    StrictMonoOn F_max (Icc 0 (p / 2)) ∧ StrictAntiOn F_max (Icc (p / 2) γ) ∧
    StrictMonoOn F_max (Icc γ 1) ∧ IsLocalMax F_max (p / 2) ∧ F_max (p / 2) = 1 ∧
    IsLocalMin F_max γ ∧ F_max γ = 0 := by
  intro p γ η ξ F_max
  obtain ⟨_, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hp_pos : 0 < p := hp.1; have hp_lt_half : p < 1 / 2 := hp.2
  have hc_pos : 0 < 2 - 2 * p - p ^ 2 := by nlinarith
  have hpg : p < γ := by dsimp only [γ]; nlinarith
  have hγ1 : γ < 1 := by dsimp only [γ]; nlinarith
  have hbd_pos : 0 < M 0 1 - M 1 1 := sub_pos.mpr hdb
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hξ_pos : 0 < ξ := by dsimp only [ξ]; positivity
  have hcont : ContinuousOn F_max (Icc 0 1) :=
    continuousOn_imitUpdateMap_Icc (isImitativeProtocol_truncatedPpiRate hM hη_pos hξ_pos
      (by linarith) hγ1.le hpg.ne') 1
  have hF_left : ∀ x : ℝ, x ≤ p → F_max x = truncMaxBranch (4 * 1 / p ^ 2) x p := fun x hx ↦
    truncMax_left_eq hM hp hx
  have hF_mid : ∀ x : ℝ, p ≤ x → x ≤ γ →
      F_max x = truncMaxBranch (4 * 1 / (p ^ 2 * (2 - 2 * p - p ^ 2))) x p := fun x h1 h2 ↦
    truncMax_mid_eq hM hp h1 h2
  have hF_right : ∀ x : ℝ, γ ≤ x →
      F_max x = x * (1 - 2 * 1 / (2 - 2 * p - p ^ 2) * (1 - x)) := fun x hx ↦
    truncMax_right_eq hM hp hx
  let dL : ℝ → ℝ := fun x ↦ 12 * (x - p / 2) * (x - (p + 4) / 6) / p ^ 2
  have hdL : ∀ x : ℝ, HasDerivAt (fun t ↦ truncMaxBranch (4 * 1 / p ^ 2) t p) (dL x) x :=
    fun x ↦ by
      convert hasDerivAt_truncMaxBranch (4 * 1 / p ^ 2) p x using 1
      dsimp only [dL]; field_simp [hp_pos.ne']; ring
  let Q : ℝ → ℝ := fun x ↦ 12 * x ^ 2 - 8 * (p + 1) * x + p ^ 2 * (2 - 2 * p - p ^ 2) + 4 * p
  let dM : ℝ → ℝ := fun x ↦ Q x / (p ^ 2 * (2 - 2 * p - p ^ 2))
  have hdM : ∀ x : ℝ, HasDerivAt
      (fun t ↦ truncMaxBranch (4 * 1 / (p ^ 2 * (2 - 2 * p - p ^ 2))) t p) (dM x) x :=
    fun x ↦ (hasDerivAt_truncMaxBranch (4 * 1 / (p ^ 2 * (2 - 2 * p - p ^ 2))) p x).congr_deriv
      (deriv_truncMax_mid_eq (2 - 2 * p - p ^ 2) p x hp_pos.ne' hc_pos.ne')
  let gR : ℝ → ℝ := fun x ↦ x * (1 - 2 * 1 / (2 - 2 * p - p ^ 2) * (1 - x))
  let dR : ℝ → ℝ := fun x ↦ (4 * x - 2 * p - p ^ 2) / (2 - 2 * p - p ^ 2)
  have hdR : ∀ x : ℝ, HasDerivAt gR (dR x) x := fun x ↦ by
    have hx := hasDerivAt_id x
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * 1 / (2 - 2 * p - p ^ 2) * (1 - t))
        (2 / (2 - 2 * p - p ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * 1 / (2 - 2 * p - p ^ 2) * (1 - t))
          (-(2 / (2 - 2 * p - p ^ 2))) x := by
        simpa using (((hasDerivAt_const x (1 : ℝ)).sub hx).const_mul
          (2 * 1 / (2 - 2 * p - p ^ 2))).congr_deriv (by ring)
      exact ((hasDerivAt_const x (1 : ℝ)).sub h1).congr_deriv (by ring)
    exact (hx.mul hlin).congr_deriv (by
      dsimp only [dR, id_eq]; exact deriv_truncMax_right_eq (2 - 2 * p - p ^ 2) p x hc_pos.ne' rfl)
  have hmono_L1 : StrictMonoOn F_max (Icc 0 (p / 2)) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (hcont.mono (Icc_subset_Icc le_rfl (by linarith [hγ1])))
      (fun x hx ↦ hF_left x (by linarith [hx.2])) (fun x _ ↦ hdL x) fun x hx ↦
      div_pos (mul_pos_of_neg_of_neg (by nlinarith [hx.2]) (by linarith [hx.2, hp_lt_half]))
        (sq_pos_of_pos hp_pos)
  have hanti_L2 : StrictAntiOn F_max (Icc (p / 2) p) :=
    strictAntiOn_Icc_of_hasDerivAt_neg (hcont.mono (Icc_subset_Icc (by linarith) (by linarith)))
      (fun x hx ↦ hF_left x hx.2.le) (fun x _ ↦ hdL x) fun x hx ↦ div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by nlinarith [hx.1]) (by linarith [hx.2, hp_lt_half]))
        (sq_pos_of_pos hp_pos)
  have hQp : Q p < 0 := by
    have hfac : Q p = -p * ((1 - p) * (4 - 2 * p) + p ^ 3) := by dsimp only [Q]; ring
    rw [hfac]; nlinarith [sq_nonneg p]
  have hQγ : Q γ < 0 := by
    have hfac : Q γ = 2 * p * (p ^ 3 + 3 * p ^ 2 + p - 2) := by dsimp only [Q, γ]; ring
    rw [hfac]; nlinarith [sq_nonneg p]
  have hanti_M : StrictAntiOn F_max (Icc p γ) :=
    strictAntiOn_Icc_of_hasDerivAt_neg (hcont.mono (Icc_subset_Icc hp_pos.le hγ1.le))
      (fun x hx ↦ hF_mid x hx.1.le hx.2.le) (fun x _ ↦ hdM x) fun x hx ↦ by
        refine div_neg_of_neg_of_pos ?_ (mul_pos (sq_pos_of_pos hp_pos) hc_pos)
        have hconv : (γ - x) * Q p + (x - p) * Q γ - (γ - p) * Q x =
            12 * (γ - p) * (x - p) * (γ - x) := by dsimp only [Q]; ring
        have hpos_rhs : 0 < 12 * (γ - p) * (x - p) * (γ - x) :=
          mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hpg)) (sub_pos.mpr hx.1))
            (sub_pos.mpr hx.2)
        have h1 : (γ - x) * Q p ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2.le) hQp.le
        have h2 : (x - p) * Q γ < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) hQγ
        nlinarith [hpg]
  have hanti_full : StrictAntiOn F_max (Icc (p / 2) γ) := strictAntiOn_Icc_trans hanti_L2 hanti_M
  have hmono_R : StrictMonoOn F_max (Icc γ 1) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun x hx ↦ hF_right x hx.1.le) (fun x _ ↦ hdR x) fun x hx ↦
      div_pos (by dsimp only [γ] at hx; nlinarith [hx.1]) hc_pos
  have hlmax_zl : IsLocalMax F_max (p / 2) :=
    isLocalMax_of_strictMonoOn_strictAntiOn (by linarith) (by linarith [hpg]) hmono_L1 hanti_full
  have hF_zl : F_max (p / 2) = 1 := by
    rw [hF_left (p / 2) (by linarith), truncMaxBranch]; field_simp [hp_pos.ne']; ring
  have hlmin_γ : IsLocalMin F_max γ :=
    isLocalMin_of_strictAntiOn_strictMonoOn (by linarith [hpg]) hγ1 hanti_full hmono_R
  have hF_γ : F_max γ = 0 := by
    rw [hF_right γ le_rfl]; dsimp only [γ]
    rw [show 2 * 1 / (2 - 2 * p - p ^ 2) * (1 - (p + p ^ 2 / 2)) =
      (2 - 2 * p - p ^ 2) / (2 - 2 * p - p ^ 2) by ring, div_self hc_pos.ne']; ring
  have himg : F_max '' Icc 0 1 = Icc 0 1 := by
    have hF0 : F_max 0 = 0 := by rw [hF_left 0 hp_pos.le, truncMaxBranch]; ring
    have hF1 : F_max 1 = 1 := by rw [hF_right 1 hγ1.le]; ring
    have hmaps : MapsTo F_max (Icc 0 1) (Icc 0 1) := fun x hx ↦ by
      rcases le_total x (p / 2) with h1 | h1
      · exact ⟨hF0 ▸ hmono_L1.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hx.1, h1⟩ hx.1,
          hF_zl ▸ hmono_L1.monotoneOn ⟨hx.1, h1⟩ ⟨by linarith, le_rfl⟩ h1⟩
      · rcases le_total x γ with h2 | h2
        · exact ⟨hF_γ ▸ hanti_full.antitoneOn ⟨h1, h2⟩ ⟨by linarith [hpg], le_rfl⟩ h2,
            hF_zl ▸ hanti_full.antitoneOn ⟨le_rfl, by linarith [hpg]⟩ ⟨h1, h2⟩ h1⟩
        · exact ⟨hF_γ ▸ hmono_R.monotoneOn ⟨le_rfl, hγ1.le⟩ ⟨h2, hx.2⟩ h2,
            hF1 ▸ hmono_R.monotoneOn ⟨h2, hx.2⟩ ⟨hγ1.le, le_rfl⟩ hx.2⟩
    have hiv := intermediate_value_Icc zero_le_one hcont
    rw [hF0, hF1] at hiv
    exact Subset.antisymm (mapsTo_iff_image_subset.mp hmaps) hiv
  exact ⟨himg, hcont, hmono_L1, hanti_full, hmono_R, hlmax_zl, hF_zl, hlmin_γ, hF_γ⟩

/-- **Truncated PPI interval self-map**: for any $2 \times 2$ anti-coordination matrix $M$ with
$p \in (0, 1/2)$, truncation level $\gamma = p + p^2 / 2$, and $(\eta, \xi, \delta) \in \Delta^*_p$,
`imitUpdateMap (truncatedPpiRate M η ξ γ) δ` maps $[0, 1]$ continuously onto $[0, 1]$. -/
theorem truncatedPpi_interval_map {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioo (0 : ℝ) (1 / 2)) {η ξ δ : ℝ}
    (ht : (η, ξ, δ) ∈ truncatedPpiDelta M) :
    let γ := antiCoordEqProb M + antiCoordEqProb M ^ 2 / 2
    imitUpdateMap (truncatedPpiRate M η ξ γ) δ '' Icc 0 1 = Icc 0 1 ∧
    MapsTo (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) (Icc 0 1) ∧
    ContinuousOn (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) := by
  rw [mem_truncatedPpiDelta_iff] at ht; dsimp only at ht
  obtain ⟨hη_pos, hη_le, hξ_pos, hξ_le, hδ_pos, hδ_le⟩ := ht
  obtain ⟨himg_max, _, _⟩ := truncatedPpiMax_properties hM hp
  set p := antiCoordEqProb M; set γ := p + p ^ 2 / 2; set bd := M 0 1 - M 1 1
  set η_max := 4 / (p * (2 - 2 * p - p ^ 2) * bd); set ξ_max := 4 / (p * bd)
  have hpg : p < γ := by dsimp only [γ]; nlinarith [hp.1]
  have hγ1 : γ < 1 := by dsimp only [γ]; nlinarith [hp.1, hp.2]
  have hK : 0 < bd / p := div_pos (sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2) hp.1
  have hmaps : MapsTo (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) (Icc 0 1) := by
    intro x hx
    have hFmax_mem : imitUpdateMap (truncatedPpiRate M η_max ξ_max γ) 1 x ∈ Icc (0 : ℝ) 1 := by
      rw [← himg_max]; exact mem_image_of_mem _ hx
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    rw [imitUpdateMap_truncatedPpiRate_of_gt hM hpg] at hFmax_mem ⊢
    rcases lt_or_ge x p with hxp | hpx
    · have hxg : x < γ := hxp.trans hpg
      simp only [hxg, ↓reduceIte] at hFmax_mem ⊢
      rw [imitUpdateMap_perturbedPpiRate_eq hM] at hFmax_mem ⊢
      have hxp' : x < antiCoordEqProb M := hxp
      simp only [hxp', ↓reduceIte] at hFmax_mem ⊢
      have hfac := mul_nonneg (mul_nonneg (mul_nonneg hx.1 hK.le) h1x) (sub_nonneg.mpr hxp.le)
      have h1 := mul_nonneg (mul_nonneg hδ_pos.le hξ_pos.le) hfac
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hδ_le hξ_le hξ_pos.le zero_le_one) hfac
      rw [show x * (1 + δ * ξ * (bd / p) * (1 - x) * (p - x)) =
        x + δ * ξ * (x * (bd / p) * (1 - x) * (p - x)) by ring]
      rw [show x * (1 + 1 * ξ_max * ((M 0 1 - M 1 1) / antiCoordEqProb M) * (1 - x) *
        (antiCoordEqProb M - x)) = x + 1 * ξ_max * (x * (bd / p) * (1 - x) * (p - x)) by ring]
        at hFmax_mem
      exact ⟨by linarith [hx.1], by linarith [hFmax_mem.2]⟩
    · have hpx' : ¬ x < antiCoordEqProb M := not_lt.mpr hpx
      rcases lt_or_ge x γ with hxg | hgx
      · simp only [hxg, ↓reduceIte] at hFmax_mem ⊢
        rw [imitUpdateMap_perturbedPpiRate_eq hM] at hFmax_mem ⊢
        simp only [hpx', ↓reduceIte] at hFmax_mem ⊢
        have hfac := mul_nonneg (mul_nonneg (mul_nonneg hx.1 hK.le) h1x) (sub_nonneg.mpr hpx)
        have h1 := mul_nonneg (mul_nonneg hδ_pos.le hη_pos.le) hfac
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hδ_le hη_le hη_pos.le zero_le_one) hfac
        rw [show x * (1 - δ * η * (bd / p) * (1 - x) * (x - p)) =
          x - δ * η * (x * (bd / p) * (1 - x) * (x - p)) by ring]
        rw [show x * (1 - 1 * η_max * ((M 0 1 - M 1 1) / antiCoordEqProb M) * (1 - x) *
          (x - antiCoordEqProb M)) = x - 1 * η_max * (x * (bd / p) * (1 - x) * (x - p)) by ring]
          at hFmax_mem
        exact ⟨by linarith [hFmax_mem.1], by linarith [hx.2]⟩
      · have hxg' : ¬ x < γ := not_lt.mpr hgx
        simp only [hxg', ↓reduceIte] at hFmax_mem ⊢
        have hfac := mul_nonneg (mul_nonneg (mul_nonneg hx.1 hK.le) h1x) (sub_nonneg.mpr hpg.le)
        have h1 := mul_nonneg (mul_nonneg hδ_pos.le hη_pos.le) hfac
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hδ_le hη_le hη_pos.le zero_le_one) hfac
        rw [show x * (1 - δ * η * (bd / p) * (1 - x) * (γ - p)) =
          x - δ * η * (x * (bd / p) * (1 - x) * (γ - p)) by ring]
        rw [show x * (1 - 1 * η_max * ((M 0 1 - M 1 1) / antiCoordEqProb M) * (1 - x) *
          (γ - antiCoordEqProb M)) = x - 1 * η_max * (x * (bd / p) * (1 - x) * (γ - p)) by ring]
          at hFmax_mem
        exact ⟨by linarith [hFmax_mem.1], by linarith [hx.2]⟩
  have hcont := continuousOn_imitUpdateMap_Icc
    (isImitativeProtocol_truncatedPpiRate hM hη_pos hξ_pos (by linarith [hp.1]) hγ1.le hpg.ne') δ
  have hiv := intermediate_value_Icc zero_le_one hcont
  rw [show imitUpdateMap (truncatedPpiRate M η ξ γ) δ 0 = 0 by rw [imitUpdateMap_def]; simp,
    show imitUpdateMap (truncatedPpiRate M η ξ γ) δ 1 = 1 by rw [imitUpdateMap_def]; simp] at hiv
  exact ⟨Subset.antisymm (mapsTo_iff_image_subset.mp hmaps) hiv, hmaps, hcont⟩

end MaximalAndIntervalMap

/-! ### Section 6 (Part 4): Chaos and repelling equilibrium for $p \in (0, 1/2)$ -/

section StepTwoChaos

/-- Explicit step-size threshold
$\delta^*_p = \max\left(\frac{p+1}{p+2}, \frac{1}{4}\left(p^2 + 2p +
\sqrt{\frac{p(p^4 + 10p^3 + 20p^2 - 8p - 16)}{p - 2}}\right)\right)$. -/
noncomputable def truncatedPpiThresholdLtHalf (p : ℝ) : ℝ :=
  max ((p + 1) / (p + 2))
    ((p ^ 2 + 2 * p +
      Real.sqrt (p * (p ^ 4 + 10 * p ^ 3 + 20 * p ^ 2 - 8 * p - 16) / (p - 2))) / 4)

/-- Definitional equality for `GameTheory.truncatedPpiThresholdLtHalf`. -/
theorem truncatedPpiThresholdLtHalf_def (p : ℝ) :
    truncatedPpiThresholdLtHalf p =
      max ((p + 1) / (p + 2))
        ((p ^ 2 + 2 * p +
          Real.sqrt (p * (p ^ 4 + 10 * p ^ 3 + 20 * p ^ 2 - 8 * p - 16) / (p - 2))) / 4) :=
  rfl

private lemma trunc_threshold_id_aux (p C δ : ℝ) (hp2 : p - 2 ≠ 0) (h2p : 2 - p ≠ 0)
    (hC : C ≠ 0) (hCp : C = 2 - 2 * p - p ^ 2) :
    (4 * δ - (p ^ 2 + 2 * p)) ^ 2 -
        p * (p ^ 4 + 10 * p ^ 3 + 20 * p ^ 2 - 8 * p - 16) / (p - 2) =
      16 * C / (2 - p) * (C / 2 - (1 + 2 * δ / C) * ((2 - p) / 2 * (1 - δ))) := by
  field_simp [hp2, h2p, hC]; rw [hCp]; ring

private lemma trunc_threshold_discriminant_props {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    let C := 2 - 2 * p - p ^ 2
    let D := p * (p ^ 4 + 10 * p ^ 3 + 20 * p ^ 2 - 8 * p - 16) / (p - 2)
    0 < D ∧ D < (2 + C) ^ 2 ∧
    ∀ δ : ℝ, (4 * δ - (p ^ 2 + 2 * p)) ^ 2 - D =
      16 * C / (2 - p) * (C / 2 - (1 + 2 * δ / C) * ((2 - p) / 2 * (1 - δ))) := by
  have hp_pos : 0 < p := hp.1
  have h2p : 0 < 2 - p := by linarith [hp.2]
  have hC : 0 < 2 - 2 * p - p ^ 2 := by nlinarith [hp.1, hp.2]
  let C := 2 - 2 * p - p ^ 2
  let D := p * (p ^ 4 + 10 * p ^ 3 + 20 * p ^ 2 - 8 * p - 16) / (p - 2)
  have hD_eq : D = (2 - C) ^ 2 + 8 * p * (p + 1) * C / (2 - p) := by
    dsimp only [D, C]; field_simp [(by linarith : p - 2 ≠ 0), h2p.ne']; ring
  have hdiff : (2 + C) ^ 2 - D = 8 * C ^ 2 / (2 - p) := by
    dsimp only [D, C]; field_simp [(by linarith : p - 2 ≠ 0), h2p.ne']; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hdiff_pos : 0 < 8 * C ^ 2 / (2 - p) := by positivity
  exact ⟨hD_pos, by change D < (2 + C) ^ 2; linarith, fun δ ↦
    trunc_threshold_id_aux p (2 - 2 * p - p ^ 2) δ (by linarith) h2p.ne' hC.ne' rfl⟩

/-- For every $p \in (0, 1/2)$, the threshold `truncatedPpiThresholdLtHalf p` lies strictly in
$(0, 1)$. -/
theorem truncatedPpiThresholdLtHalf_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    truncatedPpiThresholdLtHalf p ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hD_pos, hD_lt, _⟩ := trunc_threshold_discriminant_props hp
  have hC_pos : 0 < 2 - 2 * p - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hsqrt_lt :
      Real.sqrt (p * (p ^ 4 + 10 * p ^ 3 + 20 * p ^ 2 - 8 * p - 16) / (p - 2)) <
        4 - p ^ 2 - 2 * p := by
    have h2C : 2 + (2 - 2 * p - p ^ 2) = 4 - p ^ 2 - 2 * p := by ring
    rw [← h2C]
    simpa [Real.sqrt_sq (by linarith [hC_pos] : 0 ≤ 2 + (2 - 2 * p - p ^ 2))] using
      Real.sqrt_lt_sqrt hD_pos.le hD_lt
  rw [truncatedPpiThresholdLtHalf_def]
  exact ⟨lt_of_lt_of_le (div_pos (by linarith [hp.1]) (by linarith [hp.1])) (le_max_left _ _),
    max_lt ((div_lt_one (by linarith [hp.1])).mpr (by linarith)) (by linarith)⟩

private lemma hasDerivWithinAt_truncMax_branch {F : ℝ → ℝ} {p c L : ℝ} {s : Set ℝ}
    (hs_not : p ∉ s) (hFp : F p = p) (hF : ∀ x ∈ s, F x = truncMaxBranch c x p)
    (hL : 1 - c * p * (1 - p) = L) : HasDerivWithinAt F L s p := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self hs_not]
  let g : ℝ → ℝ := fun x ↦ 1 - c * x * (1 - x)
  have hg_cont : ContinuousAt g p := by dsimp only [g]; fun_prop
  have hg_tend : Tendsto g (𝓝[s] p) (𝓝 L) := by
    convert hg_cont.tendsto.mono_left nhdsWithin_le_nhds using 2; exact hL.symm
  refine hg_tend.congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ ?_)
  have hne : x ≠ p := fun h ↦ hs_not (h ▸ hx)
  rw [slope_def_field, hFp, hF x hx]; dsimp only [g, truncMaxBranch]
  field_simp [sub_ne_zero.mpr hne]; ring

/-- For any $2 \times 2$ anti-coordination matrix $M$ with $p \in (0, 1/2)$, truncation level
$\gamma = p + p^2 / 2$, and maximal multipliers
$\eta = \frac{4}{p(2 - 2p - p^2)(M_{01} - M_{11})}$, $\xi = \frac{4}{p(M_{01} - M_{11})}$, every
$\delta \in (\mathrm{truncatedPpiThresholdLtHalf}(p), 1]$ yields a continuous interval self-map
of $[0, 1]$ with periodic orbits of every minimal period $n \ge 1$, Li--Yorke chaos on $[0, 1]$,
topological entropy at least $(\log 2) / 3$, and repelling interior Nash equilibrium $p$. -/
theorem prop_truncatedPPI_chaos_lt_half {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioo (0 : ℝ) (1 / 2)) :
    let p := antiCoordEqProb M
    let γ := p + p ^ 2 / 2
    let η := 4 / (p * (2 - 2 * p - p ^ 2) * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    ∀ δ ∈ Ioc (truncatedPpiThresholdLtHalf p) 1,
      MapsTo (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) z = n) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) p := by
  intro p γ η ξ δ hδ
  have hp_pos : 0 < p := hp.1; have hp_lt : p < 1 / 2 := hp.2
  have h1p_pos : 0 < 1 - p := by linarith
  have hC_pos : 0 < 2 - 2 * p - p ^ 2 := by nlinarith
  have h2p_pos : 0 < 2 - p := by linarith
  have hpg : p < γ := by dsimp only [γ]; nlinarith
  have hγ1 : γ < 1 := by dsimp only [γ]; nlinarith
  have hδ_pos : 0 < δ := (truncatedPpiThresholdLtHalf_mem_Ioo hp).1.trans hδ.1
  have hbd_pos : 0 < M 0 1 - M 1 1 := sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hξ_pos : 0 < ξ := by dsimp only [ξ]; positivity
  obtain ⟨_, hmaps, hcont⟩ := truncatedPpi_interval_map hM hp
    ((mem_truncatedPpiDelta_iff).mpr ⟨hη_pos, le_rfl, hξ_pos, le_rfl, hδ_pos, hδ.2⟩)
  let F := imitUpdateMap (truncatedPpiRate M η ξ γ) δ
  let z_l : ℝ := p / 2
  have hδ_1 : (p + 1) / (p + 2) < δ := lt_of_le_of_lt (le_max_left _ _) hδ.1
  have hδ_2 : p * (p + 1) / (2 - p) < δ := by
    have hgap : (p + 1) / (p + 2) - p * (p + 1) / (2 - p) =
        (p + 1) * (2 - 3 * p - p ^ 2) / ((p + 2) * (2 - p)) := by
      field_simp [(by linarith : p + 2 ≠ 0), h2p_pos.ne']; ring
    have hnum : 0 < (p + 1) * (2 - 3 * p - p ^ 2) := by nlinarith
    have hpos : 0 < (p + 1) * (2 - 3 * p - p ^ 2) / ((p + 2) * (2 - p)) :=
      div_pos hnum (mul_pos (by linarith) h2p_pos)
    linarith
  have hδ_3 : (p ^ 2 + 2 * p +
      Real.sqrt (p * (p ^ 4 + 10 * p ^ 3 + 20 * p ^ 2 - 8 * p - 16) / (p - 2))) / 4 < δ :=
    lt_of_le_of_lt (le_max_right _ _) hδ.1
  have hF_γ : F γ < z_l := by
    have hval : F γ = γ * (1 - δ) := by
      dsimp only [F, η, ξ, γ, p]
      rw [truncMax_right_eq hM hp le_rfl]
      rw [show 2 * δ / (2 - 2 * antiCoordEqProb M - antiCoordEqProb M ^ 2) *
          (1 - (antiCoordEqProb M + antiCoordEqProb M ^ 2 / 2)) =
          δ * ((2 - 2 * antiCoordEqProb M - antiCoordEqProb M ^ 2) /
            (2 - 2 * antiCoordEqProb M - antiCoordEqProb M ^ 2)) by ring,
        div_self hC_pos.ne']
      ring
    have hsub_eq : γ * (1 - (p + 1) / (p + 2)) = z_l := by
      dsimp only [γ, z_l]; field_simp [(by linarith : p + 2 ≠ 0)]; ring
    have hγ_pos : 0 < γ := hp_pos.trans hpg
    linarith [mul_lt_mul_of_pos_left (by linarith : 1 - δ < 1 - (p + 1) / (p + 2)) hγ_pos]
  have hF_zl_val : F z_l = p / 2 + δ * (1 - p / 2) := by
    dsimp only [F, η, ξ, γ, p, z_l]
    rw [truncMax_left_eq hM hp (by linarith), truncMaxBranch]
    have hp_ne : antiCoordEqProb M ≠ 0 := hp_pos.ne'
    field_simp [hp_ne]; ring
  have hF_zl : γ < F z_l := by
    have hmul : p * (p + 1) / (2 - p) * (1 - p / 2) = p * (p + 1) / 2 := by
      field_simp [h2p_pos.ne']
    have hlt := mul_lt_mul_of_pos_right hδ_2 (by linarith : 0 < 1 - p / 2)
    dsimp only [γ]; linarith [hF_zl_val]
  have hF_zl_mem : F z_l ∈ Icc γ 1 :=
    ⟨hF_zl.le, (hmaps ⟨by dsimp only [z_l]; linarith, by dsimp only [z_l]; linarith⟩).2⟩
  have hF2_gt : γ < F^[2] z_l := by
    set y := F z_l
    have hy_eq : F y = y * (1 - 2 * δ / (2 - 2 * p - p ^ 2) * (1 - y)) := by
      dsimp only [F, η, ξ, γ, p]; exact truncMax_right_eq hM hp hF_zl_mem.1
    have hy1_eq : 1 - F y = (1 - y) * (1 + 2 * δ / (2 - 2 * p - p ^ 2) * y) := by
      rw [hy_eq]; ring
    have hcoeff_le : 1 + 2 * δ / (2 - 2 * p - p ^ 2) * y ≤ 1 + 2 * δ / (2 - 2 * p - p ^ 2) := by
      have h1 : 2 * δ / (2 - 2 * p - p ^ 2) * y ≤ 2 * δ / (2 - 2 * p - p ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hF_zl_mem.2 (by positivity)
      linarith
    have hbound : 1 - F y ≤ (1 + 2 * δ / (2 - 2 * p - p ^ 2)) * (1 - y) := by
      rw [hy1_eq]; linarith [mul_le_mul_of_nonneg_left hcoeff_le (sub_nonneg.mpr hF_zl_mem.2)]
    obtain ⟨hD_pos, _, hD_id⟩ := trunc_threshold_discriminant_props hp
    have hsqrt_lt : Real.sqrt (p * (p ^ 4 + 10 * p ^ 3 + 20 * p ^ 2 - 8 * p - 16) / (p - 2)) <
        4 * δ - (p ^ 2 + 2 * p) := by linarith [hδ_3]
    have hsqrt_nn :
        0 ≤ Real.sqrt (p * (p ^ 4 + 10 * p ^ 3 + 20 * p ^ 2 - 8 * p - 16) / (p - 2)) :=
      Real.sqrt_nonneg _
    have hD_pos' : 0 ≤ p * (p ^ 4 + 10 * p ^ 3 + 20 * p ^ 2 - 8 * p - 16) / (p - 2) :=
      hD_pos.le
    have hsq : p * (p ^ 4 + 10 * p ^ 3 + 20 * p ^ 2 - 8 * p - 16) / (p - 2) <
        (4 * δ - (p ^ 2 + 2 * p)) ^ 2 := by
      simpa [Real.sq_sqrt hD_pos'] using sq_lt_sq' (by linarith) hsqrt_lt
    have hrhs_pos : 0 < (2 - 2 * p - p ^ 2) / 2 -
        (1 + 2 * δ / (2 - 2 * p - p ^ 2)) * ((2 - p) / 2 * (1 - δ)) := by
      have hmul := hD_id δ
      dsimp only [p] at hsq
      have hpre : 0 < 16 * (2 - 2 * p - p ^ 2) / (2 - p) := by positivity
      nlinarith
    have h1y : 1 - y = (2 - p) / 2 * (1 - δ) := by rw [hF_zl_val]; ring
    have h1γ : 1 - γ = (2 - 2 * p - p ^ 2) / 2 := by dsimp only [γ]; ring
    rw [h1y] at hbound
    change γ < F y; linarith
  obtain ⟨hper, hchaos, hent⟩ := Dynamics.chaos_and_all_periods_of_chaos_cond hcont hmaps
    (by dsimp only [z_l]; linarith) (by dsimp only [z_l, γ]; nlinarith) hγ1.le hF2_gt
    (Or.inl ⟨hF_γ, hF_zl⟩)
  have hFp : F p = p := by
    dsimp only [F, η, ξ, γ, p]; rw [truncMax_left_eq hM hp le_rfl, truncMaxBranch]; ring
  have hL : HasDerivWithinAt F (1 - 4 * δ * (1 - p) / p) (Iio p) p :=
    hasDerivWithinAt_truncMax_branch self_notMem_Iio hFp
      (fun _ hx ↦ truncMax_left_eq hM hp hx.le)
      (by dsimp only [p]; have hp_ne : antiCoordEqProb M ≠ 0 := hp_pos.ne'; field_simp [hp_ne])
  have hR : HasDerivWithinAt F (1 - 4 * δ * (1 - p) / (p * (2 - 2 * p - p ^ 2))) (Ioi p) p := by
    refine (hasDerivWithinAt_truncMax_branch (s := Ioo p γ) (fun h ↦ h.1.ne rfl) hFp
      (fun _ hx ↦ truncMax_mid_eq hM hp hx.1.le hx.2.le) (by
        rw [show 4 * δ / (p ^ 2 * (2 - 2 * p - p ^ 2)) * p * (1 - p) =
          (p * (4 * δ * (1 - p))) / (p * (p * (2 - 2 * p - p ^ 2))) by ring,
          mul_div_mul_left _ _ hp_pos.ne', mul_assoc])).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Iio γ, isOpen_Iio, hpg, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hL_lt : 1 - 4 * δ * (1 - p) / p < -1 := by
    have hstep : p / (2 * (1 - p)) < (p + 1) / (p + 2) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith [sq_nonneg p]
    have h1 : p < 2 * δ * (1 - p) := by
      linarith [(div_lt_iff₀ (by linarith : 0 < 2 * (1 - p))).mp (hstep.trans hδ_1)]
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hp_pos]; linarith
  have hR_lt : 1 - 4 * δ * (1 - p) / (p * (2 - 2 * p - p ^ 2)) < -1 := by
    have hstep : p * (2 - 2 * p - p ^ 2) / (2 * (1 - p)) < (p + 1) / (p + 2) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      have hid : 2 * (1 - p) * (p + 1) - p * (2 - 2 * p - p ^ 2) * (p + 2) =
          2 * (1 - 2 * p) + p ^ 3 * (4 + p) := by ring
      have hpos : 0 < 2 * (1 - 2 * p) + p ^ 3 * (4 + p) := by nlinarith [pow_pos hp_pos 3]
      linarith
    have h1 : p * (2 - 2 * p - p ^ 2) < 2 * δ * (1 - p) := by
      linarith [(div_lt_iff₀ (by linarith : 0 < 2 * (1 - p))).mp (hstep.trans hδ_1)]
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ (mul_pos hp_pos hC_pos)]; linarith
  exact ⟨hmaps, hcont, hper, hchaos, hent,
    Dynamics.isRepellingFixedPtOn_Icc_of_derivWithin_lt_neg_one
      (antiCoordEqProb_mem_Ioo hM) hFp hL hR hL_lt hR_lt⟩

end StepTwoChaos

/-! ### Section 6 (Part 5): Dual regime $p \in (1/2, 1)$, $p = 1/2$, and full-range theorem -/

section DualRegimeAndMainTheorem

/-- Dual-regime truncated PPI update map on $[0, 1]$ with truncation level $\widetilde{\gamma}$
and multipliers $(\eta, \xi)$, agreeing with `perturbedPpiDualMap M η ξ δ` on
$(\widetilde{\gamma}, 1]$. -/
noncomputable def truncatedPpiDualMap (M : Matrix (Fin 2) (Fin 2) ℝ)
    (η ξ γ_tilde δ x : ℝ) : ℝ :=
  let p := antiCoordEqProb M
  let bd := M 0 1 - M 1 1
  if x ≤ γ_tilde then x * (1 + δ * η * (bd / p) * (1 - x) * (p - γ_tilde))
  else perturbedPpiDualMap M η ξ δ x

/-- Definitional equality for `GameTheory.truncatedPpiDualMap`. -/
theorem truncatedPpiDualMap_def (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ γ_tilde δ x : ℝ) :
    truncatedPpiDualMap M η ξ γ_tilde δ x =
      let p := antiCoordEqProb M
      let bd := M 0 1 - M 1 1
      if x ≤ γ_tilde then x * (1 + δ * η * (bd / p) * (1 - x) * (p - γ_tilde))
      else perturbedPpiDualMap M η ξ δ x := rfl

/-- Evaluation of `GameTheory.truncatedPpiDualMap` at $x = 0$. -/
@[simp]
theorem truncatedPpiDualMap_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ γ_tilde δ : ℝ) :
    truncatedPpiDualMap M η ξ γ_tilde δ 0 = 0 := by
  rw [truncatedPpiDualMap_def]; dsimp only
  split_ifs <;> simp [perturbedPpiDualMap_zero]

/-- Evaluation of `GameTheory.truncatedPpiDualMap` at $x = 1$. -/
@[simp]
theorem truncatedPpiDualMap_one (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ γ_tilde δ : ℝ) :
    truncatedPpiDualMap M η ξ γ_tilde δ 1 = 1 := by
  rw [truncatedPpiDualMap_def]; dsimp only
  split_ifs <;> simp [perturbedPpiDualMap_one]

/-- Agreement of `truncatedPpiDualMap M η ξ γ_tilde δ` with
`imitUpdateMap (truncatedPpiRate M ξ η γ_tilde) δ` whenever $\widetilde{\gamma} < p$. -/
theorem truncatedPpiDualMap_eq_imitUpdateMap {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {γ_tilde : ℝ} (hγ : γ_tilde < antiCoordEqProb M)
    (η ξ δ x : ℝ) :
    truncatedPpiDualMap M η ξ γ_tilde δ x =
      imitUpdateMap (truncatedPpiRate M ξ η γ_tilde) δ x := by
  rw [truncatedPpiDualMap_def, imitUpdateMap_truncatedPpiRate_of_lt hM hγ]
  dsimp only; split_ifs with hx
  · rfl
  · exact perturbedPpiDualMap_eq_imitUpdateMap hM η ξ δ x

private lemma imit_truncatedPpiRate_dualMatrix_sym {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {γ_tilde : ℝ} (hγ : γ_tilde < antiCoordEqProb M) (η ξ x : ℝ) :
    truncatedPpiRate M ξ η γ_tilde 1 0 x - truncatedPpiRate M ξ η γ_tilde 0 1 x =
      truncatedPpiRate (dualMatrix M) η ξ (1 - γ_tilde) 0 1 (1 - x) -
        truncatedPpiRate (dualMatrix M) η ξ (1 - γ_tilde) 1 0 (1 - x) := by
  have hM' := isAntiCoordMatrix_dualMatrix hM
  have hγ' : antiCoordEqProb (dualMatrix M) < 1 - γ_tilde := by
    rw [antiCoordEqProb_dualMatrix hM]; linarith
  have h01 : ∀ y : ℝ, perturbedPpiRate M ξ η 0 1 y =
      perturbedPpiRate (dualMatrix M) η ξ 1 0 (1 - y) := fun y ↦ by
    rw [perturbedPpiRate_zero_one_eq hM, perturbedPpiRate_one_zero_eq hM',
      dualMatrix_payoff_ratio hM, antiCoordEqProb_dualMatrix hM]
    rw [show 1 - antiCoordEqProb M - (1 - y) = y - antiCoordEqProb M by ring]
  have h10 : ∀ y : ℝ, perturbedPpiRate M ξ η 1 0 y =
      perturbedPpiRate (dualMatrix M) η ξ 0 1 (1 - y) := fun y ↦ by
    rw [perturbedPpiRate_one_zero_eq hM, perturbedPpiRate_zero_one_eq hM',
      dualMatrix_payoff_ratio hM, antiCoordEqProb_dualMatrix hM]
    rw [show 1 - y - (1 - antiCoordEqProb M) = antiCoordEqProb M - y by ring]
  rw [truncatedPpiRate_one_zero_of_lt hγ, truncatedPpiRate_zero_one_of_lt hγ,
    truncatedPpiRate_zero_one_of_le hγ'.le, truncatedPpiRate_one_zero_of_le hγ'.le,
    h01 x, h10 γ_tilde, h10 x]
  split_ifs with hx hlt <;> first | rfl | exfalso; linarith

/-- For any $2 \times 2$ anti-coordination matrix $M$ with $\widetilde{p} \in (1/2, 1)$, truncation
level $\widetilde{\gamma} = \widetilde{p} - (1 - \widetilde{p})^2 / 2$, and dual multipliers
$\eta = \frac{4\widetilde{p}}{(1 - \widetilde{p})^2 (-1 + 4\widetilde{p} - \widetilde{p}^2)
(M_{01} - M_{11})}$, $\xi = \frac{4\widetilde{p}}{(1 - \widetilde{p})^2 (M_{01} - M_{11})}$,
there exists $\delta_{\widetilde{p}} \in (0, 1)$ such that every
$\delta \in (\delta_{\widetilde{p}}, 1]$ yields a continuous self-map
`truncatedPpiDualMap M η ξ γ_tilde δ` of $[0, 1]$ with all minimal periods $n \ge 1$, Li--Yorke
chaos on $[0, 1]$, topological entropy at least $(\log 2) / 3$, and repelling equilibrium
$\widetilde{p}$. -/
theorem prop_truncatedPPI_chaos_gt_half {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioo (1 / 2 : ℝ) 1) :
    let p_tilde := antiCoordEqProb M
    let γ_tilde := p_tilde - (1 - p_tilde) ^ 2 / 2
    let η := 4 * p_tilde / ((1 - p_tilde) ^ 2 * (-1 + 4 * p_tilde - p_tilde ^ 2) *
      (M 0 1 - M 1 1))
    let ξ := 4 * p_tilde / ((1 - p_tilde) ^ 2 * (M 0 1 - M 1 1))
    ∃ δ_p ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioc δ_p 1,
      MapsTo (truncatedPpiDualMap M η ξ γ_tilde δ) (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn (truncatedPpiDualMap M η ξ γ_tilde δ) (Icc 0 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (truncatedPpiDualMap M η ξ γ_tilde δ) z = n) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (truncatedPpiDualMap M η ξ γ_tilde δ) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (truncatedPpiDualMap M η ξ γ_tilde δ) (Icc 0 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (truncatedPpiDualMap M η ξ γ_tilde δ) (Icc 0 1) p_tilde := by
  intro p_tilde γ_tilde η ξ
  have hp' : antiCoordEqProb (dualMatrix M) ∈ Ioo (0 : ℝ) (1 / 2) := by
    rw [antiCoordEqProb_dualMatrix hM]; exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hγ_lt : γ_tilde < p_tilde := by dsimp only [γ_tilde]; nlinarith [hp.2]
  have hγ_dual : 1 - γ_tilde = antiCoordEqProb (dualMatrix M) +
      antiCoordEqProb (dualMatrix M) ^ 2 / 2 := by
    rw [antiCoordEqProb_dualMatrix hM]; dsimp only [γ_tilde]; ring
  have hη_eq : 4 / (antiCoordEqProb (dualMatrix M) * (2 - 2 * antiCoordEqProb (dualMatrix M) -
      antiCoordEqProb (dualMatrix M) ^ 2) * (dualMatrix M 0 1 - dualMatrix M 1 1)) = η :=
    dualMatrix_trunc_bound_eta hM
  have hξ_eq : 4 / (antiCoordEqProb (dualMatrix M) * (dualMatrix M 0 1 - dualMatrix M 1 1)) = ξ :=
    dualMatrix_trunc_bound_xi hM
  let δ_p := truncatedPpiThresholdLtHalf (antiCoordEqProb (dualMatrix M))
  refine ⟨δ_p, truncatedPpiThresholdLtHalf_mem_Ioo hp', fun δ hδ ↦ ?_⟩
  have hchaos_dual := prop_truncatedPPI_chaos_lt_half (isAntiCoordMatrix_dualMatrix hM) hp' δ hδ
  rw [← hγ_dual, hη_eq, hξ_eq] at hchaos_dual
  obtain ⟨hmaps_d, hcont_d, hper_d, hly_d, _, hrep_d⟩ := hchaos_dual
  obtain ⟨_, hmaps_c, hcont_fn, hly_fn, hper_fn, hrep_fn, _⟩ := Dynamics.imit_symmetry_conjugacy
    (fun x _ ↦ imit_truncatedPpiRate_dualMatrix_sym hM hγ_lt η ξ x) hmaps_d
  have hfun_eq : imitUpdateMap (truncatedPpiRate M ξ η γ_tilde) δ =
      truncatedPpiDualMap M η ξ γ_tilde δ :=
    funext fun x ↦ (truncatedPpiDualMap_eq_imitUpdateMap hM hγ_lt η ξ δ x).symm
  have hmaps := hfun_eq ▸ hmaps_c
  have hcont := hfun_eq ▸ hcont_fn hcont_d
  have hper := hfun_eq ▸ hper_fn hper_d
  have hrep := hfun_eq ▸ hrep_fn (antiCoordEqProb (dualMatrix M)) hrep_d
  rw [antiCoordEqProb_dualMatrix hM, sub_sub_cancel] at hrep
  obtain ⟨z3, hz3, hmp3⟩ := hper 3 (by decide)
  obtain ⟨hent, _⟩ :=
    _root_.Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
      hcont hmaps hz3 hmp3
  exact ⟨hmaps, hcont, hper, hfun_eq ▸ hly_fn hly_d, hent, hrep⟩

/-- **Explicit truncated PPI chaos at $p = 1/2$**: for any $2 \times 2$ anti-coordination matrix
$M$ with `antiCoordEqProb M = 1 / 2`, setting $\gamma = 7 / 8 \in (0, 1) \setminus \{1/2\}$ and
$\eta = \xi = 8 / (M_{01} - M_{11})$ gives an imitative protocol such that for every
$\delta \in (31 / 32, 1]$, `imitUpdateMap (truncatedPpiRate M η ξ (7 / 8)) δ` maps $[0, 1]$
continuously into $[0, 1]$, realizes all minimal periods $n \ge 1$, is Li--Yorke chaotic on
$[0, 1]$, has topological entropy at least $(\log 2) / 3$, and has $1 / 2$ as a repelling fixed
point. -/
theorem prop_truncatedPPI_chaos_eq_half {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M = 1 / 2) :
    let γ : ℝ := 7 / 8
    let η := 8 / (M 0 1 - M 1 1)
    let ξ := 8 / (M 0 1 - M 1 1)
    IsImitativeProtocol M (truncatedPpiRate M η ξ γ) ∧
    ∀ δ ∈ Ioc (31 / 32 : ℝ) 1,
      MapsTo (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) z = n) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) (1 / 2) := by
  intro γ η ξ
  have hbd_pos : 0 < M 0 1 - M 1 1 := sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hξ_pos : 0 < ξ := by dsimp only [ξ]; positivity
  have hprot : IsImitativeProtocol M (truncatedPpiRate M η ξ γ) :=
    isImitativeProtocol_truncatedPpiRate hM hη_pos hξ_pos (by norm_num) (by norm_num)
      (by rw [hp]; dsimp only [γ]; norm_num)
  refine ⟨hprot, fun δ hδ ↦ ?_⟩
  let F := imitUpdateMap (truncatedPpiRate M η ξ γ) δ
  have hpg : antiCoordEqProb M < 7 / 8 := by rw [hp]; norm_num
  have hF_lt_78 : ∀ x : ℝ, x < 7 / 8 → F x = x - 16 * δ * x * (1 - x) * (x - 1 / 2) := by
    intro x hx
    dsimp only [F, η, ξ, γ]
    rw [imitUpdateMap_truncatedPpiRate_of_gt hM hpg]
    simp only [hx, ↓reduceIte, imitUpdateMap_perturbedPpiRate_eq hM, hp]
    split_ifs <;> · field_simp [hbd_pos.ne']; ring
  have hF_ge_78 : ∀ x : ℝ, 7 / 8 ≤ x → F x = x * (1 - 6 * δ * (1 - x)) := by
    intro x hx
    dsimp only [F, η, ξ, γ]
    rw [imitUpdateMap_truncatedPpiRate_of_gt hM hpg]
    simp only [not_lt.mpr hx, ↓reduceIte, hp]
    field_simp [hbd_pos.ne']; ring
  have hmaps : MapsTo F (Icc 0 1) (Icc 0 1) := fun x hx ↦ by
    rcases lt_or_ge x (7 / 8) with hlt | hge
    · rw [hF_lt_78 x hlt]
      rcases le_or_gt x (1 / 2) with hle | hgt
      · have hrem : 0 ≤ x * (1 - x) * (1 / 2 - x) :=
          mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by linarith)
        have h_eq : x - 16 * δ * x * (1 - x) * (x - 1 / 2) =
            x + 16 * δ * (x * (1 - x) * (1 / 2 - x)) := by ring
        have h_top : x + 16 * 1 * (x * (1 - x) * (1 / 2 - x)) = 1 - (1 - x) * (1 - 4 * x) ^ 2 := by
          ring
        refine ⟨by rw [h_eq]; nlinarith [hx.1, hδ.1, hrem], ?_⟩
        have hle1 : x + 16 * δ * (x * (1 - x) * (1 / 2 - x)) ≤
            x + 16 * 1 * (x * (1 - x) * (1 / 2 - x)) := by nlinarith [hδ.2, hrem]
        rw [h_eq]
        nlinarith [h_top, mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (1 - 4 * x))]
      · have hrem : 0 ≤ x * (1 - x) * (x - 1 / 2) :=
          mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by linarith)
        have h_bot : x - 16 * 1 * (x * (1 - x) * (x - 1 / 2)) = x * (4 * x - 3) ^ 2 := by ring
        refine ⟨?_, by nlinarith [hx.2, hδ.1, hrem]⟩
        have hge0 : x - 16 * 1 * (x * (1 - x) * (x - 1 / 2)) ≤
            x - 16 * δ * x * (1 - x) * (x - 1 / 2) := by nlinarith [hδ.2, hrem]
        nlinarith [h_bot, mul_nonneg hx.1 (sq_nonneg (4 * x - 3))]
    · rw [hF_ge_78 x hge]
      have hbd1 : 6 * δ * (1 - x) ≤ 3 / 4 := by nlinarith [hδ.1, hδ.2, hx.2]
      have hbd0 : 0 ≤ 6 * δ * (1 - x) := by nlinarith [hδ.1, hx.2]
      exact ⟨mul_nonneg hx.1 (by linarith), by nlinarith [hx.1, hx.2]⟩
  have hcont : ContinuousOn F (Icc 0 1) := continuousOn_imitUpdateMap_Icc hprot δ
  have hF_34 : F (3 / 4) < 1 / 4 := by
    rw [hF_lt_78 (3 / 4) (by norm_num)]; nlinarith [hδ.1]
  have hF_14_eq : F (1 / 4) = (1 + 3 * δ) / 4 := by
    rw [hF_lt_78 (1 / 4) (by norm_num)]; ring
  have hF_14 : 3 / 4 < F (1 / 4) := by rw [hF_14_eq]; linarith [hδ.1]
  have hF2_14 : 3 / 4 < F^[2] (1 / 4) := by
    change 3 / 4 < F (F (1 / 4))
    set y := F (1 / 4)
    have hy_ge : 7 / 8 ≤ y := by rw [hF_14_eq]; linarith [hδ.1]
    have hy_le : y ≤ 1 := by rw [hF_14_eq]; linarith [hδ.2]
    have h1y_lt : 1 - y < 3 / 128 := by rw [hF_14_eq]; linarith [hδ.1]
    have h1Fy : 1 - F y = (1 - y) * (1 + 6 * δ * y) := by rw [hF_ge_78 y hy_ge]; ring
    have hcoeff : 1 + 6 * δ * y ≤ 7 := by nlinarith [hδ.1, hδ.2, hy_ge, hy_le]
    have hbd : 1 - F y ≤ 7 * (1 - y) := by
      rw [h1Fy]; linarith [mul_le_mul_of_nonneg_left hcoeff (sub_nonneg.mpr hy_le)]
    linarith
  obtain ⟨hper, hchaos, hent⟩ := Dynamics.chaos_and_all_periods_of_chaos_cond hcont hmaps
    (by norm_num) (by norm_num) (by norm_num) hF2_14 (Or.inl ⟨hF_34, hF_14⟩)
  have hF_half : F (1 / 2) = 1 / 2 := by rw [hF_lt_78 (1 / 2) (by norm_num)]; ring
  have hder_half : HasDerivAt F (1 - 4 * δ) (1 / 2) := by
    let g : ℝ → ℝ := fun x ↦ x - 16 * δ * x * (1 - x) * (x - 1 / 2)
    have hx := hasDerivAt_id (1 / 2 : ℝ)
    have ha : HasDerivAt (fun x : ℝ ↦ 16 * δ * x) (16 * δ) (1 / 2) :=
      (hx.const_mul (16 * δ)).congr_deriv (by ring)
    have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (1 / 2) :=
      ((hasDerivAt_const (1 / 2) (1 : ℝ)).sub hx).congr_deriv (by ring)
    have h1 : HasDerivAt (fun x : ℝ ↦ 16 * δ * x * (1 - x)) (0 : ℝ) (1 / 2) :=
      (ha.mul hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 (1 / 2) :=
      (hx.sub (hasDerivAt_const (1 / 2) (1 / 2 : ℝ))).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun x : ℝ ↦ 16 * δ * x * (1 - x) * (x - 1 / 2)) (4 * δ) (1 / 2) :=
      (h1.mul h2).congr_deriv (by ring)
    have hg : HasDerivAt g (1 - 4 * δ) (1 / 2) := hx.sub hpoly
    refine hg.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 7 / 8))
      fun x hx_mem ↦ hF_lt_78 x hx_mem.2)
  have habs_half : 1 < |1 - 4 * δ| := by
    rw [abs_of_neg (by linarith [hδ.1])]; linarith [hδ.1]
  exact ⟨hmaps, hcont, hper, hchaos, hent,
    Dynamics.isRepellingFixedPtOn_Icc_of_abs_deriv_gt_one
      ⟨by norm_num, by norm_num⟩ hF_half hder_half habs_half⟩

/-- **Chaos and repelling equilibrium for truncated PPI in every $2 \times 2$ anti-coordination
game**: there exist $\eta, \xi > 0$, $\gamma \in (0, 1) \setminus \{p\}$, and $\delta_0 \in (0, 1)$
such that for every $\delta \in (\delta_0, 1]$, `truncatedPpiRate M η ξ γ` is an imitative
protocol inducing a continuous self-map of $[0, 1]$ with all minimal periods $n \ge 1$ (on both
$[0, 1]$ and `Convexity.StdSimplex ℝ (Fin 2)`), Li--Yorke chaos on $[0, 1]$, topological entropy at
least $(\log 2) / 3$, and repelling interior Nash equilibrium `antiCoordEqProb M`. -/
theorem theorem_truncatedPPIchaos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    ∃ η > 0, ∃ ξ > 0, ∃ γ ∈ Ioo (0 : ℝ) 1, γ ≠ antiCoordEqProb M ∧
      ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioc δ₀ 1,
        IsImitativeProtocol M (truncatedPpiRate M η ξ γ) ∧
        (∃ hmaps : MapsTo (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) (Icc 0 1),
          ContinuousOn (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) ∧
          (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
            Function.minimalPeriod (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) z = n) ∧
          _root_.Dynamics.IsLiYorkeChaoticOn
            (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) ∧
          ((Real.log 2 / 3 : ℝ) : EReal) ≤
            _root_.Dynamics.coverEntropy (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) ∧
          Dynamics.IsRepellingFixedPtOn
            (imitUpdateMap (truncatedPpiRate M η ξ γ) δ) (Icc 0 1) (antiCoordEqProb M) ∧
          (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
            Function.minimalPeriod
              (simplexUpdateMap (imitativeSwitchRate (truncatedPpiRate M η ξ γ)) δ
                (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) := by
  have hp := antiCoordEqProb_mem_Ioo hM
  have hbd_pos : 0 < M 0 1 - M 1 1 := sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2
  rcases lt_trichotomy (antiCoordEqProb M) (1 / 2) with hlt | heq | hgt
  · set p := antiCoordEqProb M; set γ := p + p ^ 2 / 2
    set η := 4 / (p * (2 - 2 * p - p ^ 2) * (M 0 1 - M 1 1)); set ξ := 4 / (p * (M 0 1 - M 1 1))
    have hp_pos : 0 < p := hp.1
    have hC_pos : 0 < 2 - 2 * p - p ^ 2 := by nlinarith
    have hη_pos : 0 < η := by positivity
    have hξ_pos : 0 < ξ := by positivity
    have hγ_mem : γ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp only [γ]; nlinarith, by dsimp only [γ]; nlinarith⟩
    have hγ_ne : γ ≠ p := ne_of_gt (by dsimp only [γ]; nlinarith)
    have hres := prop_truncatedPPI_chaos_lt_half hM ⟨hp.1, hlt⟩
    refine ⟨η, hη_pos, ξ, hξ_pos, γ, hγ_mem, hγ_ne, truncatedPpiThresholdLtHalf p,
      truncatedPpiThresholdLtHalf_mem_Ioo ⟨hp.1, hlt⟩, fun δ hδ ↦ ?_⟩
    obtain ⟨hmaps, hcont, hper, hly, hent, hrep⟩ := hres δ hδ
    exact ⟨isImitativeProtocol_truncatedPpiRate hM hη_pos hξ_pos hγ_mem.1.le hγ_mem.2.le hγ_ne,
      hmaps, hcont, hper, hly, hent, hrep, exists_simplex_minimalPeriod_of_imitUpdateMap hmaps hper⟩
  · have hη_pos : 0 < 8 / (M 0 1 - M 1 1) := by positivity
    obtain ⟨hprot, hres⟩ := prop_truncatedPPI_chaos_eq_half hM heq
    refine ⟨8 / (M 0 1 - M 1 1), hη_pos, 8 / (M 0 1 - M 1 1), hη_pos, 7 / 8,
      ⟨by norm_num, by norm_num⟩, by rw [heq]; norm_num, 31 / 32, ⟨by norm_num, by norm_num⟩,
      fun δ hδ ↦ ?_⟩
    obtain ⟨hmaps, hcont, hper, hly, hent, hrep⟩ := hres δ hδ
    rw [← heq] at hrep
    exact ⟨hprot, hmaps, hcont, hper, hly, hent, hrep,
      exists_simplex_minimalPeriod_of_imitUpdateMap hmaps hper⟩
  · set p_tilde := antiCoordEqProb M; set γ_tilde := p_tilde - (1 - p_tilde) ^ 2 / 2
    set η := 4 * p_tilde / ((1 - p_tilde) ^ 2 * (-1 + 4 * p_tilde - p_tilde ^ 2) *
      (M 0 1 - M 1 1))
    set ξ := 4 * p_tilde / ((1 - p_tilde) ^ 2 * (M 0 1 - M 1 1))
    have hp_pos : 0 < p_tilde := hp.1
    have h1p_pos : 0 < 1 - p_tilde := sub_pos.mpr hp.2
    have hC_pos : 0 < -1 + 4 * p_tilde - p_tilde ^ 2 := by nlinarith
    have hη_pos : 0 < η := by positivity
    have hξ_pos : 0 < ξ := by positivity
    have hγ_mem : γ_tilde ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp only [γ_tilde]; nlinarith, by dsimp only [γ_tilde]; nlinarith⟩
    have hγ_ne : γ_tilde ≠ p_tilde := ne_of_lt (by dsimp only [γ_tilde]; nlinarith)
    obtain ⟨δ_p, hδ_mem, hres⟩ := prop_truncatedPPI_chaos_gt_half hM ⟨hgt, hp.2⟩
    refine ⟨ξ, hξ_pos, η, hη_pos, γ_tilde, hγ_mem, hγ_ne, δ_p, hδ_mem, fun δ hδ ↦ ?_⟩
    have hfun : truncatedPpiDualMap M η ξ γ_tilde δ =
        imitUpdateMap (truncatedPpiRate M ξ η γ_tilde) δ :=
      funext fun x ↦ truncatedPpiDualMap_eq_imitUpdateMap hM (by dsimp only [γ_tilde]; nlinarith)
        η ξ δ x
    have hres' := hres δ hδ
    rw [hfun] at hres'
    obtain ⟨hmaps, hcont, hper, hly, hent, hrep⟩ := hres'
    exact ⟨isImitativeProtocol_truncatedPpiRate hM hξ_pos hη_pos hγ_mem.1.le hγ_mem.2.le hγ_ne,
      hmaps, hcont, hper, hly, hent, hrep, exists_simplex_minimalPeriod_of_imitUpdateMap hmaps hper⟩

end DualRegimeAndMainTheorem

end GameTheory

end Papers.arxiv_2412_06037
