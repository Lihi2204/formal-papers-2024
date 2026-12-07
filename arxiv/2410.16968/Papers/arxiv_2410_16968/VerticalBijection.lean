module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16968.SmallWFormula

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical Recurrence, Exponential Convergence Rate, and the $\mathrm{Rep}$ Bijection

Formalizes Section 3.2 (`From \mathcal{DR}_σ(k,w) to \mathcal{DR}_σ(k+1,w)`) of Shay Golan and
Arseny M. Shur, *Expected Density of Random Minimizers* (`arXiv:2410.16968v2`, `CC BY 4.0`), under
standard Lean axioms:

1. **Proposition `p:vert` & Corollary**: the exact vertical step recurrence relating
   $\mathcal{DR}_\sigma(k + 1, w)$ to $\mathcal{DR}_\sigma(k, w)$ (and $\mathcal{DFR}_\sigma(k + 1,
   w)$ to $\mathcal{DFR}_\sigma(k, w)$) when $w \le k$, together with the exact $\sigma^k$-scaled
   identities and `Filter.Tendsto` limits as $k \to \infty$ for fixed $w$.
2. **Map $\phi$, Claim, and Theorem `t:bijection`**: the explicit major-run extension map
   `phiRep : {v // v ∈ repSet σ k w} → {v' // v' ∈ repSet σ (k + 1) w}`, the Claim that $x a_1$ is
   the major run of $\phi(v)$, the explicit inverse `psiRep`, the equivalence `repSetSuccEquiv`,
   and conservation of gamechanger probabilities $P_{\sigma, k + 1}(\phi(v)) = P_{\sigma, k}(v)$,
   giving a direct bijective proof that $\mathrm{dev}_\sigma(k + 1, w) = \mathrm{dev}_\sigma(k, w)$.

## Main declarations

- **Vertical recurrence & exponential rate**: `randDensity_succ_k_eq`, `randDensity_succ_k_sub_eq`,
  `densityFactor_succ_k_eq`, `densityFactor_succ_k`, `randDensity_exp_rate_eq`,
  `densityFactor_exp_rate_eq`, `tendsto_randDensity_atTop_k`, `tendsto_densityFactor_atTop_k`.
- **Bijection $\phi$ & gamechanger conservation**: `phiAdjustSuffix`, `psiAdjustSuffix`, `phiWord`,
  `phiWord_isMajorRun`, `phiWord_mem_repSet`, `phiRep`, `psiWord`, `psiWord_isMajorRun`,
  `psiWord_mem_repSet`, `psiRep`, `psiRep_phiRep`, `phiRep_psiRep`, `repSetSuccEquiv`,
  `phiRep_bijective`, `distinctKMers_phiWord`, `suffixRepeated_phiWord_iff`,
  `probGamechanger_phiWord`, `probGamechanger_phiRep`, `repSet_bijection_spec`,
  `card_repSet_succ_k_eq`, `sum_probGamechanger_repSet_succ_k_eq`, `deviation_succ_k_eq`.
- **Concrete binary witnesses**: `phiRep_fin2_swap_witness`, `phiRep_fin2_suffixRep_witness`.

## Source correspondence

Corresponds to Section 3.2 (lines 385–457) of `arxiv.tex`
(`arXiv:2410.16968v2`):
- Proposition `\label{p:vert}` (lines 387–393): `randDensity_succ_k_eq`,
  `randDensity_succ_k_sub_eq`, `densityFactor_succ_k_eq`.
- Unlabelled Corollary (lines 395–397): `randDensity_exp_rate_eq`, `densityFactor_exp_rate_eq`,
  `tendsto_randDensity_atTop_k`, `tendsto_densityFactor_atTop_k`.
- Map $\phi$ (lines 402–407), Claim (lines 414–429), and Theorem `\label{t:bijection}`
  (lines 408–457): `phiAdjustSuffix`, `phiWord`, `phiWord_isMajorRun`, `phiRep`,
  `psiAdjustSuffix`, `psiWord`, `psiRep`, `repSetSuccEquiv`, `phiRep_bijective`,
  `probGamechanger_phiRep`, `repSet_bijection_spec`.

## Formalization Notes

None for Section 3.2.
-/

public section

namespace Papers.arxiv_2410_16968

section VerticalRecurrenceAndRate

/-- **Proposition `p:vert`**: when $1 \le \sigma$ and $1 \le w \le k$,
$\mathcal{DR}_\sigma(k + 1, w) = \frac{2}{w + 1} +
  \frac{1}{\sigma} \left(\mathcal{DR}_\sigma(k, w) - \frac{2}{w + 1}\right)$. -/
theorem randDensity_succ_k_eq {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w) (hwk : w ≤ k) :
    randDensity σ (k + 1) w =
      2 / ((w : ℚ) + 1) + (1 / (σ : ℚ)) * (randDensity σ k w - 2 / ((w : ℚ) + 1)) := by
  have hk1 : w ≤ k + 1 := Nat.le_succ_of_le hwk
  have hσ_ne : (σ : ℚ) ≠ 0 := by positivity
  have hpow : (σ : ℚ) ^ (w + (k + 1)) = (σ : ℚ) ^ (w + k) * (σ : ℚ) := by
    rw [← Nat.add_assoc, pow_succ]
  rw [randDensity_eq_smallW_formula hσ hw hk1, randDensity_eq_smallW_formula hσ hw hwk, hpow]
  field_simp; ring

/-- Centered form of Proposition `p:vert`: subtracting $\frac{2}{w + 1}$ multiplies the baseline
gap by $\frac{1}{\sigma}$ at each $k \mapsto k + 1$ step when $1 \le \sigma$ and $1 \le w \le k$. -/
theorem randDensity_succ_k_sub_eq {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w) (hwk : w ≤ k) :
    randDensity σ (k + 1) w - 2 / ((w : ℚ) + 1) =
      (1 / (σ : ℚ)) * (randDensity σ k w - 2 / ((w : ℚ) + 1)) := by
  rw [randDensity_succ_k_eq hσ hw hwk, add_sub_cancel_left]

/-- Companion vertical step recurrence for the density factor $\mathcal{DFR}_\sigma(k, w)$:
when $1 \le \sigma$ and $1 \le w \le k$,
$\mathcal{DFR}_\sigma(k + 1, w) - 2 = \frac{1}{\sigma} (\mathcal{DFR}_\sigma(k, w) - 2)$. -/
theorem densityFactor_succ_k_eq {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w) (hwk : w ≤ k) :
    densityFactor σ (k + 1) w - 2 = (1 / (σ : ℚ)) * (densityFactor σ k w - 2) := by
  have hw1_ne : (w : ℚ) + 1 ≠ 0 := by positivity
  rw [densityFactor_def, densityFactor_def, randDensity_succ_k_eq hσ hw hwk]
  field_simp; ring

/-- Expanded vertical step recurrence for $\mathcal{DFR}_\sigma(k + 1, w)$ when $1 \le \sigma$ and
$1 \le w \le k$. -/
theorem densityFactor_succ_k {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w) (hwk : w ≤ k) :
    densityFactor σ (k + 1) w = 2 + (1 / (σ : ℚ)) * (densityFactor σ k w - 2) := by
  linarith [densityFactor_succ_k_eq hσ hw hwk]

/-- **Section 3.2 Corollary (exact exponential rate for $\mathcal{DR}_\sigma$)**: for
$1 \le \sigma$ and $1 \le w \le k$, $\sigma^k (\mathcal{DR}_\sigma(k, w) - \frac{2}{w + 1})$ equals
the $k$-independent constant $\mathrm{devFormula}(\sigma, w) / \sigma^w$. -/
theorem randDensity_exp_rate_eq {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w) (hwk : w ≤ k) :
    (σ : ℚ) ^ k * (randDensity σ k w - 2 / ((w : ℚ) + 1)) =
      devFormula σ w / (σ : ℚ) ^ w := by
  have hσ_ne : (σ : ℚ) ≠ 0 := by positivity
  have hpow_k : (σ : ℚ) ^ k ≠ 0 := pow_ne_zero _ hσ_ne
  rw [randDensity_eq_smallW_formula hσ hw hwk, add_sub_cancel_left, pow_add]; field_simp

/-- **Section 3.2 Corollary (exact exponential rate for $\mathcal{DFR}_\sigma$)**: for
$1 \le \sigma$ and $1 \le w \le k$, $\sigma^k (\mathcal{DFR}_\sigma(k, w) - 2)$ equals the
$k$-independent constant $(w + 1) \cdot \mathrm{devFormula}(\sigma, w) / \sigma^w$. -/
theorem densityFactor_exp_rate_eq {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w) (hwk : w ≤ k) :
    (σ : ℚ) ^ k * (densityFactor σ k w - 2) =
      ((w : ℚ) + 1) * devFormula σ w / (σ : ℚ) ^ w := by
  have hw1_ne : (w : ℚ) + 1 ≠ 0 := by positivity
  have hsub : densityFactor σ k w - 2 =
      ((w : ℚ) + 1) * (randDensity σ k w - 2 / ((w : ℚ) + 1)) := by
    rw [densityFactor_def]; field_simp
  rw [hsub, ← mul_assoc, mul_comm ((σ : ℚ) ^ k) ((w : ℚ) + 1), mul_assoc,
    randDensity_exp_rate_eq hσ hw hwk, mul_div_assoc]

/-- **Section 3.2 Corollary (asymptotic limit for $\mathcal{DR}_\sigma$)**: for fixed $w \ge 1$ and
alphabet size $\sigma \ge 2$, $\mathcal{DR}_\sigma(k, w) \to \frac{2}{w + 1}$ as $k \to \infty$. -/
theorem tendsto_randDensity_atTop_k {σ w : ℕ} (hσ : 2 ≤ σ) (hw : 1 ≤ w) :
    Filter.Tendsto (fun k : ℕ ↦ (randDensity σ k w : ℝ))
      Filter.atTop (nhds (2 / ((w : ℝ) + 1))) := by
  let base : ℝ := 2 / ((w : ℝ) + 1)
  let c : ℝ := (devFormula σ w : ℝ) / (σ : ℝ) ^ w
  have hσ_gt1 : (1 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by positivity
  have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ (1 / (σ : ℝ)) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hσ_pos).mpr hσ_gt1)
  have hmodel_lim :
      Filter.Tendsto (fun k : ℕ ↦ base + c * (1 / (σ : ℝ)) ^ k) Filter.atTop (nhds base) := by
    simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hpow_lim.const_mul c)
  refine hmodel_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop w] with k hwk
  have hq : (randDensity σ k w : ℝ) =
      ((2 / ((w : ℚ) + 1) + devFormula σ w / (σ : ℚ) ^ (w + k) : ℚ) : ℝ) := by
    exact_mod_cast randDensity_eq_smallW_formula (by omega) hw hwk
  rw [hq]; push_cast; simp only [base, c, pow_add, one_div, inv_pow]; ring

/-- **Section 3.2 Corollary (asymptotic limit for $\mathcal{DFR}_\sigma$)**: for fixed $w \ge 1$
and alphabet size $\sigma \ge 2$, $\mathcal{DFR}_\sigma(k, w) \to 2$ as $k \to \infty$. -/
theorem tendsto_densityFactor_atTop_k {σ w : ℕ} (hσ : 2 ≤ σ) (hw : 1 ≤ w) :
    Filter.Tendsto (fun k : ℕ ↦ (densityFactor σ k w : ℝ)) Filter.atTop (nhds 2) := by
  have hw1_ne : (w : ℝ) + 1 ≠ 0 := by positivity
  have hlim := (tendsto_randDensity_atTop_k hσ hw).const_mul ((w : ℝ) + 1)
  rw [mul_div_cancel₀ 2 hw1_ne] at hlim
  exact hlim.congr fun k ↦ by simp [densityFactor_def]

end VerticalRecurrenceAndRate

section PeriodicAndSuffixHelpers

private lemma isPPeriodic_append_lastPeriod {α : Type*} {x : List α} {p : ℕ} (hp : 0 < p)
    (hx : List.IsPPeriodic x p) :
    let a₁ := x[x.length - p]'(by have := hx.le_half_length; omega)
    List.IsPPeriodic (x ++ [a₁]) p := by
  have h2p : 2 * p ≤ x.length := hx.le_half_length
  have hx_per := hx.hasBoundedPeriod (List.ne_nil_of_length_pos (by omega))
  set a₁ := x[x.length - p]'(by omega)
  have hlen' : (x ++ [a₁]).length = x.length + 1 := by simp
  have hper' : List.HasBoundedPeriod (x ++ [a₁]) p := by
    refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hp, by rw [hlen']; omega, fun i hi ↦ ?_⟩
    rw [hlen'] at hi
    by_cases hip : i + p < x.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hip]
      exact hx_per.getElem_eq_add hip
    · have hi_eq : i = x.length - p := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp [hi_eq, a₁]
  refine ⟨?_, by rw [hlen']; omega⟩
  set q := (x ++ [a₁]).minimalPeriod
  have hq_per' := List.hasBoundedPeriod_minimalPeriod ⟨p, hper'⟩
  have htake : (x ++ [a₁]).take x.length = x := by simp
  have hq_per : List.HasBoundedPeriod x q :=
    htake ▸ hq_per'.take (by have := List.minimalPeriod_le hper'; omega)
  exact le_antisymm (List.minimalPeriod_le hper') (hx.1 ▸ List.minimalPeriod_le hq_per)

private lemma isPPeriodic_dropLast_of_gt_two_mul {α : Type*} {x' : List α} {p : ℕ} (hp : 0 < p)
    (hx' : List.IsPPeriodic x' p) (hlen : 2 * p + 1 ≤ x'.length) :
    List.IsPPeriodic x'.dropLast p ∧
      x' = x'.dropLast ++ [x'.dropLast[x'.dropLast.length - p]'(by
        rw [List.length_dropLast]; omega)] := by
  have hx'_ne : x' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hx'_per : List.HasBoundedPeriod x' p := hx'.hasBoundedPeriod hx'_ne
  set x := x'.dropLast
  have hx_eq_take : x = x'.take (x'.length - 1) := List.dropLast_eq_take
  have hx_len : x.length = x'.length - 1 := List.length_dropLast
  have hx_per : List.HasBoundedPeriod x p := hx_eq_take ▸ hx'_per.take (by omega)
  have hx_pPer : List.IsPPeriodic x p := by
    refine ⟨?_, by omega⟩
    set q := x.minimalPeriod
    have hq_le : q ≤ p := List.minimalPeriod_le hx_per
    have hq_per := List.hasBoundedPeriod_minimalPeriod ⟨p, hx_per⟩
    have hg_pos : 1 ≤ Nat.gcd q p := Nat.gcd_pos_of_pos_left p hq_per.pos
    have hdvd : q ∣ p := List.minimalPeriod_dvd hx_per (by omega)
    have hx'_q :=
      hx'_per.of_infix_dvd (hx_eq_take ▸ (List.take_prefix _ x').isInfix) (by omega) hq_per hdvd
    exact le_antisymm hq_le (hx'.1 ▸ List.minimalPeriod_le hx'_q)
  refine ⟨hx_pPer, ?_⟩
  have hlast_eq : x'[x'.length - 1]'(by omega) = x[x.length - p]'(by omega) := by
    have hstep := hx'_per.getElem_eq_add (i := x'.length - 1 - p) (by omega)
    have hget_x : x[x.length - p]'(by omega) = x'[x'.length - 1 - p]'(by omega) := by
      simp only [x, List.dropLast_eq_take, List.getElem_take, List.length_take]; congr 1; omega
    rw [hget_x]; simpa only [show x'.length - 1 - p + p = x'.length - 1 by omega] using hstep.symm
  have hcat := (List.dropLast_append_getLast hx'_ne).symm
  rwa [List.getLast_eq_getElem hx'_ne, hlast_eq] at hcat

private lemma getElem_append_singleton_sub {α : Type*} {x : List α} (a : α) {p : ℕ}
    (hp1 : 1 ≤ p) (h2p : 2 * p ≤ x.length) :
    (∀ h2 : 2 ≤ p,
      (x ++ [a])[(x ++ [a]).length - p]'(by simp; omega) = x[x.length - p + 1]'(by omega)) ∧
      (¬ 2 ≤ p → (x ++ [a])[(x ++ [a]).length - p]'(by simp; omega) = a) := by
  refine ⟨fun h2 ↦ ?_, fun hnot2 ↦ ?_⟩
  · rw [List.getElem_append_left (by simp; omega)]; congr 1; simp; omega
  · have hp_eq : p = 1 := by omega
    rw [List.getElem_append_right (by simp [hp_eq])]; simp [hp_eq]

private lemma run_right_mismatch_slice {σ m l r p : ℕ} {v : WordLen σ m}
    (hrun : List.IsRun v.1 l r p) (hr : r < m) :
    (v.1.slice l r)[(v.1.slice l r).length - p]'(by
      rw [List.length_slice_of_le hrun.le_length]
      have := hrun.two_mul_le; have := hrun.pos; omega) ≠
      (v.1.slice r m)[0]'(by rw [List.length_slice_of_le (by rw [v.2])]; omega) := by
  have hm := majorRun_right_mismatch hrun (by rw [v.2]; exact hr)
  have hx0 : (v.1.slice (r - p) r)[0]'(by
      rw [List.length_slice_of_le hrun.le_length]
      have := hrun.two_mul_le; have := hrun.pos; omega) =
      (v.1.slice l r)[(v.1.slice l r).length - p]'(by
        rw [List.length_slice_of_le hrun.le_length]
        have := hrun.two_mul_le; have := hrun.pos; omega) := by
    simp only [List.getElem_slice, List.length_slice_of_le hrun.le_length]
    have := hrun.two_mul_le; have := hrun.le; congr 1; omega
  have hsuf_eq : v.1.slice r v.1.length = v.1.slice r m := by rw [v.2]
  simpa only [hx0, hsuf_eq] using hm

private lemma slices_of_append_three {α : Type*} (pref mid suf : List α) :
    (pref ++ mid ++ suf).slice 0 pref.length = pref ∧
      (pref ++ mid ++ suf).slice pref.length (pref.length + mid.length) = mid ∧
      (pref ++ mid ++ suf).slice (pref.length + mid.length) (pref ++ mid ++ suf).length = suf := by
  refine ⟨by rw [List.slice_zero_left, List.append_assoc, List.take_left],
    by rw [List.slice_def, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left,
      List.take_left], ?_⟩
  have hlen : (pref ++ mid).length = pref.length + mid.length := List.length_append
  rw [List.slice_def, List.drop_left' hlen, List.take_of_length_le (by simp; omega)]

/-- Suffix adjustment in the definition of $\phi$ (Section 3.2, lines 405–407): given period $p$,
$a_1$, the $p$-suffix $u = a_1 a_2 \cdots a_p$ of $x$, and the post-run suffix $r$, replaces the
first character $b$ of $r$ with $a_1$ when $p \ge 2$ and $u[1]? = \mathrm{some}\ b$ ($b = a_2$),
and leaves $r$ unchanged otherwise. -/
def phiAdjustSuffix {α : Type*} [DecidableEq α] (p : ℕ) (a₁ : α) (u : List α) :
    List α → List α
  | [] => []
  | b :: rest => if 2 ≤ p ∧ u[1]? = some b then a₁ :: rest else b :: rest

/-- Evaluation of `phiAdjustSuffix` on the empty suffix. -/
@[simp]
theorem phiAdjustSuffix_nil {α : Type*} [DecidableEq α] (p : ℕ) (a₁ : α) (u : List α) :
    phiAdjustSuffix p a₁ u [] = [] := by rfl

/-- Evaluation of `phiAdjustSuffix` on a nonempty suffix `b :: rest`. -/
@[simp]
theorem phiAdjustSuffix_cons {α : Type*} [DecidableEq α] (p : ℕ) (a₁ : α) (u : List α)
    (b : α) (rest : List α) :
    phiAdjustSuffix p a₁ u (b :: rest) =
      if 2 ≤ p ∧ u[1]? = some b then a₁ :: rest else b :: rest := by rfl

/-- Suffix adjustment in the inverse map $\psi$ (Section 3.2, lines 443–448): when $p \ge 2$,
$r' = b' \hat{r}$ has $b' = a_1$, and $u[1]? = \mathrm{some}\ a_2$, restores $a_2 \hat{r}$;
otherwise leaves $r'$ unchanged. -/
def psiAdjustSuffix {α : Type*} [DecidableEq α] (p : ℕ) (a₁ : α) (u : List α) :
    List α → List α
  | [] => []
  | b' :: rest =>
    match u[1]? with
    | some a₂ => if 2 ≤ p ∧ b' = a₁ then a₂ :: rest else b' :: rest
    | none => b' :: rest

/-- Evaluation of `psiAdjustSuffix` on the empty suffix. -/
@[simp]
theorem psiAdjustSuffix_nil {α : Type*} [DecidableEq α] (p : ℕ) (a₁ : α) (u : List α) :
    psiAdjustSuffix p a₁ u [] = [] := by rfl

/-- Evaluation of `psiAdjustSuffix` on a nonempty suffix `b' :: rest`. -/
@[simp]
theorem psiAdjustSuffix_cons {α : Type*} [DecidableEq α] (p : ℕ) (a₁ : α) (u : List α)
    (b' : α) (rest : List α) :
    psiAdjustSuffix p a₁ u (b' :: rest) =
      match u[1]? with
      | some a₂ => if 2 ≤ p ∧ b' = a₁ then a₂ :: rest else b' :: rest
      | none => b' :: rest := by rfl

private lemma length_phiAdjustSuffix {α : Type*} [DecidableEq α] (p : ℕ) (a₁ : α)
    (u s : List α) : (phiAdjustSuffix p a₁ u s).length = s.length := by
  cases s with
  | nil => rfl
  | cons b rest => simp only [phiAdjustSuffix_cons]; split_ifs <;> rfl

private lemma length_psiAdjustSuffix {α : Type*} [DecidableEq α] (p : ℕ) (a₁ : α)
    (u s : List α) : (psiAdjustSuffix p a₁ u s).length = s.length := by
  cases s with
  | nil => rfl
  | cons b' rest =>
    simp only [psiAdjustSuffix_cons]
    cases u[1]? with
    | none => rfl
    | some _ => split_ifs <;> rfl

private lemma psiAdjustSuffix_of_not_two_le {α : Type*} [DecidableEq α] {p : ℕ} (h2 : ¬ 2 ≤ p)
    (a₁ : α) (u s' : List α) : psiAdjustSuffix p a₁ u s' = s' := by
  cases s' with
  | nil => rfl
  | cons b' rest => simp only [psiAdjustSuffix_cons]; cases u[1]? <;> simp [h2]

private lemma psiAdjustSuffix_phiAdjustSuffix {α : Type*} [DecidableEq α] {p : ℕ} (a₁ : α)
    {u : List α} (hu : p ≤ u.length) (s : List α)
    (hmis : ∀ hs : 0 < s.length, a₁ ≠ s[0]'hs) :
    psiAdjustSuffix p a₁ u (phiAdjustSuffix p a₁ u s) = s := by
  rcases s with _ | ⟨b, rest⟩
  · rfl
  · by_cases h2 : 2 ≤ p
    · have hu1 : u[1]? = some (u[1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hne : a₁ ≠ b := hmis (by simp)
      by_cases hb : u[1]'(by omega) = b <;> simp [h2, hu1, hb, hne.symm]
    · simp only [phiAdjustSuffix_cons, h2, false_and, ↓reduceIte]
      exact psiAdjustSuffix_of_not_two_le h2 a₁ u (b :: rest)

private lemma phiAdjustSuffix_psiAdjustSuffix {α : Type*} [DecidableEq α] {p : ℕ} (a₁ : α)
    {u : List α} (hu : p ≤ u.length) (s' : List α)
    (hmis' : ∀ (h2 : 2 ≤ p) (hs' : 0 < s'.length), u[1]'(by omega) ≠ s'[0]'hs') :
    phiAdjustSuffix p a₁ u (psiAdjustSuffix p a₁ u s') = s' := by
  rcases s' with _ | ⟨b', rest⟩
  · rfl
  · by_cases h2 : 2 ≤ p
    · have hu1 : u[1]? = some (u[1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hne : u[1]'(by omega) ≠ b' := hmis' h2 (by simp)
      by_cases hb' : b' = a₁ <;> simp [h2, hu1, hb', hne]
    · rw [psiAdjustSuffix_of_not_two_le h2]; simp [h2]

end PeriodicAndSuffixHelpers

section PhiConstructionAndClaim

/-- Underlying word $\phi(v) \in \Sigma^{w + (k + 1)}$ constructed from $v \in \mathrm{Rep}_{\sigma,
k, w}$ when $w \le k$ (Section 3.2, lines 402–407): decompose $v = \ell x r$ around its unique
major run $x = v[l..r)$ of period $p$ with $p$-suffix $u = a_1 a_2 \cdots a_p$, replace $x$ by
$x' = x a_1$, and adjust $r$ via `phiAdjustSuffix p a₁ u r`. -/
noncomputable def phiWord {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) : WordLen σ (w + (k + 1)) :=
  let l := (majorRunParams hwk v hv).1
  let r := (majorRunParams hwk v hv).2.1
  let p := (majorRunParams hwk v hv).2.2
  let pref := v.1.slice 0 l
  let x := v.1.slice l r
  let u := x.drop (x.length - p)
  let suf := v.1.slice r (w + k)
  have hx_2p : 2 * p ≤ x.length := by
    have hrun := (majorRunParams_isMajorRun hwk v hv).isRun
    dsimp only [x, l, r, p]; rw [List.length_slice_of_le hrun.le_length]; exact hrun.two_mul_le
  have hp1 : 1 ≤ p := (majorRunParams_spec hwk v hv).2.2.1
  let a₁ := x[x.length - p]'(by omega)
  let suf' := phiAdjustSuffix p a₁ u suf
  ⟨pref ++ (x ++ [a₁]) ++ suf', by
    have hrun := (majorRunParams_isMajorRun hwk v hv).isRun
    have hrw := majorRunParams_right_le hwk v hv
    have hlr : l ≤ r := hrun.le
    have hpref_len : pref.length = l := List.length_slice_of_le (hlr.trans hrun.le_length)
    have hx_len : x.length = r - l := List.length_slice_of_le hrun.le_length
    have hsuf_len : suf.length = w + k - r := List.length_slice_of_le (by rw [v.2])
    have hsuf'_len : suf'.length = suf.length := length_phiAdjustSuffix p a₁ u suf
    simp only [List.length_append, List.length_singleton, hpref_len, hx_len, hsuf'_len, hsuf_len]
    dsimp only [l, r] at hlr hrw ⊢; omega⟩

/-- Explicit list-level characterization of `(phiWord hwk v hv).1`. -/
theorem phiWord_val {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k)) (hv : v ∈ repSet σ k w) :
    let l := (majorRunParams hwk v hv).1
    let r := (majorRunParams hwk v hv).2.1
    let p := (majorRunParams hwk v hv).2.2
    let x := v.1.slice l r
    let a₁ := x[x.length - p]'(by
      have hrun := (majorRunParams_isMajorRun hwk v hv).isRun
      have hp1 := (majorRunParams_spec hwk v hv).2.2.1
      dsimp only [x, l, r, p] at *
      rw [List.length_slice_of_le hrun.le_length]; have := hrun.two_mul_le; omega)
    (phiWord hwk v hv).1 =
      v.1.slice 0 l ++ (x ++ [a₁]) ++
        phiAdjustSuffix p a₁ (x.drop (x.length - p)) (v.1.slice r (w + k)) := by rfl

/-- **Section 3.2 Claim (lines 414–429)**: if $v \in \mathrm{Rep}_{\sigma, k, w}$ ($w \le k$) has
major run $x = v[l..r)$ of period $p$ ending in $a_1 a_2 \cdots a_p$, then $x a_1$ at interval
$[l, r + 1)$ is the major run of $\phi(v)$. -/
theorem phiWord_isMajorRun {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) :
    List.IsMajorRun (phiWord hwk v hv).1 (majorRunParams hwk v hv).1
      ((majorRunParams hwk v hv).2.1 + 1) (majorRunParams hwk v hv).2.2 := by
  obtain ⟨hmaj, hpk, hp1, hpw, hrw⟩ := majorRunParams_spec hwk v hv
  set l := (majorRunParams hwk v hv).1
  set r := (majorRunParams hwk v hv).2.1
  set p := (majorRunParams hwk v hv).2.2
  have hlr : l ≤ r := hmaj.isRun.le
  have hr_len : r ≤ v.1.length := hmaj.isRun.le_length
  have h2p : 2 * p ≤ r - l := hmaj.isRun.two_mul_le
  set pref := v.1.slice 0 l
  set x := v.1.slice l r
  set u := x.drop (x.length - p)
  set suf := v.1.slice r (w + k)
  have hpref_len : pref.length = l := List.length_slice_of_le (hlr.trans hr_len)
  have hx_len : x.length = r - l := List.length_slice_of_le hr_len
  have hu_len : u.length = p := by simp [u, hx_len]; omega
  have hsuf_len : suf.length = w + k - r := List.length_slice_of_le (by rw [v.2])
  set a₁ := x[x.length - p]'(by omega)
  set x' := x ++ [a₁]
  have hx'_per : List.IsPPeriodic x' p := isPPeriodic_append_lastPeriod hp1 hmaj.isRun.isPPeriodic
  have hx'_len : x'.length = r - l + 1 := by simp [x', hx_len]
  set suf' := phiAdjustSuffix p a₁ u suf
  have hsuf'_len : suf'.length = w + k - r := (length_phiAdjustSuffix p a₁ u suf).trans hsuf_len
  rw [phiWord_val hwk v hv]
  change List.IsMajorRun (pref ++ x' ++ suf') l (r + 1) p
  rw [show l = pref.length from hpref_len.symm, show r + 1 = pref.length + x'.length by omega,
    isMajorRun_append_iff hp1 hx'_per]
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_, by rw [hpref_len, hsuf'_len, hx'_len]; omega⟩
  · rw [List.getElem_append_left (by omega)]
    simpa only [pref, x, hpref_len] using majorRun_left_mismatch hmaj.isRun (by omega)
  · have hmisR : a₁ ≠ suf[0]'(by omega) := run_right_mismatch_slice hmaj.isRun (by omega)
    have hsub := getElem_append_singleton_sub a₁ hp1 (by omega : 2 * p ≤ x.length)
    rcases hsuf_cons : suf with _ | ⟨b, rest⟩
    · simp [hsuf_cons] at hsuf_len; omega
    · have hb_eq : a₁ ≠ b := by simpa [hsuf_cons] using hmisR
      by_cases h2 : 2 ≤ p
      · have hu1_some : u[1]? = some (x[x.length - p + 1]'(by omega)) := by
          rw [List.getElem?_eq_getElem (by omega)]; simp [u]
        rw [hsub.1 h2]
        by_cases heq : x[x.length - p + 1]'(by omega) = b
        · have hsuf'0 : suf'[0]'hR = a₁ := by simp [suf', hsuf_cons, h2, hu1_some, heq]
          rw [hsuf'0, heq]; exact hb_eq.symm
        · have hsuf'0 : suf'[0]'hR = b := by simp [suf', hsuf_cons, h2, hu1_some, heq]
          rw [hsuf'0]; exact heq
      · have hsuf'0 : suf'[0]'hR = b := by simp [suf', hsuf_cons, h2]
        rw [hsub.2 h2, hsuf'0]; exact hb_eq

/-- For every $v \in \mathrm{Rep}_{\sigma, k, w}$ with $w \le k$, $\phi(v)$ belongs to
$\mathrm{Rep}_{\sigma, k + 1, w}$ (lines 432–434). -/
theorem phiWord_mem_repSet {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) : phiWord hwk v hv ∈ repSet σ (k + 1) w := by
  obtain ⟨_, hpk, hp1, _, hrw⟩ := majorRunParams_spec hwk v hv
  have hmaj' := phiWord_isMajorRun hwk v hv
  exact mem_repSet_of_hasBoundedPeriod_slice (by omega) hp1
    (by have := hmaj'.isRun.le; omega) hmaj'.isRun.hasBoundedPeriod

/-- Canonical major-run parameters of `phiWord hwk v hv`: `(l, r + 1, p)` where `(l, r, p)` are the
major-run parameters of `v`. -/
theorem majorRunParams_phiWord {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) :
    majorRunParams (Nat.le_succ_of_le hwk : w ≤ k + 1) (phiWord hwk v hv)
      (phiWord_mem_repSet hwk v hv) =
      ((majorRunParams hwk v hv).1, (majorRunParams hwk v hv).2.1 + 1,
        (majorRunParams hwk v hv).2.2) :=
  majorRunParams_eq_of_isMajorRun (Nat.le_succ_of_le hwk : w ≤ k + 1)
    (phiWord_mem_repSet hwk v hv) (phiWord_isMajorRun hwk v hv)

/-- The map $\phi : \mathrm{Rep}_{\sigma, k, w} \to \mathrm{Rep}_{\sigma, k + 1, w}$ for $w \le k$
(Section 3.2, lines 402–407). -/
noncomputable def phiRep {σ k w : ℕ} (hwk : w ≤ k) :
    {v : WordLen σ (w + k) // v ∈ repSet σ k w} →
      {v' : WordLen σ (w + (k + 1)) // v' ∈ repSet σ (k + 1) w} :=
  fun v ↦ ⟨phiWord hwk v.1 v.2, phiWord_mem_repSet hwk v.1 v.2⟩

/-- Definitional unfolding of `phiRep`. -/
theorem phiRep_def {σ k w : ℕ} (hwk : w ≤ k)
    (v : {v : WordLen σ (w + k) // v ∈ repSet σ k w}) :
    phiRep hwk v = ⟨phiWord hwk v.1 v.2, phiWord_mem_repSet hwk v.1 v.2⟩ := by rfl

/-- Underlying `WordLen` value of `phiRep hwk v`. -/
@[simp]
theorem phiRep_coe {σ k w : ℕ} (hwk : w ≤ k)
    (v : {v : WordLen σ (w + k) // v ∈ repSet σ k w}) :
    (phiRep hwk v).1 = phiWord hwk v.1 v.2 := by rfl

end PhiConstructionAndClaim

section InverseMapAndBijection

/-- Explicit preimage word $\psi(v') \in \Sigma^{w + k}$ constructed from $v' \in
\mathrm{Rep}_{\sigma, k + 1, w}$ when $w \le k$ (Section 3.2, lines 438–448): decompose $v' =
\ell x' r'$ around its major run $x'$ of period $p$, drop the trailing letter $a_1$ of $x'$ to form
$x$, and adjust $r'$ via `psiAdjustSuffix p a₁ u r'`. -/
noncomputable def psiWord {σ k w : ℕ} (hwk : w ≤ k) (v' : WordLen σ (w + (k + 1)))
    (hv' : v' ∈ repSet σ (k + 1) w) : WordLen σ (w + k) :=
  let hk1 : w ≤ k + 1 := Nat.le_succ_of_le hwk
  let l := (majorRunParams hk1 v' hv').1
  let r' := (majorRunParams hk1 v' hv').2.1
  let p := (majorRunParams hk1 v' hv').2.2
  let pref := v'.1.slice 0 l
  let x := (v'.1.slice l r').dropLast
  let u := x.drop (x.length - p)
  let suf' := v'.1.slice r' (w + (k + 1))
  have hx_2p : 2 * p ≤ x.length := by
    obtain ⟨hmaj', hpk1, _, hpw, _⟩ := majorRunParams_spec hk1 v' hv'
    dsimp only [x, l, r', p] at *
    rw [List.length_dropLast, List.length_slice_of_le hmaj'.isRun.le_length]; omega
  have hp1 : 1 ≤ p := (majorRunParams_spec hk1 v' hv').2.2.1
  let a₁ := x[x.length - p]'(by omega)
  let suf := psiAdjustSuffix p a₁ u suf'
  ⟨pref ++ x ++ suf, by
    obtain ⟨hmaj', hpk1, _, _, hr'w⟩ := majorRunParams_spec hk1 v' hv'
    have hlr' : l ≤ r' := hmaj'.isRun.le
    have hpref_len : pref.length = l := List.length_slice_of_le (hlr'.trans hmaj'.isRun.le_length)
    have hx_len : x.length = r' - l - 1 := by
      dsimp only [x]; rw [List.length_dropLast, List.length_slice_of_le hmaj'.isRun.le_length]
    have hsuf'_len : suf'.length = w + (k + 1) - r' := List.length_slice_of_le (by rw [v'.2])
    have hsuf_len : suf.length = suf'.length := length_psiAdjustSuffix p a₁ u suf'
    simp only [List.length_append, hpref_len, hx_len, hsuf_len, hsuf'_len]
    dsimp only [l, r', p] at hpk1 hp1 hr'w ⊢; omega⟩

/-- Explicit list-level characterization of `(psiWord hwk v' hv').1`. -/
theorem psiWord_val {σ k w : ℕ} (hwk : w ≤ k) (v' : WordLen σ (w + (k + 1)))
    (hv' : v' ∈ repSet σ (k + 1) w) :
    let hk1 : w ≤ k + 1 := Nat.le_succ_of_le hwk
    let l := (majorRunParams hk1 v' hv').1
    let r' := (majorRunParams hk1 v' hv').2.1
    let p := (majorRunParams hk1 v' hv').2.2
    let x := (v'.1.slice l r').dropLast
    let a₁ := x[x.length - p]'(by
      obtain ⟨hmaj', hpk1, hp1, _, _⟩ := majorRunParams_spec hk1 v' hv'
      dsimp only [x, l, r', p] at *
      rw [List.length_dropLast, List.length_slice_of_le hmaj'.isRun.le_length]; omega)
    (psiWord hwk v' hv').1 =
      v'.1.slice 0 l ++ x ++
        psiAdjustSuffix p a₁ (x.drop (x.length - p)) (v'.1.slice r' (w + (k + 1))) := by rfl

/-- The truncated run $x = x'.\mathrm{dropLast}$ at $[l, r' - 1)$ is the major run of
`psiWord hwk v' hv'`. -/
theorem psiWord_isMajorRun {σ k w : ℕ} (hwk : w ≤ k) (v' : WordLen σ (w + (k + 1)))
    (hv' : v' ∈ repSet σ (k + 1) w) :
    let hk1 : w ≤ k + 1 := Nat.le_succ_of_le hwk
    List.IsMajorRun (psiWord hwk v' hv').1
      (majorRunParams hk1 v' hv').1
      ((majorRunParams hk1 v' hv').2.1 - 1)
      (majorRunParams hk1 v' hv').2.2 := by
  intro hk1
  obtain ⟨hmaj', hpk1, hp1, hpw, hr'w⟩ := majorRunParams_spec hk1 v' hv'
  set l := (majorRunParams hk1 v' hv').1
  set r' := (majorRunParams hk1 v' hv').2.1
  set p := (majorRunParams hk1 v' hv').2.2
  have hlr' : l ≤ r' := hmaj'.isRun.le
  have hr'_len : r' ≤ v'.1.length := hmaj'.isRun.le_length
  set pref := v'.1.slice 0 l
  set x' := v'.1.slice l r'
  set x := x'.dropLast
  set u := x.drop (x.length - p)
  set suf' := v'.1.slice r' (w + (k + 1))
  have hpref_len : pref.length = l := List.length_slice_of_le (hlr'.trans hr'_len)
  have hx'_len : x'.length = r' - l := List.length_slice_of_le hr'_len
  have hx_len : x.length = r' - l - 1 := by simp [x, hx'_len]
  have hsuf'_len : suf'.length = w + (k + 1) - r' := List.length_slice_of_le (by rw [v'.2])
  obtain ⟨hx_per, hx'_decomp⟩ :=
    isPPeriodic_dropLast_of_gt_two_mul hp1 hmaj'.isRun.isPPeriodic (by rw [hx'_len]; omega)
  set a₁ := x[x.length - p]'(by omega)
  have hx'_eq : x' = x ++ [a₁] := hx'_decomp
  set suf := psiAdjustSuffix p a₁ u suf'
  have hsuf_len : suf.length = w + (k + 1) - r' :=
    (length_psiAdjustSuffix p a₁ u suf').trans hsuf'_len
  rw [psiWord_val hwk v' hv']
  change List.IsMajorRun (pref ++ x ++ suf) l (r' - 1) p
  rw [show l = pref.length from hpref_len.symm, show r' - 1 = pref.length + x.length by omega,
    isMajorRun_append_iff hp1 hx_per]
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_, by rw [hpref_len, hsuf_len, hx_len]; omega⟩
  · have hx_p1 : x[p - 1]'(by omega) = x'[p - 1]'(by omega) := by simp [x, List.dropLast_eq_take]
    rw [hx_p1]
    simpa only [pref, x', hpref_len] using majorRun_left_mismatch hmaj'.isRun (by omega)
  · have hmisR' : x'[x'.length - p]'(by omega) ≠ suf'[0]'(by omega) :=
      run_right_mismatch_slice hmaj'.isRun (by omega)
    have hsub := getElem_append_singleton_sub a₁ hp1 (by omega : 2 * p ≤ x.length)
    rcases hsuf'_cons : suf' with _ | ⟨b', rest⟩
    · simp [hsuf'_cons] at hsuf'_len; omega
    · have hb'_eq : x'[x'.length - p]'(by omega) ≠ b' := by simpa [hsuf'_cons] using hmisR'
      change a₁ ≠ suf[0]'hR
      by_cases h2 : 2 ≤ p
      · set a₂ := x[x.length - p + 1]'(by omega)
        have hu1_some : u[1]? = some a₂ := by
          rw [List.getElem?_eq_getElem (by simp [u, hx_len]; omega)]; simp [u, a₂]
        have hx'_end : x'[x'.length - p]'(by omega) = a₂ := by simpa [← hx'_eq] using hsub.1 h2
        rw [hx'_end] at hb'_eq
        by_cases heq : b' = a₁
        · have hsuf0 : suf[0]'hR = a₂ := by simp [suf, hsuf'_cons, hu1_some, h2, heq]
          rw [hsuf0, ← heq]; exact hb'_eq.symm
        · have hsuf0 : suf[0]'hR = b' := by simp [suf, hsuf'_cons, hu1_some, h2, heq]
          rw [hsuf0]; exact Ne.symm heq
      · have hx'_end : x'[x'.length - p]'(by omega) = a₁ := by simpa [← hx'_eq] using hsub.2 h2
        rw [hx'_end] at hb'_eq
        have hsuf_eq : suf = b' :: rest := by
          dsimp only [suf]; rw [hsuf'_cons, psiAdjustSuffix_of_not_two_le h2]
        have hsuf0 : suf[0]'hR = b' := by simp [hsuf_eq]
        rwa [hsuf0]

/-- For every $v' \in \mathrm{Rep}_{\sigma, k + 1, w}$ with $w \le k$, $\psi(v')$ belongs to
$\mathrm{Rep}_{\sigma, k, w}$. -/
theorem psiWord_mem_repSet {σ k w : ℕ} (hwk : w ≤ k) (v' : WordLen σ (w + (k + 1)))
    (hv' : v' ∈ repSet σ (k + 1) w) : psiWord hwk v' hv' ∈ repSet σ k w := by
  obtain ⟨_, hpk1, hp1, hpw, hr'w⟩ :=
    majorRunParams_spec (Nat.le_succ_of_le hwk : w ≤ k + 1) v' hv'
  have hmaj := psiWord_isMajorRun hwk v' hv'
  exact mem_repSet_of_hasBoundedPeriod_slice (by omega) hp1 (by omega)
    hmaj.isRun.hasBoundedPeriod

/-- The explicit inverse map $\psi : \mathrm{Rep}_{\sigma, k + 1, w} \to \mathrm{Rep}_{\sigma, k,
w}$ for $w \le k$ (Section 3.2, lines 438–448). -/
noncomputable def psiRep {σ k w : ℕ} (hwk : w ≤ k) :
    {v' : WordLen σ (w + (k + 1)) // v' ∈ repSet σ (k + 1) w} →
      {v : WordLen σ (w + k) // v ∈ repSet σ k w} :=
  fun v' ↦ ⟨psiWord hwk v'.1 v'.2, psiWord_mem_repSet hwk v'.1 v'.2⟩

/-- Definitional unfolding of `psiRep`. -/
theorem psiRep_def {σ k w : ℕ} (hwk : w ≤ k)
    (v' : {v' : WordLen σ (w + (k + 1)) // v' ∈ repSet σ (k + 1) w}) :
    psiRep hwk v' = ⟨psiWord hwk v'.1 v'.2, psiWord_mem_repSet hwk v'.1 v'.2⟩ := by rfl

/-- Underlying `WordLen` value of `psiRep hwk v'`. -/
@[simp]
theorem psiRep_coe {σ k w : ℕ} (hwk : w ≤ k)
    (v' : {v' : WordLen σ (w + (k + 1)) // v' ∈ repSet σ (k + 1) w}) :
    (psiRep hwk v').1 = psiWord hwk v'.1 v'.2 := by rfl

/-- Left-inverse law $\psi(\phi(v)) = v$ on $\mathrm{Rep}_{\sigma, k, w}$ when $w \le k$. -/
@[simp]
theorem psiRep_phiRep {σ k w : ℕ} (hwk : w ≤ k)
    (v : {v : WordLen σ (w + k) // v ∈ repSet σ k w}) :
    psiRep hwk (phiRep hwk v) = v := by
  rcases v with ⟨v, hv⟩
  apply Subtype.ext; apply WordLen.ext
  change (psiWord hwk (phiWord hwk v hv) (phiWord_mem_repSet hwk v hv)).1 = v.1
  obtain ⟨hmaj, hpk, hp1, hpw, hrw⟩ := majorRunParams_spec hwk v hv
  have hpar' := majorRunParams_phiWord hwk v hv
  set l := (majorRunParams hwk v hv).1
  set r := (majorRunParams hwk v hv).2.1
  set p := (majorRunParams hwk v hv).2.2
  have hlr : l ≤ r := hmaj.isRun.le
  have hr_len : r ≤ v.1.length := hmaj.isRun.le_length
  have h2p : 2 * p ≤ r - l := hmaj.isRun.two_mul_le
  set pref := v.1.slice 0 l
  set x := v.1.slice l r
  set u := x.drop (x.length - p)
  set suf := v.1.slice r (w + k)
  have hpref_len : pref.length = l := List.length_slice_of_le (hlr.trans hr_len)
  have hx_len : x.length = r - l := List.length_slice_of_le hr_len
  have hu_len : u.length = p := by simp [u, hx_len]; omega
  set a₁ := x[x.length - p]'(by omega)
  set x' := x ++ [a₁]
  set suf' := phiAdjustSuffix p a₁ u suf
  have hv'_val : (phiWord hwk v hv).1 = pref ++ x' ++ suf' := phiWord_val hwk v hv
  obtain ⟨hsl1, hsl2, hsl3⟩ := slices_of_append_three pref x' suf'
  have hv'_len : (pref ++ x' ++ suf').length = w + (k + 1) := by
    rw [← hv'_val]; exact (phiWord hwk v hv).2
  have hx'_len : x'.length = r - l + 1 := by simp [x', hx_len]
  have hsl1' : (phiWord hwk v hv).1.slice 0 l = pref := by rw [hv'_val, ← hpref_len]; exact hsl1
  have hsl2' : ((phiWord hwk v hv).1.slice l (r + 1)).dropLast = x := by
    have hmid : (phiWord hwk v hv).1.slice l (r + 1) = x' := by
      rw [hv'_val, show l = pref.length from hpref_len.symm,
        show r + 1 = pref.length + x'.length by omega]
      exact hsl2
    rw [hmid]; exact List.dropLast_concat
  have hsl3' : (phiWord hwk v hv).1.slice (r + 1) (w + (k + 1)) = suf' := by
    rw [hv'_val, show r + 1 = pref.length + x'.length by omega, ← hv'_len]; exact hsl3
  rw [psiWord_val hwk (phiWord hwk v hv) (phiWord_mem_repSet hwk v hv)]
  simp only [hpar', hsl1', hsl2', hsl3']
  have hsuf_back : psiAdjustSuffix p a₁ u suf' = suf :=
    psiAdjustSuffix_phiAdjustSuffix a₁ (by omega) suf fun hs ↦ by
      have hsuf_len : suf.length = w + k - r := List.length_slice_of_le (by rw [v.2])
      exact run_right_mismatch_slice hmaj.isRun (by omega)
  rw [hsuf_back]; dsimp only [pref, x, suf]
  rw [← List.slice_eq_append v.1 (Nat.zero_le l) hlr,
    ← List.slice_eq_append v.1 (Nat.zero_le r) hrw]
  have hfull := List.slice_full v.1; rwa [v.2] at hfull

/-- Right-inverse law $\phi(\psi(v')) = v'$ on $\mathrm{Rep}_{\sigma, k + 1, w}$ when $w \le k$. -/
@[simp]
theorem phiRep_psiRep {σ k w : ℕ} (hwk : w ≤ k)
    (v' : {v' : WordLen σ (w + (k + 1)) // v' ∈ repSet σ (k + 1) w}) :
    phiRep hwk (psiRep hwk v') = v' := by
  rcases v' with ⟨v', hv'⟩
  apply Subtype.ext; apply WordLen.ext
  change (phiWord hwk (psiWord hwk v' hv') (psiWord_mem_repSet hwk v' hv')).1 = v'.1
  let hk1 : w ≤ k + 1 := Nat.le_succ_of_le hwk
  obtain ⟨hmaj', hpk1, hp1, hpw, hr'w⟩ := majorRunParams_spec hk1 v' hv'
  have hpar := majorRunParams_eq_of_isMajorRun hwk (psiWord_mem_repSet hwk v' hv')
    (psiWord_isMajorRun hwk v' hv')
  set l := (majorRunParams hk1 v' hv').1
  set r' := (majorRunParams hk1 v' hv').2.1
  set p := (majorRunParams hk1 v' hv').2.2
  have hlr' : l ≤ r' := hmaj'.isRun.le
  have hr'_len : r' ≤ v'.1.length := hmaj'.isRun.le_length
  set pref := v'.1.slice 0 l
  set x' := v'.1.slice l r'
  set x := x'.dropLast
  set u := x.drop (x.length - p)
  set suf' := v'.1.slice r' (w + (k + 1))
  have hpref_len : pref.length = l := List.length_slice_of_le (hlr'.trans hr'_len)
  have hx'_len : x'.length = r' - l := List.length_slice_of_le hr'_len
  have hx_len : x.length = r' - l - 1 := by simp [x, hx'_len]
  have hu_len : u.length = p := by simp [u, hx_len]; omega
  obtain ⟨_, hx'_decomp⟩ :=
    isPPeriodic_dropLast_of_gt_two_mul hp1 hmaj'.isRun.isPPeriodic (by rw [hx'_len]; omega)
  set a₁ := x[x.length - p]'(by omega)
  have hx'_eq : x' = x ++ [a₁] := hx'_decomp
  set suf := psiAdjustSuffix p a₁ u suf'
  have hv_val : (psiWord hwk v' hv').1 = pref ++ x ++ suf := psiWord_val hwk v' hv'
  obtain ⟨hsl1, hsl2, hsl3⟩ := slices_of_append_three pref x suf
  have hv_len : (pref ++ x ++ suf).length = w + k := by
    rw [← hv_val]; exact (psiWord hwk v' hv').2
  have hsl1' : (psiWord hwk v' hv').1.slice 0 l = pref := by
    rw [hv_val, ← hpref_len]; exact hsl1
  have hsl2' : (psiWord hwk v' hv').1.slice l (r' - 1) = x := by
    rw [hv_val, show l = pref.length from hpref_len.symm,
      show r' - 1 = pref.length + x.length by omega]
    exact hsl2
  have hsl3' : (psiWord hwk v' hv').1.slice (r' - 1) (w + k) = suf := by
    rw [hv_val, show r' - 1 = pref.length + x.length by omega, ← hv_len]; exact hsl3
  rw [phiWord_val hwk (psiWord hwk v' hv') (psiWord_mem_repSet hwk v' hv')]
  simp only [hpar, hsl1', hsl2', hsl3']
  have hsuf'_back : phiAdjustSuffix p a₁ u suf = suf' :=
    phiAdjustSuffix_psiAdjustSuffix a₁ (by omega) suf' fun h2 hs' ↦ by
      have hsuf'_len : suf'.length = w + (k + 1) - r' := List.length_slice_of_le (by rw [v'.2])
      have hmid : x'[x'.length - p]'(by omega) ≠ suf'[0]'hs' :=
        run_right_mismatch_slice hmaj'.isRun (by omega)
      have hsub := (getElem_append_singleton_sub a₁ hp1 (by omega : 2 * p ≤ x.length)).1 h2
      have hu1_eq : u[1]'(by omega) = x'[x'.length - p]'(by omega) := by
        rw [show x'[x'.length - p]'(by omega) = x[x.length - p + 1]'(by omega) by
          simpa only [← hx'_eq] using hsub]
        simp [u]
      rwa [hu1_eq]
  rw [hsuf'_back, show x ++ [x[x.length - p]'(by omega)] = x' from hx'_eq.symm]
  dsimp only [pref, x', suf']
  rw [← List.slice_eq_append v'.1 (Nat.zero_le l) hlr',
    ← List.slice_eq_append v'.1 (Nat.zero_le r') hr'w]
  have hfull := List.slice_full v'.1; rwa [v'.2] at hfull

/-- Canonical equivalence $\mathrm{Rep}_{\sigma, k, w} \simeq \mathrm{Rep}_{\sigma, k + 1, w}$ for
$w \le k$ induced by $\phi$ and $\psi$ (**Theorem `t:bijection`**, first part). -/
noncomputable def repSetSuccEquiv (σ : ℕ) {k w : ℕ} (hwk : w ≤ k) :
    {v : WordLen σ (w + k) // v ∈ repSet σ k w} ≃
      {v' : WordLen σ (w + (k + 1)) // v' ∈ repSet σ (k + 1) w} where
  toFun := phiRep hwk
  invFun := psiRep hwk
  left_inv := psiRep_phiRep hwk
  right_inv := phiRep_psiRep hwk

/-- Forward evaluation of `repSetSuccEquiv` is `phiRep`. -/
@[simp]
theorem repSetSuccEquiv_apply {σ k w : ℕ} (hwk : w ≤ k)
    (v : {v : WordLen σ (w + k) // v ∈ repSet σ k w}) :
    repSetSuccEquiv σ hwk v = phiRep hwk v := by rfl

/-- Inverse evaluation of `repSetSuccEquiv` is `psiRep`. -/
@[simp]
theorem repSetSuccEquiv_symm_apply {σ k w : ℕ} (hwk : w ≤ k)
    (v' : {v' : WordLen σ (w + (k + 1)) // v' ∈ repSet σ (k + 1) w}) :
    (repSetSuccEquiv σ hwk).symm v' = psiRep hwk v' := by rfl

/-- **Theorem `t:bijection` (bijectivity)**: when $w \le k$, $\phi$ is a bijection from
$\mathrm{Rep}_{\sigma, k, w}$ onto $\mathrm{Rep}_{\sigma, k + 1, w}$. -/
theorem phiRep_bijective {σ k w : ℕ} (hwk : w ≤ k) :
    Function.Bijective (phiRep (σ := σ) hwk) :=
  (repSetSuccEquiv σ hwk).bijective

end InverseMapAndBijection

section GamechangerConservationAndCorollaries

/-- For $v \in \mathrm{Rep}_{\sigma, k, w}$ ($w \le k$), $\phi(v)$ has the exact same count of
distinct $(k + 1)$-mers as $v$ has distinct $k$-mers (lines 451–452). -/
theorem distinctKMers_phiWord {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) :
    distinctKMers (k + 1) (phiWord hwk v hv) = distinctKMers k v := by
  obtain ⟨hmaj, hpk, _, _, _⟩ := majorRunParams_spec hwk v hv
  have hmaj' := phiWord_isMajorRun hwk v hv
  have hlr : (majorRunParams hwk v hv).1 ≤ (majorRunParams hwk v hv).2.1 := hmaj.isRun.le
  rw [distinctKMers_eq_of_isMajorRun (Nat.le_succ_of_le hwk : w ≤ k + 1) hmaj' (by omega),
    distinctKMers_eq_of_isMajorRun hwk hmaj hpk]
  omega

/-- The $(k + 1)$-suffix of $\phi(v)$ repeats earlier in $\phi(v)$ iff the $k$-suffix of $v$
repeats earlier in $v$ (lines 452–455). -/
theorem suffixRepeated_phiWord_iff {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) :
    suffixRepeated (k + 1) w (phiWord hwk v hv) ↔ suffixRepeated k w v := by
  rw [suffixRepeated_iff_majorRunRight_eq (Nat.le_succ_of_le hwk : w ≤ k + 1)
      (phiWord_mem_repSet hwk v hv),
    majorRunParams_phiWord hwk v hv, suffixRepeated_iff_majorRunRight_eq hwk hv]
  dsimp only; omega

/-- Complement form of `suffixRepeated_phiWord_iff` for `hasUniqueSuffixKMer`. -/
theorem hasUniqueSuffixKMer_phiWord_iff {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) :
    hasUniqueSuffixKMer (k + 1) w (phiWord hwk v hv) ↔ hasUniqueSuffixKMer k w v := by
  rw [hasUniqueSuffixKMer_def, hasUniqueSuffixKMer_def, suffixRepeated_phiWord_iff hwk v hv]

/-- **Theorem `t:bijection` (probability conservation on `phiWord`)**: for every $v \in
\mathrm{Rep}_{\sigma, k, w}$ ($w \le k$), $P_{\sigma, k + 1}(\phi(v)) = P_{\sigma, k}(v)$. -/
theorem probGamechanger_phiWord {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) :
    probGamechanger σ (k + 1) w (phiWord hwk v hv) = probGamechanger σ k w v := by
  rw [probGamechanger_eq_of_mem_repSet (Nat.le_succ_of_le hwk : w ≤ k + 1)
      (phiWord_mem_repSet hwk v hv),
    probGamechanger_eq_of_mem_repSet hwk hv, majorRunParams_phiWord hwk v hv,
    distinctKMers_phiWord hwk v hv]
  dsimp only
  have hiff : (majorRunParams hwk v hv).2.1 + 1 < w + (k + 1) ↔
      (majorRunParams hwk v hv).2.1 < w + k := by omega
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- **Theorem `t:bijection` (probability conservation on `phiRep`)**: for every $v \in
\mathrm{Rep}_{\sigma, k, w}$ ($w \le k$), $P_{\sigma, k + 1}(\phi(v)) = P_{\sigma, k}(v)$. -/
theorem probGamechanger_phiRep {σ k w : ℕ} (hwk : w ≤ k)
    (v : {v : WordLen σ (w + k) // v ∈ repSet σ k w}) :
    probGamechanger σ (k + 1) w (phiRep hwk v).1 = probGamechanger σ k w v.1 :=
  probGamechanger_phiWord hwk v.1 v.2

/-- **Theorem `t:bijection` (complete bundled statement)**: when $w \le k$, $\phi$ is a bijection of
$\mathrm{Rep}_{\sigma, k, w}$ onto $\mathrm{Rep}_{\sigma, k + 1, w}$ satisfying
$P_{\sigma, k}(v) = P_{\sigma, k + 1}(\phi(v))$ for every $v \in \mathrm{Rep}_{\sigma, k, w}$. -/
theorem repSet_bijection_spec {σ k w : ℕ} (hwk : w ≤ k) :
    Function.Bijective (phiRep (σ := σ) hwk) ∧
      ∀ v : {v : WordLen σ (w + k) // v ∈ repSet σ k w},
        probGamechanger σ k w v.1 = probGamechanger σ (k + 1) w (phiRep hwk v).1 :=
  ⟨phiRep_bijective hwk, fun v ↦ (probGamechanger_phiRep hwk v).symm⟩

/-- Bijective conservation of $|\mathrm{Rep}_{\sigma, k, w}|$ under $k \mapsto k + 1$ when
$w \le k$. -/
theorem card_repSet_succ_k_eq (σ : ℕ) {k w : ℕ} (hwk : w ≤ k) :
    (repSet σ (k + 1) w).card = (repSet σ k w).card := by
  rw [← Finset.card_attach, ← Finset.card_attach (s := repSet σ k w)]
  exact Fintype.card_congr (repSetSuccEquiv σ hwk).symm

/-- Bijective conservation of $\sum_{v \in \mathrm{Rep}_{\sigma, k, w}} P_{\sigma, k}(v)$ under
$k \mapsto k + 1$ when $w \le k$. -/
theorem sum_probGamechanger_repSet_succ_k_eq (σ : ℕ) {k w : ℕ} (hwk : w ≤ k) :
    ∑ v' ∈ repSet σ (k + 1) w, probGamechanger σ (k + 1) w v' =
      ∑ v ∈ repSet σ k w, probGamechanger σ k w v := by
  rw [← Finset.sum_attach (repSet σ (k + 1) w), ← Finset.sum_attach (repSet σ k w)]
  change (∑ v' : {v' // v' ∈ repSet σ (k + 1) w}, probGamechanger σ (k + 1) w v'.1) =
    ∑ v : {v // v ∈ repSet σ k w}, probGamechanger σ k w v.1
  exact Fintype.sum_equiv (repSetSuccEquiv σ hwk).symm _ _ fun v' ↦ by
    simpa [phiRep_psiRep hwk v'] using probGamechanger_phiRep hwk (psiRep hwk v')

/-- Direct bijective explanation of $\mathrm{dev}_\sigma(k + 1, w) = \mathrm{dev}_\sigma(k, w)$ for
$w \le k$ (lines 399–400). -/
theorem deviation_succ_k_eq (σ : ℕ) {k w : ℕ} (hwk : w ≤ k) :
    deviation σ (k + 1) w = deviation σ k w := by
  rw [deviation_def, deviation_def, sum_probGamechanger_repSet_succ_k_eq σ hwk,
    card_repSet_succ_k_eq σ hwk]

end GamechangerConservationAndCorollaries

section Witnesses

/-- Concrete binary witness ($\sigma = 2, k = 3, w = 3$) exercising the non-trivial swap branch of
$\phi$ ($p = 2 \ge 2$, nonempty suffix $r = [0]$, and $r[1] = 0 = a_2$):
$v = [0, 1, 0, 1, 0, 0]$ has major run $[0, 1, 0, 1, 0]$ ($u = [1, 0]$, $a_1 = 1, a_2 = 0$), and
$\phi(v) = [0, 1, 0, 1, 0, 1, 1]$ swaps the trailing $0 \mapsto 1$ while preserving
$P_{2, 3}(v) = P_{2, 4}(\phi(v)) = 2 / 3$. -/
theorem phiRep_fin2_swap_witness :
    let v : WordLen 2 (3 + 3) := ⟨[0, 1, 0, 1, 0, 0], rfl⟩
    ∃ hv : v ∈ repSet 2 3 3,
      majorRunParams (by omega) v hv = (0, 5, 2) ∧
        (phiRep (by omega) ⟨v, hv⟩).1.1 = [0, 1, 0, 1, 0, 1, 1] ∧
        probGamechanger 2 3 3 v = 2 / 3 ∧
        probGamechanger 2 4 3 (phiRep (by omega) ⟨v, hv⟩).1 = 2 / 3 := by
  let v : WordLen 2 (3 + 3) := ⟨[0, 1, 0, 1, 0, 0], rfl⟩
  have hv : v ∈ repSet 2 3 3 :=
    (mem_repSet_iff v).mpr ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by ext1; decide⟩
  have hpar : majorRunParams (by omega) v hv = (0, 5, 2) :=
    majorRunParams_eq_of_isMajorRun (by omega) hv (by decide)
  have hphi : (phiRep (by omega) ⟨v, hv⟩).1.1 = [0, 1, 0, 1, 0, 1, 1] := by
    rw [phiRep_coe, phiWord_val (by omega) v hv]; simp [hpar, v, List.slice_def]
  have hprob : probGamechanger 2 3 3 v = 2 / 3 := by
    rw [probGamechanger_eq_of_mem_repSet (by omega) hv,
      majorRunParams_distinctKMers (by omega) v hv, hpar]; norm_num
  exact ⟨hv, hpar, hphi, hprob, (probGamechanger_phiRep (by omega) ⟨v, hv⟩).trans hprob⟩

/-- Concrete binary witness ($\sigma = 2, k = 3, w = 2$) exercising the repeated-suffix branch
($r = w + k$): $v = [0, 1, 0, 1, 0]$ maps under $\phi$ to $[0, 1, 0, 1, 0, 1]$ with
$P_{2, 3}(v) = P_{2, 4}(\phi(v)) = 1 / 2$. -/
theorem phiRep_fin2_suffixRep_witness :
    let v : WordLen 2 (2 + 3) := ⟨[0, 1, 0, 1, 0], rfl⟩
    ∃ hv : v ∈ repSet 2 3 2,
      (phiRep (by omega) ⟨v, hv⟩).1.1 = [0, 1, 0, 1, 0, 1] ∧
        probGamechanger 2 3 2 v = 1 / 2 ∧
        probGamechanger 2 4 2 (phiRep (by omega) ⟨v, hv⟩).1 = 1 / 2 := by
  let v : WordLen 2 (2 + 3) := ⟨[0, 1, 0, 1, 0], rfl⟩
  have hv : v ∈ repSet 2 3 2 :=
    (mem_repSet_iff v).mpr ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by ext1; decide⟩
  have hpar : majorRunParams (by omega) v hv = (0, 5, 2) :=
    majorRunParams_eq_of_isMajorRun (by omega) hv (by decide)
  have hphi : (phiRep (by omega) ⟨v, hv⟩).1.1 = [0, 1, 0, 1, 0, 1] := by
    rw [phiRep_coe, phiWord_val (by omega) v hv]; simp [hpar, v, List.slice_def]
  have hprob : probGamechanger 2 3 2 v = 1 / 2 := by
    rw [probGamechanger_eq_of_mem_repSet (by omega) hv,
      majorRunParams_distinctKMers (by omega) v hv, hpar]; norm_num
  exact ⟨hv, hphi, hprob, (probGamechanger_phiRep (by omega) ⟨v, hv⟩).trans hprob⟩

end Witnesses

end Papers.arxiv_2410_16968
