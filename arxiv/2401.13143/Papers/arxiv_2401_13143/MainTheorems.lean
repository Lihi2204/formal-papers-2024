module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roman Vershynin, "Are most Boolean functions determined by low frequencies?", arXiv:2401.13143,
https://arxiv.org/abs/2401.13143 (2024-01-23). Original paper copyright (c) 2024 Roman
Vershynin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2401_13143.Sampling
public import Papers.arxiv_2401_13143.SignPatterns

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Lower Bounds, Resilience Counting, and Non-Uniqueness Main Theorems

Formalization of Sections 3.4, 3.5, and Theorems 1.2 and 1.3 of Roman Vershynin,
"Are most Boolean functions determined by low frequencies?" (`arXiv:2401.13143`):

1. **Section 3.4 — Uniform quadratic lower bound and Lemma 3.3**:
   The uniform lower-bound predicate `BooleanCube.HasLowerQuadBound`,
   superset monotonicity (`BooleanCube.HasLowerQuadBound.mono`), the binomial Chernoff bound on
   low-degree Walsh counts (`BooleanCube.sum_choose_le_two_pow_mul_exp`), the small-subset count
   bound (`BooleanCube.card_subsets_lt_le_exp`), Lemma 3.3 (`BooleanCube.lemma_lower`), and its
   uniform `powersetCard` counting corollary (`BooleanCube.card_bad_lower_powersetCard_le`).
2. **Section 3.5 — Resilience of complements, double counting, and total count**:
   Resilience of $\Theta^c$ from `HasLowerQuadBound p d Θ`
   (`BooleanCube.isResilient_compl_of_hasLowerQuadBound`), levelwise double counting for monotone
   set predicates (`BooleanCube.card_filter_not_monotone_powersetCard_le`), the total resilient
   subset proportion bound (`BooleanCube.card_non_resilient_le`), and a concrete non-vacuity
   witness on $p = 3, d = 1$ (`BooleanCube.hasLowerQuadBound_witness_p3_d1`).
3. **Theorems 1.3 and 1.2 — Non-uniqueness of most Boolean functions and Boolean subsets**:
   Quantitative ($1 - 2 p^{-10}$) and asymptotic ($1 - \varepsilon$) frequency non-uniqueness for
   all $\alpha \in [0, 1/2)$ (`BooleanCube.theorem_frequencies_of_lt_half`) and $\alpha = 0.49$
   (`BooleanCube.theorem_frequencies`), together with quantitative ($1 - 3 p^{-10}$), asymptotic
   ($1 - \varepsilon$), and explicit strictly-interior marginal witness
   ($0 < \nu(\theta) < |S|^{-1}$) distributional non-uniqueness
   (`BooleanCube.theorem_non_uniqueness_of_lt_half`, `BooleanCube.theorem_non_uniqueness`).

## Main declarations

- `BooleanCube.HasLowerQuadBound`, `BooleanCube.hasLowerQuadBound_def`,
  `BooleanCube.hasLowerQuadBound_iff`, `BooleanCube.hasLowerQuadBound_iff_point_one`,
  `BooleanCube.HasLowerQuadBound.mono`.
- `BooleanCube.sum_choose_le_two_pow_mul_exp`, `BooleanCube.card_subsets_lt_le_exp`,
  `BooleanCube.lemma_lower`, `BooleanCube.card_bad_lower_powersetCard_le`.
- `BooleanCube.isResilient_compl_of_hasLowerQuadBound`,
  `BooleanCube.card_filter_not_monotone_powersetCard_le`, `BooleanCube.card_non_resilient_le`,
  `BooleanCube.hasLowerQuadBound_witness_p3_d1`.
- `BooleanCube.theorem_frequencies_of_lt_half`, `BooleanCube.theorem_frequencies`,
  `BooleanCube.theorem_non_uniqueness_of_lt_half`, `BooleanCube.theorem_non_uniqueness`.

## Source correspondence

All references are to `nonuniqueness-final.tex`:
- Section 3.4 (`\label{s: applying Rudelson}`, lines 544–588):
  - Uniform lower bound `\label{eq: lower}` (lines 553–557): `BooleanCube.HasLowerQuadBound`,
    `BooleanCube.hasLowerQuadBound_iff_point_one`, `BooleanCube.HasLowerQuadBound.mono`.
  - Lemma `\label{lem: lower}` (lines 547–588): `BooleanCube.lemma_lower`,
    `BooleanCube.card_bad_lower_powersetCard_le`.
- Section 3.5 (`\label{s: completion}`, lines 591–635):
  - `BooleanCube.sum_choose_le_two_pow_mul_exp`, `BooleanCube.card_subsets_lt_le_exp`,
    `BooleanCube.isResilient_compl_of_hasLowerQuadBound`,
    `BooleanCube.card_filter_not_monotone_powersetCard_le`, `BooleanCube.card_non_resilient_le`.
- Theorem `\label{thm: frequencies}` (Section 1.2, lines 184–191):
  `BooleanCube.theorem_frequencies_of_lt_half`, `BooleanCube.theorem_frequencies`.
- Theorem `\label{thm: non-uniqueness}` (Section 1.1, lines 140–153):
  `BooleanCube.theorem_non_uniqueness_of_lt_half`, `BooleanCube.theorem_non_uniqueness`.

## Formalization Notes

1. In `nonuniqueness-final.tex` (Section 3.4,
   lines 550–557), $|\Theta| = 0.1 \cdot 2^p$ is non-integral since $2^p$ is a power of $2$.
   `BooleanCube.lemma_lower` rounds the sample size to $N = \lceil 0.1 \cdot 2^p \rceil$, ensuring
   $0.1 \cdot 2^p \le N \le 2^p$ and yielding the uniform lower bound
   $2^{-p} \sum_{\theta \in \Theta} \langle w(\theta), b \rangle^2 \ge 0.09 \|b\|_2^2$
   (equivalently $(0.1 \cdot 2^p)^{-1} \sum_{\theta \in \Theta} \langle w(\theta), b \rangle^2
   \ge 0.9 \|b\|_2^2$).
2. In `nonuniqueness-final.tex` (Section 3.5, lines 601–602), the argument invokes subset-heredity
   of resilience ("since a subset of a resilient subset is resilient"), which fails in general
   (see `HyperplaneArrangement.not_isResilient_subset_fin_two`). `BooleanCube.card_non_resilient_le`
   avoids subset-heredity of resilience by applying levelwise double counting
   (`BooleanCube.card_filter_not_monotone_powersetCard_le`) directly to the superset-monotone
   predicate `BooleanCube.HasLowerQuadBound` and transferring via
   `BooleanCube.isResilient_compl_of_hasLowerQuadBound`.
3. In `nonuniqueness-final.tex` (Section 1.1, line 145), the informal comment states that at most
   $2^{c 2^p}$ subsets ($c \in (0, 1)$) fail non-uniqueness, whereas the proof in Sections 3.4–3.5
   via Lemma `\label{lem: lower}` yields failure probability $O(p^{-10})$. Formalized here with the
   explicit $1 - 2 p^{-10}$ and $1 - 3 p^{-10}$ tail bounds (the extra $2^{-2^p} \le p^{-10}$
   accounts for $\emptyset$, which carries no uniform distribution) and the resulting
   $1 - \varepsilon$ asymptotic statements.
4. In `nonuniqueness-final.tex` (Theorems `\label{thm: non-uniqueness}` and
   `\label{thm: frequencies}`, lines 142 and 190), the frequency threshold $0.49 p$ is interpreted
   as $\lfloor 0.49 p \rfloor$ (and $\lfloor \alpha p \rfloor$ for $\alpha \in [0, 1/2)$).
-/

@[expose] public section

noncomputable section

namespace BooleanCube

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

private lemma sum_instFintypeBoolCube_eq {p : ℕ} (g : (Fin p → Bool) → ℝ) :
    @Finset.sum (Fin p → Bool) ℝ _
      (@Finset.univ (Fin p → Bool) BooleanFunction.instFintypeBoolCube) g =
      @Finset.sum (Fin p → Bool) ℝ _ (@Finset.univ (Fin p → Bool) Pi.instFintype) g := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [@Finset.mem_univ _ BooleanFunction.instFintypeBoolCube,
    @Finset.mem_univ _ Pi.instFintype]

private lemma binomial_half_Iic_eq (n b : ℕ) :
    Bin(n, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)).real (Set.Iic b) =
      (∑ k ∈ Finset.range (b + 1), (n.choose k : ℝ)) * ((2 : ℝ) ^ n)⁻¹ := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  rw [ProbabilityTheory.binomial_real_Iic_eq_sum n b q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkn : k ≤ n
  · have hq : (q : ℝ) = (2 : ℝ)⁻¹ := by change (1 / 2 : ℝ) = (2 : ℝ)⁻¹; norm_num
    have h12 : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [hq, h12, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn, inv_pow]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hkn), Nat.cast_zero, zero_mul, zero_mul, zero_mul]

private lemma ten_mul_le_pointZeroNine_mul_two_pow {p : ℕ} (hp : 12 ≤ p) :
    10 * (p : ℝ) ≤ (0.09 : ℝ) * (2 : ℝ) ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm12 : (12 : ℝ) ≤ m := by exact_mod_cast hm
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith

private lemma exp_neg_pointZeroNine_mul_two_pow_le {p : ℕ} (hp : 12 ≤ p) :
    Real.exp (-0.09 * (2 : ℝ) ^ p) ≤ (p : ℝ) ^ (-10 : ℤ) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hlog : Real.log (p : ℝ) ≤ p := (Real.log_le_sub_one_of_pos hp_pos).trans (by linarith)
  have h10 : 10 * Real.log (p : ℝ) ≤ (0.09 : ℝ) * (2 : ℝ) ^ p :=
    (mul_le_mul_of_nonneg_left hlog (by norm_num)).trans (ten_mul_le_pointZeroNine_mul_two_pow hp)
  calc
    Real.exp (-0.09 * (2 : ℝ) ^ p)
        ≤ Real.exp (-(10 * Real.log (p : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (((10 : ℕ) : ℝ) * Real.log (p : ℝ)))⁻¹ := by
        rw [Real.exp_neg]; norm_num
    _ = ((p : ℝ) ^ (10 : ℕ))⁻¹ := by
        rw [Real.exp_nat_mul, Real.exp_log hp_pos]
    _ = (p : ℝ) ^ (-10 : ℤ) := by
        rw [← zpow_natCast (p : ℝ) 10, ← zpow_neg]
        rfl

private lemma inv_two_pow_two_pow_le_zpow {p : ℕ} (hp : 12 ≤ p) :
    ((2 : ℝ) ^ (2 ^ p))⁻¹ ≤ (p : ℝ) ^ (-10 : ℤ) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_le_pow : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
  have h10p_le : 10 * p ≤ 2 ^ p := by
    have hR : (10 * p : ℝ) ≤ (0.09 : ℝ) * (2 : ℝ) ^ p := by
      simpa [mul_assoc] using ten_mul_le_pointZeroNine_mul_two_pow hp
    have hR2 : (10 * p : ℝ) ≤ (2 : ℝ) ^ p := hR.trans (by
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) p])
    exact_mod_cast hR2
  have hpow : (p : ℝ) ^ 10 ≤ (2 : ℝ) ^ (2 ^ p) := by
    calc
      (p : ℝ) ^ 10 ≤ ((2 ^ p : ℕ) : ℝ) ^ 10 :=
        pow_le_pow_left₀ hp_pos.le (by exact_mod_cast hp_le_pow) 10
      _ = (2 : ℝ) ^ (10 * p) := by
        push_cast
        rw [← pow_mul, mul_comm p 10]
      _ ≤ (2 : ℝ) ^ (2 ^ p) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h10p_le
  have hinv := inv_anti₀ (pow_pos hp_pos 10) hpow
  rwa [← zpow_natCast (p : ℝ) 10, ← zpow_neg] at hinv

/-! ### Section 3.4: Uniform Quadratic Lower Bound and Lemma 3.3 -/

section LowerBoundAndSampling

/-- Uniform quadratic lower bound: a subset $\Theta \subseteq \{0, 1\}^p$ satisfies
`HasLowerQuadBound p d Θ` when
$2^{-p} \sum_{\theta \in \Theta} \langle w(\theta), b \rangle^2 \ge 0.09 \|b\|_2^2$
for all $b \in \mathbb{R}^{\binom{p}{\le d}}$. -/
def HasLowerQuadBound (p d : ℕ) (Θ : Finset (Fin p → Bool)) : Prop :=
  ∀ b : EuclideanSpace ℝ {J : Finset (Fin p) // J.card ≤ d},
    (0.09 : ℝ) * ‖b‖ ^ 2 ≤ ((2 : ℝ) ^ p)⁻¹ * ∑ θ ∈ Θ, ⟪wVec p d θ, b⟫_ℝ ^ 2

/-- Definitional unfolding of `BooleanCube.HasLowerQuadBound`. -/
lemma hasLowerQuadBound_def (p d : ℕ) (Θ : Finset (Fin p → Bool)) :
    HasLowerQuadBound p d Θ =
      (∀ b : EuclideanSpace ℝ {J : Finset (Fin p) // J.card ≤ d},
        (0.09 : ℝ) * ‖b‖ ^ 2 ≤ ((2 : ℝ) ^ p)⁻¹ * ∑ θ ∈ Θ, ⟪wVec p d θ, b⟫_ℝ ^ 2) :=
  rfl

/-- Characterization of `BooleanCube.HasLowerQuadBound`. -/
@[simp, grind =]
lemma hasLowerQuadBound_iff (p d : ℕ) (Θ : Finset (Fin p → Bool)) :
    HasLowerQuadBound p d Θ ↔
      ∀ b : EuclideanSpace ℝ {J : Finset (Fin p) // J.card ≤ d},
        (0.09 : ℝ) * ‖b‖ ^ 2 ≤ ((2 : ℝ) ^ p)⁻¹ * ∑ θ ∈ Θ, ⟪wVec p d θ, b⟫_ℝ ^ 2 :=
  Iff.rfl

/-- Equivalent $(0.1 \cdot 2^p)$-normalized formulation of `BooleanCube.HasLowerQuadBound`:
$(0.1 \cdot 2^p)^{-1} \sum_{\theta \in \Theta} \langle w(\theta), b \rangle^2 \ge 0.9 \|b\|_2^2$.
-/
lemma hasLowerQuadBound_iff_point_one (p d : ℕ) (Θ : Finset (Fin p → Bool)) :
    HasLowerQuadBound p d Θ ↔
      ∀ b : EuclideanSpace ℝ {J : Finset (Fin p) // J.card ≤ d},
        (0.9 : ℝ) * ‖b‖ ^ 2 ≤
          ((0.1 : ℝ) * (2 : ℝ) ^ p)⁻¹ * ∑ θ ∈ Θ, ⟪wVec p d θ, b⟫_ℝ ^ 2 := by
  rw [hasLowerQuadBound_iff]
  refine forall_congr' fun b ↦ ?_
  have h10 : ((0.1 : ℝ) * (2 : ℝ) ^ p)⁻¹ = 10 * ((2 : ℝ) ^ p)⁻¹ := by
    rw [mul_inv, show (0.1 : ℝ)⁻¹ = 10 by norm_num]
  rw [h10, mul_assoc]
  constructor <;> intro h <;> linarith

/-- Superset monotonicity of `BooleanCube.HasLowerQuadBound`: if `Θ₁ ⊆ Θ₂` and
`HasLowerQuadBound p d Θ₁`, then `HasLowerQuadBound p d Θ₂`. -/
theorem HasLowerQuadBound.mono {p d : ℕ} {Θ₁ Θ₂ : Finset (Fin p → Bool)}
    (h : HasLowerQuadBound p d Θ₁) (hsub : Θ₁ ⊆ Θ₂) : HasLowerQuadBound p d Θ₂ := by
  rw [hasLowerQuadBound_iff] at h ⊢
  intro b
  refine (h b).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _

/-- **Binomial Chernoff upper bound on low-degree Walsh counts**: for $\alpha \in [0, 1/2)$ and
$d = \lfloor \alpha p \rfloor$, $\binom{p}{\le d} \le 2^p \exp(-((1 - 2\alpha)^2 / 4) p)$. -/
theorem sum_choose_le_two_pow_mul_exp {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (p : ℕ) :
    (Fintype.card {J : Finset (Fin p) // J.card ≤ Nat.floor (α * p)} : ℝ) ≤
      (2 : ℝ) ^ p * Real.exp (-((1 - 2 * α) ^ 2 / 4) * p) := by
  let d := Nat.floor (α * p)
  rw [card_sub_card_le_eq_sum_choose, Nat.cast_sum]
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hbin := binomial_half_Iic_eq p d
  let δ : ℝ := 1 - 2 * α
  have hδ0 : 0 ≤ δ := by linarith [hα.2]
  have hsub : Set.Iic d ⊆ {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((q : ℝ) * p)} := by
    intro k hk
    have hk_le : (k : ℝ) ≤ α * p :=
      (Nat.cast_le.mpr hk).trans (Nat.floor_le (mul_nonneg hα.1 (Nat.cast_nonneg p)))
    have hq : (q : ℝ) = 1 / 2 := rfl
    have heq : (1 - δ) * ((q : ℝ) * p) = α * p := by rw [hq]; dsimp [δ]; ring
    rwa [Set.mem_ofPred_eq, heq]
  have hprob : Bin(p, q).real (Set.Iic d) ≤ Real.exp (-((q : ℝ) * p) * δ ^ 2 / 2) :=
    (measureReal_mono hsub).trans (ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp p q hδ0)
  have hexp : -((q : ℝ) * p) * δ ^ 2 / 2 = -((1 - 2 * α) ^ 2 / 4) * p := by
    have hq : (q : ℝ) = 1 / 2 := rfl
    rw [hq]
    dsimp [δ]
    ring
  rw [hexp, hbin] at hprob
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  calc
    ∑ k ∈ Finset.range (d + 1), (p.choose k : ℝ)
        = (2 : ℝ) ^ p * ((∑ k ∈ Finset.range (d + 1), (p.choose k : ℝ)) * ((2 : ℝ) ^ p)⁻¹) := by
          field_simp [h2p.ne']
    _ ≤ (2 : ℝ) ^ p * Real.exp (-((1 - 2 * α) ^ 2 / 4) * p) :=
          mul_le_mul_of_nonneg_left hprob h2p.le

/-- **Chernoff bound on the number of small subsets of the Boolean cube**: for $p \in \mathbb{N}$
and $N = \lceil 0.1 \cdot 2^p \rceil$, the number of subsets $\Theta \subseteq \{0, 1\}^p$ with
$|\Theta| < N$ is at most $\exp(-0.09 \cdot 2^p) \cdot 2^{2^p}$. -/
theorem card_subsets_lt_le_exp (p : ℕ) :
    let N := Nat.ceil ((0.1 : ℝ) * (2 : ℝ) ^ p)
    ((Finset.univ.filter (fun Θ : Finset (Fin p → Bool) ↦ Θ.card < N)).card : ℝ) ≤
      Real.exp (-0.09 * (2 : ℝ) ^ p) * (2 : ℝ) ^ (2 ^ p) := by
  intro N
  have hp_pos : (0 : ℝ) < (0.1 : ℝ) * (2 : ℝ) ^ p := by positivity
  have hN_pos : 0 < N := Nat.ceil_pos.mpr hp_pos
  have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
  have hK : Fintype.card (Fin p → Bool) = 2 ^ p := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hpart :
      Finset.univ.filter (fun Θ : Finset (Fin p → Bool) ↦ Θ.card < N) =
        (Finset.range N).biUnion
          (fun k ↦ (Finset.univ : Finset (Fin p → Bool)).powersetCard k) := by
    ext Θ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨Θ.card, h, rfl⟩, fun ⟨k, hk, hcard⟩ ↦ hcard ▸ hk⟩
  have hcard :
      (Finset.univ.filter (fun Θ : Finset (Fin p → Bool) ↦ Θ.card < N)).card =
        ∑ k ∈ Finset.range N, (2 ^ p).choose k := by
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ, hK]
    · intro k₁ _ k₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro Θ h₁ h₂
      exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hbin := binomial_half_Iic_eq (2 ^ p) (N - 1)
  rw [hN_eq] at hbin
  have hsub : Set.Iic (N - 1) ⊆ {k : ℕ | (k : ℝ) ≤ (1 - (0.6 : ℝ)) * ((q : ℝ) * (2 ^ p : ℕ))} := by
    intro k hk
    have hk_lt : k < N := lt_of_le_of_lt hk (Nat.sub_lt hN_pos zero_lt_one)
    have hk_real : (k : ℝ) < (0.1 : ℝ) * (2 : ℝ) ^ p := Nat.lt_ceil.mp hk_lt
    have hq : (q : ℝ) = 1 / 2 := rfl
    have heq : (1 - (0.6 : ℝ)) * ((q : ℝ) * (2 ^ p : ℕ)) = (0.2 : ℝ) * (2 : ℝ) ^ p := by
      rw [hq, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [Set.mem_ofPred_eq, heq]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    linarith
  have hprob :
      Bin(2 ^ p, q).real (Set.Iic (N - 1)) ≤
        Real.exp (-((q : ℝ) * (2 ^ p : ℕ)) * (0.6 : ℝ) ^ 2 / 2) :=
    (measureReal_mono hsub).trans
      (ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp (2 ^ p) q (by norm_num))
  have hexp : -((q : ℝ) * (2 ^ p : ℕ)) * (0.6 : ℝ) ^ 2 / 2 = -0.09 * (2 : ℝ) ^ p := by
    have hq : (q : ℝ) = 1 / 2 := rfl
    rw [hq, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hexp, hbin] at hprob
  have h2K : (0 : ℝ) < (2 : ℝ) ^ (2 ^ p) := by positivity
  rw [hcard, Nat.cast_sum]
  calc
    ∑ k ∈ Finset.range N, ((2 ^ p).choose k : ℝ)
        = (∑ k ∈ Finset.range N, ((2 ^ p).choose k : ℝ)) * ((2 : ℝ) ^ (2 ^ p))⁻¹ *
            (2 : ℝ) ^ (2 ^ p) := by
          field_simp [h2K.ne']
    _ ≤ Real.exp (-0.09 * (2 : ℝ) ^ p) * (2 : ℝ) ^ (2 ^ p) :=
          mul_le_mul_of_nonneg_right hprob h2K.le

/-- **Uniform quadratic lower bound for random subsets**: there is an absolute constant $C > 0$
such that whenever $C \binom{p}{\le d} \log \binom{p}{\le d} \le 2^p$ and
$\Theta \subseteq \{0, 1\}^p$ is a uniform random subset of cardinality
$N = \lceil 0.1 \cdot 2^p \rceil$, `BooleanCube.HasLowerQuadBound p d Θ` holds with probability at
least $1 - p^{-10}$. -/
theorem lemma_lower :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p d : ℕ),
        let k := Fintype.card {J : Finset (Fin p) // J.card ≤ d}
        C * k * Real.log k ≤ (2 : ℝ) ^ p →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
          (I : Ω → {Θ : Finset (Fin p → Bool) // Θ.card = Nat.ceil ((0.1 : ℝ) * (2 : ℝ) ^ p)}),
          ProbabilityTheory.IsUniformFintype I μ →
          1 - (p : ℝ) ^ (-10 : ℤ) ≤ μ.real {ω | HasLowerQuadBound p d (I ω).1} := by
  obtain ⟨C₀, hC₀, hsampling⟩ := sampling_without_replacement_quadratic
  refine ⟨10 * C₀, by positivity, fun p d hk_lb Ω _ μ I hI ↦ ?_⟩
  let k : ℕ := Fintype.card {J : Finset (Fin p) // J.card ≤ d}
  let N : ℕ := Nat.ceil ((0.1 : ℝ) * (2 : ℝ) ^ p)
  have hK_card : Fintype.card (Fin p → Bool) = 2 ^ p := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hNK : N ≤ 2 ^ p := Nat.ceil_le.mpr (by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith [pow_pos (two_pos : (0 : ℝ) < 2) p])
  have hα_ne : Nonempty {Θ : Finset (Fin p → Bool) // Θ.card = N} := by
    obtain ⟨Θ₀, -, hΘ₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin p → Bool)))
      (by simpa only [Finset.card_univ, hK_card] using hNK)
    exact ⟨⟨Θ₀, hΘ₀⟩⟩
  have hμ_prob : IsProbabilityMeasure μ := hI.isProbabilityMeasure
  by_cases hpd0 : p = 0 ∨ d = 0
  · have hsub : Subsingleton {J : Finset (Fin p) // J.card ≤ d} := by
      refine ⟨fun J₁ J₂ ↦ Subtype.ext ?_⟩
      rcases hpd0 with rfl | rfl
      · exact (Finset.eq_empty_of_isEmpty J₁.1).trans (Finset.eq_empty_of_isEmpty J₂.1).symm
      · exact (Finset.card_eq_zero.mp (Nat.le_zero.mp J₁.2)).trans
          (Finset.card_eq_zero.mp (Nat.le_zero.mp J₂.2)).symm
    let J₀ : {J : Finset (Fin p) // J.card ≤ d} := ⟨∅, by simp⟩
    have hall : {ω : Ω | HasLowerQuadBound p d (I ω).1} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hasLowerQuadBound_iff]
      intro b
      have hnorm : ‖b‖ ^ 2 = (b J₀) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_eq_single J₀ (fun J _ hJ ↦ absurd (Subsingleton.elim J J₀) hJ)
          (fun hJ ↦ absurd (Finset.mem_univ J₀) hJ)
      have hinner : ∀ θ : Fin p → Bool, ⟪wVec p d θ, b⟫_ℝ = b J₀ := fun θ ↦ by
        rw [PiLp.inner_apply,
          Finset.sum_eq_single J₀ (fun J _ hJ ↦ absurd (Subsingleton.elim J J₀) hJ)
            (fun hJ ↦ absurd (Finset.mem_univ J₀) hJ),
          RCLike.inner_apply, conj_trivial, wVec_apply]
        change b J₀ * BooleanFunction.walshChar ∅ θ = b J₀
        rw [BooleanFunction.walshChar_empty, mul_one]
      simp_rw [hinner, Finset.sum_const, (I ω).2, nsmul_eq_mul, ← hnorm]
      have hN_ge : (0.1 : ℝ) * (2 : ℝ) ^ p ≤ (N : ℝ) := Nat.le_ceil _
      have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
      calc
        (0.09 : ℝ) * ‖b‖ ^ 2 ≤ (0.1 : ℝ) * ‖b‖ ^ 2 := by nlinarith [sq_nonneg ‖b‖]
        _ = ((2 : ℝ) ^ p)⁻¹ * ((0.1 : ℝ) * (2 : ℝ) ^ p * ‖b‖ ^ 2) := by
          field_simp [h2p_pos.ne']
        _ ≤ ((2 : ℝ) ^ p)⁻¹ * ((N : ℝ) * ‖b‖ ^ 2) := by gcongr
    rw [hall, probReal_univ]
    have hp_zpow : (0 : ℝ) ≤ (p : ℝ) ^ (-10 : ℤ) := by positivity
    linarith
  · push Not at hpd0
    obtain ⟨hp0, hd0⟩ := hpd0
    by_cases hp1 : p = 1
    · subst hp1
      rw [show (1 : ℝ) - ((1 : ℕ) : ℝ) ^ (-10 : ℤ) = 0 by norm_num]
      exact measureReal_nonneg
    · have hp2 : 2 ≤ p := by omega
      have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0)
      have hk_ge : p + 1 ≤ k := by
        let f : Option (Fin p) → {J : Finset (Fin p) // J.card ≤ d} := fun o ↦
          match o with
          | none => ⟨∅, by simp⟩
          | some i => ⟨{i}, by simpa using hd1⟩
        have hf_inj : Function.Injective f := by
          rintro (_ | i) (_ | j) hEq
          · rfl
          · exfalso
            have := congrArg (fun x : {J : Finset (Fin p) // J.card ≤ d} ↦ x.1.card) hEq
            simp [f] at this
          · exfalso
            have := congrArg (fun x : {J : Finset (Fin p) // J.card ≤ d} ↦ x.1.card) hEq
            simp [f] at this
          · congr 1
            have := congrArg Subtype.val hEq
            simpa [f] using this
        simpa [Fintype.card_option, Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
      have hpk : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : p ≤ k)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hzpow_le : (k : ℝ) ^ (-10 : ℤ) ≤ (p : ℝ) ^ (-10 : ℤ) := by
        rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by rfl, zpow_neg, zpow_neg, zpow_natCast,
          zpow_natCast]
        exact inv_anti₀ (pow_pos hp_pos 10) (pow_le_pow_left₀ hp_pos.le hpk 10)
      have hN_lb : C₀ * k * Real.log k ≤ (N : ℝ) := by
        have hN_ge : (0.1 : ℝ) * (2 : ℝ) ^ p ≤ (N : ℝ) := Nat.le_ceil _
        calc
          C₀ * k * Real.log k = 0.1 * (10 * C₀ * k * Real.log k) := by ring
          _ ≤ 0.1 * (2 : ℝ) ^ p := by gcongr
          _ ≤ (N : ℝ) := hN_ge
      let K : ℕ := 2 ^ p
      let eΘ : (Fin p → Bool) ≃ Fin K := Fintype.equivFinOfCardEq hK_card
      let eJ : {J : Finset (Fin p) // J.card ≤ d} ≃ Fin k := Fintype.equivFin _
      let x : Fin K → EuclideanSpace ℝ (Fin k) := fun i ↦
        WithLp.toLp 2 (fun j ↦ wVec p d (eΘ.symm i) (eJ.symm j))
      have hx_iso : (K : ℝ)⁻¹ • ∑ i : Fin K, outerProd (x i) = 1 := by
        ext a b
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
        simp_rw [outerProd_apply]
        have hsum_θ :
            (∑ i : Fin K, x i a * x i b) =
              ∑ θ : Fin p → Bool,
                BooleanFunction.walshChar (eJ.symm a).1 θ *
                  BooleanFunction.walshChar (eJ.symm b).1 θ := by
          rw [← eΘ.symm.sum_comp]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change wVec p d (eΘ.symm i) (eJ.symm a) * wVec p d (eΘ.symm i) (eJ.symm b) = _
          simp_rw [wVec_apply]
        have hinner_eq :
            (K : ℝ)⁻¹ *
                (∑ θ : Fin p → Bool,
                  BooleanFunction.walshChar (eJ.symm a).1 θ *
                    BooleanFunction.walshChar (eJ.symm b).1 θ) =
              BooleanFunction.cubeInner (BooleanFunction.walshChar (eJ.symm a).1)
                (BooleanFunction.walshChar (eJ.symm b).1) := by
          rw [BooleanFunction.cubeInner_def, BooleanFunction.cubeExpect_def, Fintype.card_fin,
            sum_instFintypeBoolCube_eq, div_eq_inv_mul]
          dsimp only [K]
          push_cast
          rfl
        rw [hsum_θ, hinner_eq, BooleanFunction.cubeInner_walshChar]
        have hiff : (eJ.symm a).1 = (eJ.symm b).1 ↔ a = b :=
          ⟨fun h ↦ eJ.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
        by_cases hab : a = b
        · simp [hab, Matrix.one_apply]
        · simp [hab, mt hiff.mp hab]
      have hx_norm : ∀ i : Fin K, ‖x i‖ ≤ 10 * Real.sqrt k := fun i ↦ by
        have hsq : ‖x i‖ ^ 2 = (k : ℝ) := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have hsum_j :
              (∑ j : Fin k, (x i j) ^ 2) =
                ∑ J : {J : Finset (Fin p) // J.card ≤ d}, (wVec p d (eΘ.symm i) J) ^ 2 := by
            rw [← eJ.symm.sum_comp]
          rw [hsum_j, ← EuclideanSpace.real_norm_sq_eq, norm_wVec_sq]
        have hnorm : ‖x i‖ = Real.sqrt k := by
          rw [← Real.sqrt_sq (norm_nonneg (x i)), hsq]
        linarith [Real.sqrt_nonneg (k : ℝ)]
      let eCard : {Θ : Finset (Fin p → Bool) // Θ.card = N} ≃ {s : Finset (Fin K) // s.card = N} :=
        { toFun := fun Θ ↦ ⟨Θ.1.map eΘ.toEmbedding, by rw [Finset.card_map, Θ.2]⟩
          invFun := fun s ↦ ⟨s.1.map eΘ.symm.toEmbedding, by rw [Finset.card_map, s.2]⟩
          left_inv := fun Θ ↦ Subtype.ext (by ext θ; simp)
          right_inv := fun s ↦ Subtype.ext (by ext i; simp) }
      let I' : Ω → {s : Finset (Fin K) // s.card = N} := eCard ∘ I
      have hI' : ProbabilityTheory.IsUniformFintype I' μ := hI.comp_equiv eCard
      have hconc := hsampling k K N hNK hN_lb x hx_iso hx_norm I' hI'
      have hsub :
          {ω : Ω |
            ((0.9 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤
              (N : ℝ)⁻¹ • ∑ i ∈ (I' ω).1, outerProd (x i) ∧
            (N : ℝ)⁻¹ • ∑ i ∈ (I' ω).1, outerProd (x i) ≤
              (1.1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) ∧
            ∀ b : EuclideanSpace ℝ (Fin k),
              (0.9 : ℝ) * ‖b‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i ∈ (I' ω).1, ⟪x i, b⟫_ℝ ^ 2} ⊆
          {ω : Ω | HasLowerQuadBound p d (I ω).1} := by
        intro ω hω
        rw [Set.mem_ofPred_eq, hasLowerQuadBound_iff]
        intro b
        let b' : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j ↦ b (eJ.symm j))
        have hb'_sq : ‖b'‖ ^ 2 = ‖b‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← eJ.symm.sum_comp]
        have hinner_pt : ∀ θ : Fin p → Bool, ⟪x (eΘ θ), b'⟫_ℝ = ⟪wVec p d θ, b⟫_ℝ := fun θ ↦ by
          rw [PiLp.inner_apply, PiLp.inner_apply, ← eJ.symm.sum_comp]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial]
          change b (eJ.symm j) * wVec p d (eΘ.symm (eΘ θ)) (eJ.symm j) = _
          rw [eΘ.symm_apply_apply]
        have hsum_eq : ∑ i ∈ (I' ω).1, ⟪x i, b'⟫_ℝ ^ 2 = ∑ θ ∈ (I ω).1, ⟪wVec p d θ, b⟫_ℝ ^ 2 := by
          change ∑ i ∈ (I ω).1.map eΘ.toEmbedding, ⟪x i, b'⟫_ℝ ^ 2 = _
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun θ _ ↦ by simp [hinner_pt θ]
        have hquad := hω.2 b'
        rw [hb'_sq, hsum_eq] at hquad
        have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
        have hN_ge : (0.1 : ℝ) * (2 : ℝ) ^ p ≤ (N : ℝ) := Nat.le_ceil _
        have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
        have hmul : (0.9 : ℝ) * (N : ℝ) * ‖b‖ ^ 2 ≤ ∑ θ ∈ (I ω).1, ⟪wVec p d θ, b⟫_ℝ ^ 2 := by
          have h := mul_le_mul_of_nonneg_left hquad hN_pos.le
          have hlhs : (N : ℝ) * ((0.9 : ℝ) * ‖b‖ ^ 2) = (0.9 : ℝ) * (N : ℝ) * ‖b‖ ^ 2 := by ring
          have hrhs : (N : ℝ) * ((N : ℝ)⁻¹ * ∑ θ ∈ (I ω).1, ⟪wVec p d θ, b⟫_ℝ ^ 2) =
              ∑ θ ∈ (I ω).1, ⟪wVec p d θ, b⟫_ℝ ^ 2 := by
            rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
          rwa [hlhs, hrhs] at h
        have h009 : (0.09 : ℝ) * (2 : ℝ) ^ p * ‖b‖ ^ 2 ≤ (0.9 : ℝ) * (N : ℝ) * ‖b‖ ^ 2 := by
          have h09 : (0.09 : ℝ) * (2 : ℝ) ^ p = (0.9 : ℝ) * ((0.1 : ℝ) * (2 : ℝ) ^ p) := by ring
          rw [h09]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN_ge (by norm_num)) (sq_nonneg _)
        have hle := h009.trans hmul
        calc
          (0.09 : ℝ) * ‖b‖ ^ 2 = ((2 : ℝ) ^ p)⁻¹ * ((0.09 : ℝ) * (2 : ℝ) ^ p * ‖b‖ ^ 2) := by
            field_simp [h2p_pos.ne']
          _ ≤ ((2 : ℝ) ^ p)⁻¹ * ∑ θ ∈ (I ω).1, ⟪wVec p d θ, b⟫_ℝ ^ 2 :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      calc
        1 - (p : ℝ) ^ (-10 : ℤ) ≤ 1 - (k : ℝ) ^ (-10 : ℤ) := by linarith
        _ ≤ μ.real _ := hconc
        _ ≤ μ.real {ω | HasLowerQuadBound p d (I ω).1} := measureReal_mono hsub

/-- **Uniform `powersetCard` counting bound**: for the absolute constant $C > 0$ from
`BooleanCube.lemma_lower`, whenever $C \binom{p}{\le d} \log \binom{p}{\le d} \le 2^p$, at most a
$p^{-10}$-fraction of subsets in
`(Finset.univ : Finset (Fin p → Bool)).powersetCard (Nat.ceil ((0.1 : ℝ) * 2 ^ p))` fail
`BooleanCube.HasLowerQuadBound p d`. -/
theorem card_bad_lower_powersetCard_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p d : ℕ),
        let k := Fintype.card {J : Finset (Fin p) // J.card ≤ d}
        let N := Nat.ceil ((0.1 : ℝ) * (2 : ℝ) ^ p)
        C * k * Real.log k ≤ (2 : ℝ) ^ p →
        ((@Finset.filter _ (fun Θ ↦ ¬ HasLowerQuadBound p d Θ) (fun _ ↦ Classical.propDecidable _)
            ((Finset.univ : Finset (Fin p → Bool)).powersetCard N)).card : ℝ) ≤
          (p : ℝ) ^ (-10 : ℤ) *
            (((Finset.univ : Finset (Fin p → Bool)).powersetCard N).card : ℝ) := by
  obtain ⟨C, hC, hlower⟩ := lemma_lower
  refine ⟨C, hC, fun p d hk_lb ↦ ?_⟩
  classical
  set N : ℕ := Nat.ceil ((0.1 : ℝ) * (2 : ℝ) ^ p)
  have hK_card : Fintype.card (Fin p → Bool) = 2 ^ p := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hNK : N ≤ 2 ^ p := Nat.ceil_le.mpr (by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith [pow_pos (two_pos : (0 : ℝ) < 2) p])
  let α := {Θ : Finset (Fin p → Bool) // Θ.card = N}
  have hα_ne : Nonempty α := by
    obtain ⟨Θ₀, -, hΘ₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin p → Bool)))
      (by simpa only [Finset.card_univ, hK_card] using hNK)
    exact ⟨⟨Θ₀, hΘ₀⟩⟩
  let _ : MeasurableSpace α := ⊤
  let μ : Measure α := (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count
  have hid : ProbabilityTheory.IsUniformFintype (id : α → α) μ :=
    isUniformFintype_iff.mpr ⟨fun _ ↦ trivial, fun u ↦ by simp [μ]⟩
  have hμ_prob : IsProbabilityMeasure μ := hid.isProbabilityMeasure
  have hgood := hlower p d hk_lb id hid
  have hcompl_le : μ.real {u : α | ¬ HasLowerQuadBound p d u.1} ≤ (p : ℝ) ^ (-10 : ℤ) := by
    have hset : {u : α | ¬ HasLowerQuadBound p d u.1} = ({u : α | HasLowerQuadBound p d u.1})ᶜ :=
      rfl
    have hmα : MeasurableSet {u : α | HasLowerQuadBound p d u.1} := trivial
    rw [hset, measureReal_compl hmα, probReal_univ]
    simp only [id_eq] at hgood
    linarith
  have hbad_eval :
      μ.real {u : α | ¬ HasLowerQuadBound p d u.1} =
        ((Finset.univ.filter (fun u : α ↦ ¬ HasLowerQuadBound p d u.1)).card : ℝ) /
          (Fintype.card α : ℝ) := by
    simpa using hid.measureReal_preimage_finset
      (Finset.univ.filter fun u : α ↦ ¬ HasLowerQuadBound p d u.1)
  let P_N : Finset (Finset (Fin p → Bool)) :=
    (Finset.univ : Finset (Fin p → Bool)).powersetCard N
  have hcard_total : P_N.card = Fintype.card α := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun Θ hΘ ↦ (⟨Θ, (Finset.mem_powersetCard.mp hΘ).2⟩ : α))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u _ ↦ ⟨u.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, u.2⟩, rfl⟩)
  have hcard_filt :
      (P_N.filter (fun Θ ↦ ¬ HasLowerQuadBound p d Θ)).card =
        (Finset.univ.filter (fun u : α ↦ ¬ HasLowerQuadBound p d u.1)).card := by
    refine Finset.card_bij
      (fun Θ hΘ ↦ (⟨Θ, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hΘ).1).2⟩ : α))
      (fun Θ hΘ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hΘ).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u hu ↦ ⟨u.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, u.2⟩,
          (Finset.mem_filter.mp hu).2⟩, rfl⟩)
  rw [hbad_eval, ← hcard_filt, ← hcard_total] at hcompl_le
  have hPN_pos : (0 : ℝ) < (P_N.card : ℝ) := by
    rw [hcard_total]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hres := (div_le_iff₀ hPN_pos).mp hcompl_le
  have hfeq :
      (@Finset.filter _ (fun Θ ↦ ¬ HasLowerQuadBound p d Θ)
        (fun _ ↦ Classical.propDecidable _) P_N).card =
        (P_N.filter (fun Θ ↦ ¬ HasLowerQuadBound p d Θ)).card := by
    congr 1
    ext Θ
    simp only [Finset.mem_filter]
  simpa only [P_N, N, ← hfeq] using hres

end LowerBoundAndSampling

/-! ### Section 3.5: Resilience via Lower Bounds, Double Counting, and Completion -/

section ResilienceCompletion

/-- **Resilience of complements from the uniform lower bound**: whenever
$\binom{p}{\le d} < 0.09 \cdot 2^p$ and $\Theta$ satisfies `HasLowerQuadBound p d Θ`, the
complement $\Theta^c$ is resilient for `projEval (p := p) (d := d)`. -/
theorem isResilient_compl_of_hasLowerQuadBound {p d : ℕ} {Θ : Finset (Fin p → Bool)}
    (hk : (Fintype.card {J : Finset (Fin p) // J.card ≤ d} : ℝ) < (0.09 : ℝ) * (2 : ℝ) ^ p)
    (hΘ : HasLowerQuadBound p d Θ) :
    HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := d))
      ((Θᶜ : Finset (Fin p → Bool)) : Set (Fin p → Bool)) := by
  by_contra hnot
  obtain ⟨θ₀, hθ₀, b, -, hb_ne, hb_zero⟩ := resilience_necessary Θ hnot
  have hsum_eq : ∑ θ ∈ Θ, ⟪wVec p d θ, b⟫_ℝ ^ 2 = ⟪wVec p d θ₀, b⟫_ℝ ^ 2 := by
    rw [← Finset.add_sum_erase Θ (fun θ ↦ ⟪wVec p d θ, b⟫_ℝ ^ 2) hθ₀]
    have hrest : ∑ θ ∈ Θ.erase θ₀, ⟪wVec p d θ, b⟫_ℝ ^ 2 = 0 :=
      Finset.sum_eq_zero fun θ hθ ↦ by
        rw [hb_zero θ (Finset.mem_of_mem_erase hθ) (Finset.ne_of_mem_erase hθ), sq, zero_mul]
    rw [hrest, add_zero]
  have hlb : (0.09 : ℝ) * (2 : ℝ) ^ p * ‖b‖ ^ 2 ≤ ∑ θ ∈ Θ, ⟪wVec p d θ, b⟫_ℝ ^ 2 := by
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have h := mul_le_mul_of_nonneg_left (hΘ b) h2p_pos.le
    have hlhs : (2 : ℝ) ^ p * ((0.09 : ℝ) * ‖b‖ ^ 2) = (0.09 : ℝ) * (2 : ℝ) ^ p * ‖b‖ ^ 2 := by
      ring
    have hrhs : (2 : ℝ) ^ p * (((2 : ℝ) ^ p)⁻¹ * ∑ θ ∈ Θ, ⟪wVec p d θ, b⟫_ℝ ^ 2) =
        ∑ θ ∈ Θ, ⟪wVec p d θ, b⟫_ℝ ^ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ h2p_pos.ne', one_mul]
    rwa [hlhs, hrhs] at h
  have hub : ⟪wVec p d θ₀, b⟫_ℝ ^ 2 ≤
      (Fintype.card {J : Finset (Fin p) // J.card ≤ d} : ℝ) * ‖b‖ ^ 2 := by
    calc
      ⟪wVec p d θ₀, b⟫_ℝ ^ 2 = |⟪wVec p d θ₀, b⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖wVec p d θ₀‖ * ‖b‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖wVec p d θ₀‖ ^ 2 * ‖b‖ ^ 2 := by ring
      _ = (Fintype.card {J : Finset (Fin p) // J.card ≤ d} : ℝ) * ‖b‖ ^ 2 := by
        rw [norm_wVec_sq]
  have hb_sq_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hb_ne)
  have hle : (0.09 : ℝ) * (2 : ℝ) ^ p * ‖b‖ ^ 2 ≤
      (Fintype.card {J : Finset (Fin p) // J.card ≤ d} : ℝ) * ‖b‖ ^ 2 :=
    hlb.trans (hsum_eq.le.trans hub)
  linarith [le_of_mul_le_mul_right hle hb_sq_pos]

/-- **Levelwise double-counting inequality for monotone set predicates**: if $P : \mathrm{Finset}\,
\alpha \to \mathrm{Prop}$ is upward-monotone and $N \le m \le |\alpha|$, then the fraction of
$m$-element subsets failing $P$ is at most the fraction of $N$-element subsets failing $P$. -/
theorem card_filter_not_monotone_powersetCard_le {α : Type*} [Fintype α]
    (P : Finset α → Prop) [DecidablePred P] (hP : ∀ {A B : Finset α}, A ⊆ B → P A → P B)
    {N m : ℕ} (hNm : N ≤ m) :
    ((Finset.univ.filter (fun Θ : Finset α ↦ Θ.card = m ∧ ¬ P Θ)).card : ℝ) *
        ((Fintype.card α).choose N : ℝ) ≤
      ((Finset.univ.filter (fun Θ₀ : Finset α ↦ Θ₀.card = N ∧ ¬ P Θ₀)).card : ℝ) *
        ((Fintype.card α).choose m : ℝ) := by
  classical
  let n : ℕ := Fintype.card α
  let Bm : Finset (Finset α) := Finset.univ.filter (fun Θ : Finset α ↦ Θ.card = m ∧ ¬ P Θ)
  let BN : Finset (Finset α) := Finset.univ.filter (fun Θ₀ : Finset α ↦ Θ₀.card = N ∧ ¬ P Θ₀)
  let pairs : Finset (Finset α × Finset α) := (BN ×ˢ Bm).filter (fun p ↦ p.1 ⊆ p.2)
  have hpairs_lhs : pairs.card = Bm.card * m.choose N := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := pairs) (t := Bm)
      fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    rw [hfib, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun Θ hΘ ↦ ?_
    have hΘm := Finset.mem_filter.mp hΘ
    have hbij : (pairs.filter fun p ↦ p.2 = Θ).card = (Θ.powersetCard N).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) ?_ (fun Θ₀ hΘ₀ ↦ ?_)
      · have hp1 := (Finset.mem_filter.mp hp).1
        have hp2 := (Finset.mem_filter.mp hp).2
        have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
        have hsub : p.1 ⊆ p.2 := (Finset.mem_filter.mp hp1).2
        rw [hp2] at hsub
        exact Finset.mem_powersetCard.mpr ⟨hsub, (Finset.mem_filter.mp hmem).2.1⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        exact Prod.ext hEq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      · have hΘ₀' := Finset.mem_powersetCard.mp hΘ₀
        have hnot : ¬ P Θ₀ := fun hP0 ↦ hΘm.2.2 (hP hΘ₀'.1 hP0)
        refine ⟨(Θ₀, Θ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hΘ₀'.2, hnot⟩, hΘ⟩, hΘ₀'.1⟩, rfl⟩, rfl⟩
    rw [hbij, Finset.card_powersetCard, hΘm.2.1]
  have hpairs_rhs : pairs.card ≤ BN.card * (n - N).choose (m - N) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := pairs) (t := BN)
      fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [hfib, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun Θ₀ hΘ₀ ↦ ?_
    have hΘ₀N := Finset.mem_filter.mp hΘ₀
    let T := (Finset.univ \ Θ₀).powersetCard (m - N)
    have hle_T : (pairs.filter fun p ↦ p.1 = Θ₀).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ p.2 \ Θ₀) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
      · have hp1 := (Finset.mem_filter.mp hp).1
        have hp2 := (Finset.mem_filter.mp hp).2
        have hBm : p.2 ∈ Bm := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
        have hsub : p.1 ⊆ p.2 := (Finset.mem_filter.mp hp1).2
        rw [hp2] at hsub
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hsub, (Finset.mem_filter.mp hBm).2.1, hΘ₀N.2.1]
      · have hp1' := Finset.mem_filter.mp hp₁
        have hp2' := Finset.mem_filter.mp hp₂
        have hsub1 : Θ₀ ⊆ p₁.2 := hp1'.2 ▸ (Finset.mem_filter.mp hp1'.1).2
        have hsub2 : Θ₀ ⊆ p₂.2 := hp2'.2 ▸ (Finset.mem_filter.mp hp2'.1).2
        dsimp only at hEq
        have hsnd : p₁.2 = p₂.2 := by
          rw [← Finset.union_sdiff_of_subset hsub1, ← Finset.union_sdiff_of_subset hsub2, hEq]
        exact Prod.ext (hp1'.2.trans hp2'.2.symm) hsnd
    have hT_card : T.card = (n - N).choose (m - N) := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hΘ₀N.2.1]
    exact hle_T.trans_eq hT_card
  have hnat : Bm.card * n.choose N ≤ BN.card * n.choose m := by
    have hmN_pos : 0 < m.choose N := Nat.choose_pos hNm
    have hid : n.choose m * m.choose N = n.choose N * (n - N).choose (m - N) :=
      Nat.choose_mul hNm
    have hmul : (Bm.card * n.choose N) * m.choose N ≤ (BN.card * n.choose m) * m.choose N := by
      calc
        (Bm.card * n.choose N) * m.choose N
            = (Bm.card * m.choose N) * n.choose N := by ring
        _ = pairs.card * n.choose N := by rw [hpairs_lhs]
        _ ≤ (BN.card * (n - N).choose (m - N)) * n.choose N := Nat.mul_le_mul_right _ hpairs_rhs
        _ = BN.card * (n.choose N * (n - N).choose (m - N)) := by ring
        _ = BN.card * (n.choose m * m.choose N) := by rw [← hid]
        _ = (BN.card * n.choose m) * m.choose N := by ring
    exact Nat.le_of_mul_le_mul_right hmul hmN_pos
  have hreal : (Bm.card : ℝ) * (n.choose N : ℝ) ≤ (BN.card : ℝ) * (n.choose m : ℝ) := by
    exact_mod_cast hnat
  simpa only [Bm, BN, n, Finset.filter_congr_decidable] using hreal

/-- **Total resilient subset proportion bound**: for the constant $C > 0$ from
`BooleanCube.lemma_lower`, whenever $p \ge 12$, $C \binom{p}{\le d} \log \binom{p}{\le d} \le 2^p$,
and $\binom{p}{\le d} < 0.09 \cdot 2^p$, at least a $1 - 2 p^{-10}$ fraction of all subsets
$J \subseteq \{0, 1\}^p$ are resilient for `projEval (p := p) (d := d)`. -/
theorem card_non_resilient_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p d : ℕ), 12 ≤ p →
        let k := Fintype.card {J : Finset (Fin p) // J.card ≤ d}
        C * k * Real.log k ≤ (2 : ℝ) ^ p →
        (k : ℝ) < (0.09 : ℝ) * (2 : ℝ) ^ p →
        1 - 2 * (p : ℝ) ^ (-10 : ℤ) ≤
          ((@Finset.filter _ (fun J : Finset (Fin p → Bool) ↦
            HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := d))
              (J : Set (Fin p → Bool)))
            (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / (2 : ℝ) ^ (2 ^ p) := by
  obtain ⟨C, hC, hbad_N⟩ := card_bad_lower_powersetCard_le
  refine ⟨C, hC, fun p d hp12 hk_lb hk_lt ↦ ?_⟩
  classical
  let K : ℕ := 2 ^ p
  let N : ℕ := Nat.ceil ((0.1 : ℝ) * (2 : ℝ) ^ p)
  have hK_card : Fintype.card (Fin p → Bool) = K := by
    simp [K, Fintype.card_bool, Fintype.card_fin]
  have hNK : N ≤ K := Nat.ceil_le.mpr (by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith [pow_pos (two_pos : (0 : ℝ) < 2) p])
  let badAll : Finset (Finset (Fin p → Bool)) :=
    Finset.univ.filter (fun Θ : Finset (Fin p → Bool) ↦ ¬ HasLowerQuadBound p d Θ)
  let badSmall : Finset (Finset (Fin p → Bool)) :=
    Finset.univ.filter (fun Θ : Finset (Fin p → Bool) ↦ Θ.card < N)
  let badLarge : Finset (Finset (Fin p → Bool)) :=
    Finset.univ.filter (fun Θ : Finset (Fin p → Bool) ↦ N ≤ Θ.card ∧ ¬ HasLowerQuadBound p d Θ)
  have hbad_sub : badAll ⊆ badSmall ∪ badLarge := fun Θ hΘ ↦ by
    have hnot := (Finset.mem_filter.mp hΘ).2
    rcases lt_or_ge Θ.card N with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hnot⟩)
  have hsmall_le : (badSmall.card : ℝ) ≤ (p : ℝ) ^ (-10 : ℤ) * (2 : ℝ) ^ K := by
    have h1 := card_subsets_lt_le_exp p
    have h2 := exp_neg_pointZeroNine_mul_two_pow_le hp12
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hlarge_part :
      badLarge =
        (Finset.Icc N K).biUnion
          (fun m ↦ Finset.univ.filter
            (fun Θ : Finset (Fin p → Bool) ↦ Θ.card = m ∧ ¬ HasLowerQuadBound p d Θ)) := by
    ext Θ
    simp only [badLarge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hN, hnot⟩
      have hcard_le : Θ.card ≤ K := by
        simpa [Finset.card_univ, hK_card] using Finset.card_le_univ Θ
      exact ⟨Θ.card, ⟨hN, hcard_le⟩, rfl, hnot⟩
    · rintro ⟨m, ⟨hNm, _⟩, rfl, hnot⟩
      exact ⟨hNm, hnot⟩
  have hlarge_card :
      badLarge.card =
        ∑ m ∈ Finset.Icc N K,
          (Finset.univ.filter
            (fun Θ : Finset (Fin p → Bool) ↦ Θ.card = m ∧ ¬ HasLowerQuadBound p d Θ)).card := by
    rw [hlarge_part, Finset.card_biUnion]
    intro m₁ _ m₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro Θ h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
  have hKN_pos : (0 : ℝ) < (K.choose N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hNK)
  have hbad_N' :
      ((Finset.univ.filter
          (fun Θ₀ : Finset (Fin p → Bool) ↦ Θ₀.card = N ∧ ¬ HasLowerQuadBound p d Θ₀)).card :
          ℝ) ≤
        (p : ℝ) ^ (-10 : ℤ) * (K.choose N : ℝ) := by
    have h := hbad_N p d hk_lb
    have heq_f :
        Finset.univ.filter
            (fun Θ₀ : Finset (Fin p → Bool) ↦ Θ₀.card = N ∧ ¬ HasLowerQuadBound p d Θ₀) =
          @Finset.filter _ (fun Θ₀ ↦ ¬ HasLowerQuadBound p d Θ₀)
            (fun _ ↦ Classical.propDecidable _)
            ((Finset.univ : Finset (Fin p → Bool)).powersetCard N) := by
      ext Θ₀
      simp [Finset.mem_powersetCard]
    have heq_c : ((Finset.univ : Finset (Fin p → Bool)).powersetCard N).card = K.choose N := by
      rw [Finset.card_powersetCard, Finset.card_univ, hK_card]
    rwa [← heq_f, heq_c] at h
  have hlevel_le :
      ∀ m ∈ Finset.Icc N K,
        ((Finset.univ.filter
            (fun Θ : Finset (Fin p → Bool) ↦ Θ.card = m ∧ ¬ HasLowerQuadBound p d Θ)).card :
            ℝ) ≤
          (p : ℝ) ^ (-10 : ℤ) * (K.choose m : ℝ) := fun m hm ↦ by
    have hm_bounds := Finset.mem_Icc.mp hm
    have hdc := card_filter_not_monotone_powersetCard_le (HasLowerQuadBound p d)
      (fun hsub h ↦ h.mono hsub) hm_bounds.1
    rw [hK_card] at hdc
    have hmul_le :
        ((Finset.univ.filter
            (fun Θ : Finset (Fin p → Bool) ↦ Θ.card = m ∧ ¬ HasLowerQuadBound p d Θ)).card :
            ℝ) * (K.choose N : ℝ) ≤
          ((p : ℝ) ^ (-10 : ℤ) * (K.choose m : ℝ)) * (K.choose N : ℝ) := by
      calc
        _ ≤ ((Finset.univ.filter
              (fun Θ₀ : Finset (Fin p → Bool) ↦ Θ₀.card = N ∧ ¬ HasLowerQuadBound p d Θ₀)).card :
              ℝ) * (K.choose m : ℝ) := hdc
        _ ≤ ((p : ℝ) ^ (-10 : ℤ) * (K.choose N : ℝ)) * (K.choose m : ℝ) :=
            mul_le_mul_of_nonneg_right hbad_N' (Nat.cast_nonneg _)
        _ = ((p : ℝ) ^ (-10 : ℤ) * (K.choose m : ℝ)) * (K.choose N : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul_le hKN_pos
  have hlarge_le : (badLarge.card : ℝ) ≤ (p : ℝ) ^ (-10 : ℤ) * (2 : ℝ) ^ K := by
    rw [hlarge_card, Nat.cast_sum]
    calc
      ∑ m ∈ Finset.Icc N K,
          ((Finset.univ.filter
              (fun Θ : Finset (Fin p → Bool) ↦ Θ.card = m ∧ ¬ HasLowerQuadBound p d Θ)).card : ℝ)
          ≤ ∑ m ∈ Finset.Icc N K, (p : ℝ) ^ (-10 : ℤ) * (K.choose m : ℝ) :=
            Finset.sum_le_sum hlevel_le
      _ = (p : ℝ) ^ (-10 : ℤ) * ∑ m ∈ Finset.Icc N K, (K.choose m : ℝ) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (p : ℝ) ^ (-10 : ℤ) * ∑ m ∈ Finset.range (K + 1), (K.choose m : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
              (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ = (p : ℝ) ^ (-10 : ℤ) * (2 : ℝ) ^ K := by
            congr 1
            exact_mod_cast Nat.sum_range_choose K
  have hbadAll_le : (badAll.card : ℝ) ≤ 2 * (p : ℝ) ^ (-10 : ℤ) * (2 : ℝ) ^ K := by
    have hle : (badAll.card : ℝ) ≤ (badSmall.card : ℝ) + (badLarge.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
    linarith
  let res : Finset (Finset (Fin p → Bool)) :=
    @Finset.filter _ (fun J : Finset (Fin p → Bool) ↦
      HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := d)) (J : Set (Fin p → Bool)))
      (fun _ ↦ Classical.propDecidable _) Finset.univ
  let nonRes : Finset (Finset (Fin p → Bool)) :=
    Finset.univ.filter (fun J : Finset (Fin p → Bool) ↦
      ¬ HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := d)) (J : Set (Fin p → Bool)))
  have hnonRes_le : nonRes.card ≤ badAll.card := by
    refine Finset.card_le_card_of_injOn (fun J ↦ Jᶜ) (fun J hJ ↦ ?_)
      (fun J₁ _ J₂ _ hEq ↦ compl_inj_iff.mp hEq)
    have hnot : ¬ HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := d))
        (J : Set (Fin p → Bool)) := (Finset.mem_filter.mp (Finset.mem_coe.mp hJ)).2
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun hgood ↦ hnot ?_⟩
    simpa only [compl_compl] using isResilient_compl_of_hasLowerQuadBound hk_lt hgood
  have hsum_card : res.card + nonRes.card = 2 ^ K := by
    have hdisj : Disjoint res nonRes := Finset.disjoint_left.mpr fun J h₁ h₂ ↦
      (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
    have hunion : res ∪ nonRes = Finset.univ := by
      ext J
      simp only [res, nonRes, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
      hK_card]
  have hres_ge : (1 - 2 * (p : ℝ) ^ (-10 : ℤ)) * (2 : ℝ) ^ K ≤ (res.card : ℝ) := by
    have hsumR : (res.card : ℝ) + (nonRes.card : ℝ) = (2 : ℝ) ^ K := by exact_mod_cast hsum_card
    have hnrR : (nonRes.card : ℝ) ≤ 2 * (p : ℝ) ^ (-10 : ℤ) * (2 : ℝ) ^ K :=
      (Nat.cast_le.mpr hnonRes_le).trans hbadAll_le
    linarith
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  exact (le_div_iff₀ h2K_pos).mpr hres_ge

/-- Concrete non-vacuity witness on $(p = 3, d = 1)$: the $4$-element even-parity subset
$\Theta = \{000, 110, 101, 011\} \subsetneq \{0, 1\}^3$ satisfies
`BooleanCube.HasLowerQuadBound 3 1 Θ`. -/
theorem hasLowerQuadBound_witness_p3_d1 :
    let θ₀ : Fin 3 → Bool := ![false, false, false]
    let θ₁ : Fin 3 → Bool := ![true, true, false]
    let θ₂ : Fin 3 → Bool := ![true, false, true]
    let θ₃ : Fin 3 → Bool := ![false, true, true]
    let Θ : Finset (Fin 3 → Bool) := {θ₀, θ₁, θ₂, θ₃}
    Θ.card = 4 ∧ Θ ≠ Finset.univ ∧ HasLowerQuadBound 3 1 Θ := by
  intro θ₀ θ₁ θ₂ θ₃ Θ
  have h01 : θ₀ ≠ θ₁ := fun h ↦ by simpa [θ₀, θ₁] using congrFun h 0
  have h02 : θ₀ ≠ θ₂ := fun h ↦ by simpa [θ₀, θ₂] using congrFun h 0
  have h03 : θ₀ ≠ θ₃ := fun h ↦ by simpa [θ₀, θ₃] using congrFun h 1
  have h12 : θ₁ ≠ θ₂ := fun h ↦ by simpa [θ₁, θ₂] using congrFun h 1
  have h13 : θ₁ ≠ θ₃ := fun h ↦ by simpa [θ₁, θ₃] using congrFun h 0
  have h23 : θ₂ ≠ θ₃ := fun h ↦ by simpa [θ₂, θ₃] using congrFun h 0
  have hcard : Θ.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hne : Θ ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
    norm_num at hc
  refine ⟨hcard, hne, ?_⟩
  rw [hasLowerQuadBound_iff]
  intro b
  let J₀ : {J : Finset (Fin 3) // J.card ≤ 1} := ⟨∅, by decide⟩
  let J₁ : {J : Finset (Fin 3) // J.card ≤ 1} := ⟨{0}, by decide⟩
  let J₂ : {J : Finset (Fin 3) // J.card ≤ 1} := ⟨{1}, by decide⟩
  let J₃ : {J : Finset (Fin 3) // J.card ≤ 1} := ⟨{2}, by decide⟩
  have hJ01 : J₀ ≠ J₁ := fun h ↦ by have := congrArg (fun x ↦ x.1.card) h; simp [J₀, J₁] at this
  have hJ02 : J₀ ≠ J₂ := fun h ↦ by have := congrArg (fun x ↦ x.1.card) h; simp [J₀, J₂] at this
  have hJ03 : J₀ ≠ J₃ := fun h ↦ by have := congrArg (fun x ↦ x.1.card) h; simp [J₀, J₃] at this
  have hJ12 : J₁ ≠ J₂ := fun h ↦ by have := congrArg Subtype.val h; revert h; decide
  have hJ13 : J₁ ≠ J₃ := fun h ↦ by have := congrArg Subtype.val h; revert h; decide
  have hJ23 : J₂ ≠ J₃ := fun h ↦ by have := congrArg Subtype.val h; revert h; decide
  have huniv_J : (Finset.univ : Finset {J : Finset (Fin 3) // J.card ≤ 1}) = {J₀, J₁, J₂, J₃} := by
    ext ⟨J, hJ⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hJ with hc0 | hc1
    · left; exact Subtype.ext (Finset.card_eq_zero.mp hc0)
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
      fin_cases i
      · right; left; exact Subtype.ext hi
      · right; right; left; exact Subtype.ext hi
      · right; right; right; exact Subtype.ext hi
  have hnorm : ‖b‖ ^ 2 = (b J₀) ^ 2 + (b J₁) ^ 2 + (b J₂) ^ 2 + (b J₃) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, huniv_J,
      Finset.sum_insert (by simp [hJ01, hJ02, hJ03]),
      Finset.sum_insert (by simp [hJ12, hJ13]), Finset.sum_pair hJ23]
    ring
  have hinner_eq : ∀ θ : Fin 3 → Bool,
      ⟪wVec 3 1 θ, b⟫_ℝ =
        b J₀ + CommunicationComplexity.boolSign (θ 0) * b J₁ +
          CommunicationComplexity.boolSign (θ 1) * b J₂ +
          CommunicationComplexity.boolSign (θ 2) * b J₃ := fun θ ↦ by
    rw [PiLp.inner_apply, huniv_J,
      Finset.sum_insert (by simp [hJ01, hJ02, hJ03]),
      Finset.sum_insert (by simp [hJ12, hJ13]), Finset.sum_pair hJ23]
    simp only [RCLike.inner_apply, conj_trivial, wVec_apply, J₀, J₁, J₂, J₃,
      BooleanFunction.walshChar_empty, BooleanFunction.walshChar_singleton, mul_one]
    ring
  have hsum_Θ : ∑ θ ∈ Θ, ⟪wVec 3 1 θ, b⟫_ℝ ^ 2 = 4 * ‖b‖ ^ 2 := by
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    simp_rw [hinner_eq]
    simp only [θ₀, θ₁, θ₂, θ₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      Matrix.cons_val]
    rw [hnorm]
    ring
  rw [hsum_Θ]
  nlinarith [sq_nonneg ‖b‖]

end ResilienceCompletion

/-! ### Theorems 1.3 and 1.2: Non-Uniqueness of Most Boolean Functions and Subsets -/

section MainTheorems

private lemma large_p_threshold_of_lt_half {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (C : ℝ) :
    ∃ P₀ : ℕ, ∀ p ≥ P₀,
      Nat.floor (α * p) < p ∧ 12 ≤ p ∧
      let k := Fintype.card {J : Finset (Fin p) // J.card ≤ Nat.floor (α * p)}
      C * k * Real.log k ≤ (2 : ℝ) ^ p ∧ (k : ℝ) < (0.09 : ℝ) * (2 : ℝ) ^ p := by
  let c : ℝ := (1 - 2 * α) ^ 2 / 4
  have hc_pos : 0 < c := by
    have h1 : 0 < 1 - 2 * α := by linarith [hα.2]
    exact div_pos (sq_pos_of_pos h1) (by norm_num)
  let P₁ : ℕ := Nat.ceil (Real.log (1 / 0.09) / c) + 1
  let P₂ : ℕ := Nat.ceil (4 * max C 0 / c ^ 2) + 1
  refine ⟨max 12 (max P₁ P₂), fun p hp ↦ ?_⟩
  have hp12 : 12 ≤ p := le_trans (le_max_left _ _) hp
  have hpP₁ : P₁ ≤ p := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hp)
  have hpP₂ : P₂ ≤ p := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hp)
  have hp_pos : (0 : ℝ) < p := by positivity
  have hd_lt : Nat.floor (α * p) < p := by
    rw [← Nat.cast_lt (α := ℝ)]
    have hfl : (Nat.floor (α * p) : ℝ) ≤ α * p := Nat.floor_le (mul_nonneg hα.1 hp_pos.le)
    have hlt : α * p < p := by nlinarith [hα.2]
    exact hfl.trans_lt hlt
  have hk_exp := sum_choose_le_two_pow_mul_exp hα p
  have hcp_lt : Real.log (1 / 0.09) < c * p := by
    have hgt : Real.log (1 / 0.09) / c < (p : ℝ) := by
      have h1 : Real.log (1 / 0.09) / c ≤ Nat.ceil (Real.log (1 / 0.09) / c) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.log (1 / 0.09) / c) : ℝ) + 1 ≤ (p : ℝ) := by
        exact_mod_cast hpP₁
      linarith
    linarith [(div_lt_iff₀ hc_pos).mp hgt]
  have hexp_lt : Real.exp (-c * p) < 0.09 := by
    rw [neg_mul, Real.exp_neg]
    calc
      (Real.exp (c * p))⁻¹ < (Real.exp (Real.log (1 / 0.09)))⁻¹ :=
        inv_strictAnti₀ (Real.exp_pos _) (Real.exp_lt_exp.mpr hcp_lt)
      _ = 0.09 := by rw [Real.exp_log (by norm_num)]; norm_num
  have hk_lt : (Fintype.card {J : Finset (Fin p) // J.card ≤ Nat.floor (α * p)} : ℝ) <
      (0.09 : ℝ) * (2 : ℝ) ^ p := by
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    rw [mul_comm (0.09 : ℝ) _]
    exact hk_exp.trans_lt (mul_lt_mul_of_pos_left hexp_lt h2p_pos)
  have hC_lb :
      C * (Fintype.card {J : Finset (Fin p) // J.card ≤ Nat.floor (α * p)} : ℝ) *
          Real.log (Fintype.card {J : Finset (Fin p) // J.card ≤ Nat.floor (α * p)} : ℝ) ≤
        (2 : ℝ) ^ p := by
    set k : ℕ := Fintype.card {J : Finset (Fin p) // J.card ≤ Nat.floor (α * p)}
    by_cases hk1 : k ≤ 1
    · have hlog0 : Real.log (k : ℝ) = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with hk0 | hk0 <;> simp [hk0]
      rw [hlog0, mul_zero]
      positivity
    · have hk2 : 2 ≤ k := by omega
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk_le_2p : k ≤ 2 ^ p := by
        have h1 : k ≤ Fintype.card (Finset (Fin p)) :=
          Fintype.card_le_of_injective (fun J ↦ J.1) (fun _ _ h ↦ Subtype.ext h)
        simpa [Fintype.card_finset, Fintype.card_fin] using h1
      have hlog_le : Real.log (k : ℝ) ≤ p := by
        have h1 : Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ p) :=
          Real.log_le_log hk_pos (by exact_mod_cast hk_le_2p)
        have h2 : Real.log ((2 : ℝ) ^ p) = (p : ℝ) * Real.log 2 := by rw [Real.log_pow]
        have h3 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
        nlinarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ k)]
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      have hquad : (c * p) ^ 2 / 4 ≤ Real.exp (c * p) := by
        have h1 : 0 ≤ c * p / 2 := by positivity
        have h2 : (c * p / 2) ^ 2 ≤ (1 + c * p / 2) ^ 2 :=
          pow_le_pow_left₀ h1 (by linarith) 2
        have h3 : (1 + c * p / 2) ^ 2 ≤ (Real.exp (c * p / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * p / 2)]) 2
        have h4 : (Real.exp (c * p / 2)) ^ 2 = Real.exp (c * p) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        linarith
      have hCp_le : max C 0 * p ≤ Real.exp (c * p) := by
        have hp_ge : 4 * max C 0 / c ^ 2 ≤ p := by
          have h1 : 4 * max C 0 / c ^ 2 ≤ Nat.ceil (4 * max C 0 / c ^ 2) := Nat.le_ceil _
          have h2 : (Nat.ceil (4 * max C 0 / c ^ 2) : ℝ) ≤ p := by
            exact_mod_cast le_trans (Nat.le_succ _) hpP₂
          exact h1.trans h2
        have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
        have hmul : 4 * max C 0 ≤ c ^ 2 * p := by linarith [(div_le_iff₀ hc2).mp hp_ge]
        have hmul2 : max C 0 * p ≤ (c * p) ^ 2 / 4 := by
          have := mul_le_mul_of_nonneg_right hmul hp_pos.le
          linarith
        exact hmul2.trans hquad
      have hCp_exp : max C 0 * p * Real.exp (-c * p) ≤ 1 := by
        rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos (c * p)), one_mul]
        exact hCp_le
      calc
        C * (k : ℝ) * Real.log (k : ℝ)
            ≤ max C 0 * (k : ℝ) * Real.log (k : ℝ) := by
              gcongr
              exact le_max_left _ _
        _ ≤ max C 0 * ((2 : ℝ) ^ p * Real.exp (-c * p)) * p := by
              gcongr
        _ = (2 : ℝ) ^ p * (max C 0 * p * Real.exp (-c * p)) := by ring
        _ ≤ (2 : ℝ) ^ p * 1 := by gcongr
        _ = (2 : ℝ) ^ p := mul_one _
  exact ⟨hd_lt, hp12, hC_lb, hk_lt⟩

private lemma card_filter_eq_of_decidable {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ s).card = (@Finset.filter α p d₂ s).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter]

private lemma card_resilient_le_filter_nonUniqueBoolFun {p d : ℕ} (hd : d < p) :
    (@Finset.filter _ (fun J : Finset (Fin p → Bool) ↦
      HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := d)) (J : Set (Fin p → Bool)))
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤
      (@Finset.filter _ (fun f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} ↦
        IsNonUniqueBoolFun d f.1) (fun _ ↦ Classical.propDecidable _) Finset.univ).card := by
  classical
  have h1 :
      (@Finset.filter _ (fun J : Finset (Fin p → Bool) ↦
        HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := d)) (J : Set (Fin p → Bool)))
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card =
        Fintype.card {J : Finset (Fin p → Bool) //
          HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := d))
            (J : Set (Fin p → Bool))} := by
    rw [Fintype.card_subtype]
  have h2 :
      Fintype.card
          {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f ∧ IsNonUniqueBoolFun d f} =
        (@Finset.filter _ (fun f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} ↦
          IsNonUniqueBoolFun d f.1) (fun _ ↦ Classical.propDecidable _) Finset.univ).card := by
    let e : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f ∧ IsNonUniqueBoolFun d f} ≃
        {f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} //
          IsNonUniqueBoolFun d f.1} :=
      { toFun := fun f ↦ ⟨⟨f.1, f.2.1⟩, f.2.2⟩
        invFun := fun f ↦ ⟨f.1.1, f.1.2, f.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype]
  rw [h1, ← h2]
  exact card_resilient_le_nonUniqueBoolFun hd

private lemma card_filter_nonUniqueBoolFun_le_witness {p d : ℕ} :
    (@Finset.filter _ (fun f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} ↦
      IsNonUniqueBoolFun d f.1) (fun _ ↦ Classical.propDecidable _) Finset.univ).card - 1 ≤
      (@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
        ∃ (hS : S.Nonempty) (ν : PMF (Fin p → Bool)),
          SameMarginalsUpTo d (uniformFinsetPMF S hS) ν ∧
          (∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
          ∀ θ, ν θ ≠ uniformFinsetPMF S hS θ)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card := by
  classical
  let goodF : Finset {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} :=
    Finset.univ.filter (fun f ↦ IsNonUniqueBoolFun d f.1)
  let goodS : Finset (Finset (Fin p → Bool)) :=
    Finset.univ.filter (fun S : Finset (Fin p → Bool) ↦
      IsNonUniqueBoolFun d (subsetEquivBoolValuedFun p S).1)
  have heq : goodF.card = goodS.card := by
    refine Finset.card_bij (fun f _ ↦ (subsetEquivBoolValuedFun p).symm f)
      (fun f hf ↦ ?_) (fun _ _ _ _ h ↦ (subsetEquivBoolValuedFun p).symm.injective h)
      (fun S hS ↦ ?_)
    · rw [Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [(subsetEquivBoolValuedFun p).apply_symm_apply] using hf.2
    · rw [Finset.mem_filter] at hS
      refine ⟨subsetEquivBoolValuedFun p S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2⟩,
        (subsetEquivBoolValuedFun p).symm_apply_apply S⟩
  have hsub :
      goodS.erase ∅ ⊆
        Finset.univ.filter (fun S : Finset (Fin p → Bool) ↦
          ∃ (hS : S.Nonempty) (ν : PMF (Fin p → Bool)),
            SameMarginalsUpTo d (uniformFinsetPMF S hS) ν ∧
            (∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
            ∀ θ, ν θ ≠ uniformFinsetPMF S hS θ) := by
    intro S hS
    have hS' := Finset.mem_erase.mp hS
    have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'.1
    have hf0 := (Finset.mem_filter.mp hS'.2).2
    have hfun : (subsetEquivBoolValuedFun p S).1 = fun θ ↦ if θ ∈ S then (1 : ℝ) else -1 :=
      funext fun θ ↦ subsetEquivBoolValuedFun_apply p S θ
    rw [hfun] at hf0
    obtain ⟨ν, hmarg, hbounds, hne⟩ := isNonUniqueDist_of_isNonUniqueBoolFun hS_ne hf0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_ne, ν, hmarg, hbounds, hne⟩
  have hcard : goodS.card - 1 ≤ (goodS.erase ∅).card := by
    by_cases hem : (∅ : Finset (Fin p → Bool)) ∈ goodS
    · rw [Finset.card_erase_of_mem hem]
    · rw [Finset.erase_eq_of_notMem hem]
      exact Nat.sub_le _ 1
  have hmain := (Nat.sub_le_sub_right heq.le 1).trans (hcard.trans (Finset.card_le_card hsub))
  rw [card_filter_eq_of_decidable Finset.univ
    (fun f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} ↦
      IsNonUniqueBoolFun d f.1) (fun _ ↦ Classical.propDecidable _) inferInstance]
  rw [card_filter_eq_of_decidable Finset.univ
    (fun S : Finset (Fin p → Bool) ↦
      ∃ (hS : S.Nonempty) (ν : PMF (Fin p → Bool)),
        SameMarginalsUpTo d (uniformFinsetPMF S hS) ν ∧
        (∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
        ∀ θ, ν θ ≠ uniformFinsetPMF S hS θ) (fun _ ↦ Classical.propDecidable _) inferInstance]
  exact hmain

private lemma card_witness_le_isNonUniqueSubset {p d : ℕ} :
    (@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
      ∃ (hS : S.Nonempty) (ν : PMF (Fin p → Bool)),
        SameMarginalsUpTo d (uniformFinsetPMF S hS) ν ∧
        (∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
        ∀ θ, ν θ ≠ uniformFinsetPMF S hS θ)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤
      (@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
        S.Nonempty ∧ IsNonUniqueSubset d S)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card := by
  classical
  have h :
      (Finset.univ.filter (fun S : Finset (Fin p → Bool) ↦
        ∃ (hS : S.Nonempty) (ν : PMF (Fin p → Bool)),
          SameMarginalsUpTo d (uniformFinsetPMF S hS) ν ∧
          (∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
          ∀ θ, ν θ ≠ uniformFinsetPMF S hS θ)).card ≤
        (Finset.univ.filter (fun S : Finset (Fin p → Bool) ↦
          S.Nonempty ∧ IsNonUniqueSubset d S)).card := by
    refine Finset.card_le_card fun S hS ↦ ?_
    obtain ⟨_, hSn, ν, hmarg, _, hne⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSn, hSn, ν, hmarg, hne⟩
  rw [card_filter_eq_of_decidable Finset.univ
    (fun S : Finset (Fin p → Bool) ↦
      ∃ (hS : S.Nonempty) (ν : PMF (Fin p → Bool)),
        SameMarginalsUpTo d (uniformFinsetPMF S hS) ν ∧
        (∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
        ∀ θ, ν θ ≠ uniformFinsetPMF S hS θ) (fun _ ↦ Classical.propDecidable _) inferInstance]
  rw [card_filter_eq_of_decidable Finset.univ
    (fun S : Finset (Fin p → Bool) ↦ S.Nonempty ∧ IsNonUniqueSubset d S)
    (fun _ ↦ Classical.propDecidable _) inferInstance]
  exact h

private lemma one_sub_eps_of_tail_bound {c : ℝ} (hc : 0 < c) {P₀ : ℕ} {f : ℕ → ℝ}
    (hf : ∀ p ≥ P₀, 1 - c * (p : ℝ) ^ (-10 : ℤ) ≤ f p) (ε : ℝ) (hε : 0 < ε) :
    ∃ P₁ : ℕ, ∀ p ≥ P₁, 1 - ε ≤ f p := by
  let P₂ : ℕ := max 1 (Nat.ceil (c / ε))
  refine ⟨max P₀ P₂, fun p hp ↦ ?_⟩
  have hpP₀ : P₀ ≤ p := le_trans (le_max_left _ _) hp
  have hpP₂ : P₂ ≤ p := le_trans (le_max_right _ _) hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast le_trans (le_max_left _ _) hpP₂
  have hp_ge : c / ε ≤ (p : ℝ) :=
    (Nat.le_ceil (c / ε)).trans (by exact_mod_cast le_trans (le_max_right _ _) hpP₂)
  have hpow_ge : (p : ℝ) ≤ (p : ℝ) ^ (10 : ℕ) := le_self_pow₀ hp1 (by norm_num)
  have htail : c * (p : ℝ) ^ (-10 : ℤ) ≤ ε := by
    rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    calc
      c / (p : ℝ) ^ 10 ≤ c / (p : ℝ) :=
        div_le_div_of_nonneg_left hc.le (by positivity) hpow_ge
      _ ≤ ε := (div_le_iff₀ (by positivity : (0 : ℝ) < p)).mpr
        (by linarith [(div_le_iff₀ hε).mp hp_ge])
  linarith [hf p hpP₀]

/-- **Low-frequency non-uniqueness for Boolean functions ($\alpha < 1/2$)**: for every
$\alpha \in [0, 1/2)$, for all sufficiently large $p$, at least a $1 - 2 p^{-10}$ fraction
(and hence at least a $1 - \varepsilon$ fraction for every $\varepsilon > 0$) of all
$\{\pm 1\}$-valued Boolean functions on $\{0, 1\}^p$ are functionally non-unique up to frequency
dimension $\lfloor \alpha p \rfloor$. -/
theorem theorem_frequencies_of_lt_half {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    (∃ P₀ : ℕ, ∀ p ≥ P₀,
      1 - 2 * (p : ℝ) ^ (-10 : ℤ) ≤
        ((@Finset.filter _
          (fun f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} ↦
            IsNonUniqueBoolFun (Nat.floor (α * p)) f.1)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / (2 : ℝ) ^ (2 ^ p)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p ≥ P₀,
      1 - ε ≤
        ((@Finset.filter _
          (fun f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} ↦
            IsNonUniqueBoolFun (Nat.floor (α * p)) f.1)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / (2 : ℝ) ^ (2 ^ p)) := by
  obtain ⟨C, _, hres_prop⟩ := card_non_resilient_le
  obtain ⟨P₀, hP₀⟩ := large_p_threshold_of_lt_half hα C
  have hquant : ∀ p ≥ P₀,
      1 - 2 * (p : ℝ) ^ (-10 : ℤ) ≤
        ((@Finset.filter _
          (fun f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} ↦
            IsNonUniqueBoolFun (Nat.floor (α * p)) f.1)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / (2 : ℝ) ^ (2 ^ p) := by
    intro p hp
    obtain ⟨hd_lt, hp12, hC_lb, hk_lt⟩ := hP₀ p hp
    have h1 := hres_prop p (Nat.floor (α * p)) hp12 hC_lb hk_lt
    have h2 :
        ((@Finset.filter _ (fun J : Finset (Fin p → Bool) ↦
          HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := Nat.floor (α * p)))
            (J : Set (Fin p → Bool)))
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / (2 : ℝ) ^ (2 ^ p) ≤
          ((@Finset.filter _
            (fun f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} ↦
              IsNonUniqueBoolFun (Nat.floor (α * p)) f.1)
            (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / (2 : ℝ) ^ (2 ^ p) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_resilient_le_filter_nonUniqueBoolFun hd_lt)) (by positivity)
    exact h1.trans h2
  exact ⟨⟨P₀, hquant⟩, one_sub_eps_of_tail_bound (by norm_num) hquant⟩

/-- **Low-frequency non-uniqueness for Boolean functions ($\alpha = 0.49$)**: for all sufficiently
large $p$, at least a $1 - 2 p^{-10}$ fraction (and hence at least a $1 - \varepsilon$ fraction for
every $\varepsilon > 0$) of all $\{\pm 1\}$-valued Boolean functions on $\{0, 1\}^p$ are
functionally non-unique up to frequency dimension $\lfloor 0.49 p \rfloor$. -/
theorem theorem_frequencies :
    (∃ P₀ : ℕ, ∀ p ≥ P₀,
      1 - 2 * (p : ℝ) ^ (-10 : ℤ) ≤
        ((@Finset.filter _
          (fun f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} ↦
            IsNonUniqueBoolFun (Nat.floor ((0.49 : ℝ) * p)) f.1)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
          (2 : ℝ) ^ (2 ^ p)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p ≥ P₀,
      1 - ε ≤
        ((@Finset.filter _
          (fun f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} ↦
            IsNonUniqueBoolFun (Nat.floor ((0.49 : ℝ) * p)) f.1)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
          (2 : ℝ) ^ (2 ^ p)) :=
  theorem_frequencies_of_lt_half ⟨by norm_num, by norm_num⟩

private lemma non_uniqueness_quant_of_lt_half {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    ∃ P₀ : ℕ, ∀ p ≥ P₀,
      1 - 3 * (p : ℝ) ^ (-10 : ℤ) ≤
        ((@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
          ∃ (hS : S.Nonempty) (ν : PMF (Fin p → Bool)),
            SameMarginalsUpTo (Nat.floor (α * p)) (uniformFinsetPMF S hS) ν ∧
            (∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
            ∀ θ, ν θ ≠ uniformFinsetPMF S hS θ)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
          (2 : ℝ) ^ (2 ^ p) := by
  obtain ⟨P₀, hP₀⟩ := (theorem_frequencies_of_lt_half hα).1
  refine ⟨max P₀ 12, fun p hp ↦ ?_⟩
  have hpP₀ : P₀ ≤ p := le_trans (le_max_left _ _) hp
  have hp12 : 12 ≤ p := le_trans (le_max_right _ _) hp
  have hfreq := hP₀ p hpP₀
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ p) := by positivity
  let nF : ℕ :=
    (@Finset.filter _
      (fun f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} ↦
        IsNonUniqueBoolFun (Nat.floor (α * p)) f.1)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card
  let nW : ℕ :=
    (@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
      ∃ (hS : S.Nonempty) (ν : PMF (Fin p → Bool)),
        SameMarginalsUpTo (Nat.floor (α * p)) (uniformFinsetPMF S hS) ν ∧
        (∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
        ∀ θ, ν θ ≠ uniformFinsetPMF S hS θ)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card
  have hcard : (nF : ℝ) - 1 ≤ (nW : ℝ) := by
    have hnat : nF - 1 ≤ nW := card_filter_nonUniqueBoolFun_le_witness
    by_cases hnF : 1 ≤ nF
    · have hcast : ((nF - 1 : ℕ) : ℝ) ≤ (nW : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub hnF, Nat.cast_one] at hcast
    · have h0 : nF = 0 := by omega
      rw [h0, Nat.cast_zero]
      linarith [Nat.cast_nonneg (α := ℝ) nW]
  have hdiv :
      (nF : ℝ) / (2 : ℝ) ^ (2 ^ p) - ((2 : ℝ) ^ (2 ^ p))⁻¹ ≤ (nW : ℝ) / (2 : ℝ) ^ (2 ^ p) := by
    have h := div_le_div_of_nonneg_right hcard h2pow_pos.le
    rwa [sub_div, one_div] at h
  have hinv_le := inv_two_pow_two_pow_le_zpow hp12
  change 1 - 3 * (p : ℝ) ^ (-10 : ℤ) ≤ (nW : ℝ) / (2 : ℝ) ^ (2 ^ p)
  change 1 - 2 * (p : ℝ) ^ (-10 : ℤ) ≤ (nF : ℝ) / (2 : ℝ) ^ (2 ^ p) at hfreq
  linarith

/-- **Distributional non-uniqueness for Boolean subsets ($\alpha < 1/2$)**: for every
$\alpha \in [0, 1/2)$, for all sufficiently large $p$, at least a $1 - 3 p^{-10}$ fraction
(and hence at least a $1 - \varepsilon$ fraction for every $\varepsilon > 0$) of subsets
$S \subseteq \{0, 1\}^p$ are nonempty and have a non-unique uniform distribution with respect to
marginals up to dimension $\lfloor \alpha p \rfloor$. -/
theorem theorem_non_uniqueness_of_lt_half {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    (∃ P₀ : ℕ, ∀ p ≥ P₀,
      1 - 3 * (p : ℝ) ^ (-10 : ℤ) ≤
        ((@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
          S.Nonempty ∧ IsNonUniqueSubset (Nat.floor (α * p)) S)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
          (2 : ℝ) ^ (2 ^ p)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p ≥ P₀,
      1 - ε ≤
        ((@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
          S.Nonempty ∧ IsNonUniqueSubset (Nat.floor (α * p)) S)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
          (2 : ℝ) ^ (2 ^ p)) := by
  obtain ⟨P₀, hP₀⟩ := non_uniqueness_quant_of_lt_half hα
  have hquant : ∀ p ≥ P₀,
      1 - 3 * (p : ℝ) ^ (-10 : ℤ) ≤
        ((@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
          S.Nonempty ∧ IsNonUniqueSubset (Nat.floor (α * p)) S)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
          (2 : ℝ) ^ (2 ^ p) := fun p hp ↦ by
    have h1 := hP₀ p hp
    have h2 :
        ((@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
          ∃ (hS : S.Nonempty) (ν : PMF (Fin p → Bool)),
            SameMarginalsUpTo (Nat.floor (α * p)) (uniformFinsetPMF S hS) ν ∧
            (∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
            ∀ θ, ν θ ≠ uniformFinsetPMF S hS θ)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / (2 : ℝ) ^ (2 ^ p) ≤
          ((@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
            S.Nonempty ∧ IsNonUniqueSubset (Nat.floor (α * p)) S)
            (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
            (2 : ℝ) ^ (2 ^ p) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr card_witness_le_isNonUniqueSubset) (by positivity)
    exact h1.trans h2
  exact ⟨⟨P₀, hquant⟩, one_sub_eps_of_tail_bound (by norm_num) hquant⟩

/-- **Distributional non-uniqueness for Boolean subsets ($\alpha = 0.49$)**: for all sufficiently
large $p$, at least a $1 - 3 p^{-10}$ fraction (and hence at least a $1 - \varepsilon$ fraction for
every $\varepsilon > 0$) of subsets $S \subseteq \{0, 1\}^p$ are nonempty and non-unique with
respect to marginals up to dimension $\lfloor 0.49 p \rfloor$, and in fact admit a distribution
$\nu$ with identical marginals up to dimension $\lfloor 0.49 p \rfloor$ satisfying
$0 < \nu(\theta) < |S|^{-1}$ for every $\theta \in \{0, 1\}^p$. -/
theorem theorem_non_uniqueness :
    (∃ P₀ : ℕ, ∀ p ≥ P₀,
      1 - 3 * (p : ℝ) ^ (-10 : ℤ) ≤
        ((@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
          S.Nonempty ∧ IsNonUniqueSubset (Nat.floor ((0.49 : ℝ) * p)) S)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
          (2 : ℝ) ^ (2 ^ p)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p ≥ P₀,
      1 - ε ≤
        ((@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
          S.Nonempty ∧ IsNonUniqueSubset (Nat.floor ((0.49 : ℝ) * p)) S)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
          (2 : ℝ) ^ (2 ^ p)) ∧
    (∃ P₀ : ℕ, ∀ p ≥ P₀,
      1 - 3 * (p : ℝ) ^ (-10 : ℤ) ≤
        ((@Finset.filter _ (fun S : Finset (Fin p → Bool) ↦
          ∃ (hS : S.Nonempty) (ν : PMF (Fin p → Bool)),
            SameMarginalsUpTo (Nat.floor ((0.49 : ℝ) * p)) (uniformFinsetPMF S hS) ν ∧
            (∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
            ∀ θ, ν θ ≠ uniformFinsetPMF S hS θ)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
          (2 : ℝ) ^ (2 ^ p)) := by
  have hmain := theorem_non_uniqueness_of_lt_half (α := (0.49 : ℝ)) ⟨by norm_num, by norm_num⟩
  exact ⟨hmain.1, hmain.2, non_uniqueness_quant_of_lt_half ⟨by norm_num, by norm_num⟩⟩

end MainTheorems

end BooleanCube

end
