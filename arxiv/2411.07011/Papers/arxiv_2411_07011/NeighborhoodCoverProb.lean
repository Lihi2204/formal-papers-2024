module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Dufoulon, Gopal Pandurangan, Peter
   Robinson, Michele Scquizzato, "The Singular Optimality of Distributed Computation in LOCAL",
   arXiv:2411.07011, https://arxiv.org/abs/2411.07011. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07011.BFSExploration
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Analysis of Sparse Neighborhood Covers (`lem:smallMaxDegreeOfCover`)

This module proves the deterministic structural invariants and probabilistic sparsity guarantee of
Elkin's randomized neighborhood cover construction (`CoverConstruction`, `main.tex:369-380`):

1. **Product-PMF probability tools**:
   - `pi_toOuterMeasure_le_of_slice_le`: adaptive slice conditioning on finite product PMFs.
   - `pi_bernoulli_all_false_le`: exponential miss bound `≤ exp (-p * |B|)` for independent
     Bernoulli coins.
2. **Phase dynamics of `CoverConstruction`**:
   - Given `κ ≥ 1`, `W ≥ 1`, `n = |V| ≥ 2`, runs `κ' = min κ (Nat.clog 2 n)` phases.
   - Phase `i : Fin κ'` explores radius `r_i = 2 * (κ' - i) * W` and deletes radius
     `D_i = 2 * (κ' - 1 - i) * W` inside the active subgraph `G_i = restrictGraph G A_i`.
   - Every cluster has depth `≤ 2 * κ' * W ≤ 2 * κ * W`, and on every outcome in the support of
     `coverCoinsPMF`, every `W`-ball `G.metricBallFinset v W` is contained in some cluster.
3. **Lemma `lem:smallMaxDegreeOfCover` (`main.tex:375-379`)**:
   - For every polynomial failure exponent `c ≥ 1`, with probability at least `1 - n ^ (-c)`,
     every vertex `v` lies in at most `O(κ * n ^ (1 / κ) * log n)` clusters of the cover
     (uniformly across all `κ ≥ 1`, `W ≥ 1`, and `n ≥ 2`).

## Main definitions

- `Papers.arxiv_2411_07011.coverPhases`, `coverRadius`, `coverDeleteRadius`
- `Papers.arxiv_2411_07011.coverCoinsPMF`
- `Papers.arxiv_2411_07011.coverActiveVerts`, `coverPhaseSources`, `coverClusterTree`
- `Papers.arxiv_2411_07011.coverVertexDegree`, `coverGoodEvent`

## Main results

- `Papers.arxiv_2411_07011.cover_covers_ball`
- `Papers.arxiv_2411_07011.cover_whp_goodEvent`
- `Papers.arxiv_2411_07011.lem_smallMaxDegreeOfCover`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset
open scoped NNReal ENNReal

/-! ### Finite Product PMF Conditioning & Bernoulli Miss Bounds -/

section ProbTools

/-- Bernoulli probability mass function on `Bool` with success probability `p ≤ 1`. -/
def bernoulliPMF (p : NNReal) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then (p : ℝ≥0∞) else ((1 - p : NNReal) : ℝ≥0∞), by
    have hsum : ∑ b : Bool, (if b then (p : ℝ≥0∞) else ((1 - p : NNReal) : ℝ≥0∞)) = 1 := by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      norm_cast
      exact add_tsub_cancel_of_le hp
    exact hsum ▸ hasSum_fintype _⟩

lemma bernoulliPMF_apply (p : NNReal) (hp : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp b = if b then (p : ℝ≥0∞) else ((1 - p : NNReal) : ℝ≥0∞) := by rfl

lemma mem_support_bernoulliPMF_iff {p : NNReal} (hp : p ≤ 1) (b : Bool) :
    b ∈ (bernoulliPMF p hp).support ↔ if b then p ≠ 0 else p ≠ 1 := by
  cases b
  · rw [PMF.mem_support_iff, bernoulliPMF_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, ENNReal.coe_eq_zero, tsub_eq_zero_iff_le]
    exact not_congr ⟨fun hle ↦ le_antisymm hp hle, fun heq ↦ heq ▸ le_rfl⟩
  · rw [PMF.mem_support_iff, bernoulliPMF_apply]
    simp

/-- Total real probability mass of any PMF on a finite type is `1`. -/
lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have hsum : ∑ a : α, p a = 1 := (tsum_fintype (f := fun a ↦ p a)).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), hsum, ENNReal.toReal_one]

/-- Adaptive conditioning bound on a finite product PMF `pi q`: if for every assignment `x` of all
coordinates, resampling coordinate `i` lands in `E` with probability at most `δ`, then `pi q`
assigns probability at most `δ` to `E`. -/
theorem pi_toOuterMeasure_le_of_slice_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Finite (α i)]
    (q : ∀ i, PMF (α i)) (i : ι) (E : Set (∀ j, α j)) {δ : ℝ}
    (hslice : ∀ x : ∀ j, α j,
      ((q i).toOuterMeasure { a : α i | Function.update x i a ∈ E }).toReal ≤ δ) :
    ((Cslib.Probability.PMF.pi q).toOuterMeasure E).toReal ≤ δ := by
  classical
  let _ : ∀ j, Fintype (α j) := fun j ↦ Fintype.ofFinite (α j)
  obtain ⟨a₀, _⟩ := (q i).support_nonempty
  let e : (∀ j, α j) ≃ α i × (∀ j : {j // j ≠ i}, α j.1) := Equiv.piSplitAt i α
  let qRest : ∀ j : {j // j ≠ i}, PMF (α j.1) := fun j ↦ q j.1
  have hpi_factor : ∀ a r,
      (Cslib.Probability.PMF.pi q (e.symm (a, r))).toReal =
        (Cslib.Probability.PMF.pi qRest r).toReal * (q i a).toReal := by
    intro a r
    rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply,
      ← ENNReal.toReal_mul]
    congr 1
    rw [mul_comm, Fintype.prod_eq_mul_prod_subtype_ne (fun j ↦ q j (e.symm (a, r) j)) i]
    have hi : e.symm (a, r) i = a := by simp [e]
    have hrest : ∀ j : {j // j ≠ i}, e.symm (a, r) j.1 = r j := fun j ↦ by
      simp [e, j.2]
    rw [hi]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hrest j]
  have hupd : ∀ a r, e.symm (a, r) = Function.update (e.symm (a₀, r)) i a := by
    intro a r
    funext j
    by_cases hj : j = i
    · subst hj; simp [e]
    · simp [e, hj]
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hreindex :
      (∑ x : ∀ j, α j, if x ∈ E then (Cslib.Probability.PMF.pi q x).toReal else 0) =
      ∑ r : ∀ j : {j // j ≠ i}, α j.1,
        (Cslib.Probability.PMF.pi qRest r).toReal *
          ((q i).toOuterMeasure { a : α i | Function.update (e.symm (a₀, r)) i a ∈ E }).toReal := by
    rw [← Fintype.sum_equiv e.symm
        (fun p ↦ if e.symm p ∈ E then (Cslib.Probability.PMF.pi q (e.symm p)).toReal else 0)
        (fun x ↦ if x ∈ E then (Cslib.Probability.PMF.pi q x).toReal else 0)
        (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hpi_factor a r, hupd a r]
    by_cases hmem : Function.update (e.symm (a₀, r)) i a ∈ E <;> simp [hmem]
  rw [hreindex]
  calc
    ∑ r, (Cslib.Probability.PMF.pi qRest r).toReal *
        ((q i).toOuterMeasure { a : α i | Function.update (e.symm (a₀, r)) i a ∈ E }).toReal
      ≤ ∑ r, (Cslib.Probability.PMF.pi qRest r).toReal * δ := by
          refine Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (hslice (e.symm (a₀, r))) ENNReal.toReal_nonneg
    _ = (∑ r, (Cslib.Probability.PMF.pi qRest r).toReal) * δ := by rw [Finset.sum_mul]
    _ = δ := by rw [pmf_sum_toReal_eq_one, one_mul]

/-- Exact miss probability for independent Bernoulli(`p`) coins over a finite subset `B`:
`Pr[∀ u ∈ B, coin u = false] = (1 - p) ^ |B|`. -/
theorem pi_bernoulli_all_false_eq {V : Type*} [Fintype V]
    (p : NNReal) (hp : p ≤ 1) (B : Finset V) :
    ((Cslib.Probability.PMF.pi fun _ : V ↦ bernoulliPMF p hp).toOuterMeasure
      { coins : V → Bool | ∀ u ∈ B, coins u = false }).toReal =
      (1 - (p : ℝ)) ^ B.card := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  trans (∑ coins : V → Bool, ∏ v : V, (bernoulliPMF p hp (coins v)).toReal *
      (if v ∈ B ∧ coins v = true then (0 : ℝ) else 1))
  · refine Finset.sum_congr rfl fun coins _ ↦ ?_
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    split_ifs with hall
    · have hprod1 : ∏ v : V, (if v ∈ B ∧ coins v = true then (0 : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one fun v _ ↦ ?_
        split_ifs with hv
        · have := hall v hv.1
          rw [this] at hv
          cases hv.2
        · rfl
      rw [hprod1, mul_one]
    · have hnot : ¬ ∀ u ∈ B, coins u = false := hall
      push Not at hnot
      obtain ⟨u, huB, htrue⟩ := hnot
      have hut : coins u = true := by cases h : coins u <;> simp_all
      have hprod0 : ∏ v : V, (if v ∈ B ∧ coins v = true then (0 : ℝ) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u) (by simp [huB, hut])
      rw [hprod0, mul_zero]
  rw [← Fintype.prod_sum (fun (v : V) (b : Bool) ↦
    (bernoulliPMF p hp b).toReal * (if v ∈ B ∧ b = true then (0 : ℝ) else 1))]
  have hfactor : ∀ v : V,
      (∑ b : Bool, (bernoulliPMF p hp b).toReal *
        (if v ∈ B ∧ b = true then (0 : ℝ) else 1)) =
      if v ∈ B then 1 - (p : ℝ) else 1 := by
    intro v
    rw [Fintype.sum_bool]
    have htrue_p : (bernoulliPMF p hp true).toReal = (p : ℝ) := by
      simp [bernoulliPMF_apply]
    have hfalse_p : (bernoulliPMF p hp false).toReal = 1 - (p : ℝ) := by
      rw [bernoulliPMF_apply]
      simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_toReal, NNReal.coe_sub hp,
        NNReal.coe_one]
    by_cases hv : v ∈ B
    · simp [hv, hfalse_p]
    · simp [hv, htrue_p, hfalse_p]
  simp_rw [hfactor]
  simp

/-- Exponential upper bound on the miss probability:
`Pr[∀ u ∈ B, coin u = false] ≤ exp (-p * |B|)`. -/
theorem pi_bernoulli_all_false_le {V : Type*} [Fintype V]
    (p : NNReal) (hp : p ≤ 1) (B : Finset V) :
    ((Cslib.Probability.PMF.pi fun _ : V ↦ bernoulliPMF p hp).toOuterMeasure
      { coins : V → Bool | ∀ u ∈ B, coins u = false }).toReal ≤
      Real.exp (-(p : ℝ) * (B.card : ℝ)) := by
  rw [pi_bernoulli_all_false_eq p hp B]
  have hp_le : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have h1mp_nn : (0 : ℝ) ≤ 1 - (p : ℝ) := by linarith
  have hexp_base : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
    have := Real.add_one_le_exp (-(p : ℝ))
    linarith
  calc
    (1 - (p : ℝ)) ^ B.card ≤ (Real.exp (-(p : ℝ))) ^ B.card :=
      pow_le_pow_left₀ h1mp_nn hexp_base B.card
    _ = Real.exp ((B.card : ℝ) * -(p : ℝ)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-(p : ℝ) * (B.card : ℝ)) := by ring_nf

end ProbTools

/-! ### Phase Schedule and Sampling Distribution of `CoverConstruction` -/

/-- Number of active phases in `CoverConstruction`: `κ' = min κ (Nat.clog 2 n)`. Capping at
`Nat.clog 2 n` ensures `κ' ≤ n` for all `κ ≥ 1` while keeping `n^(1/κ') ≤ 2 * n^(1/κ)`. -/
def coverPhases (κ n : ℕ) : ℕ := min κ (Nat.clog 2 n)

lemma coverPhases_eq (κ n : ℕ) : coverPhases κ n = min κ (Nat.clog 2 n) := by rfl

/-- Exploration radius in phase `i` (`0`-indexed out of `κ'` phases): `r_i = 2 * (κ' - i) * W`. -/
def coverRadius (κ' W i : ℕ) : ℕ := 2 * (κ' - i) * W

/-- Deletion (covering) radius in phase `i`: `D_i = 2 * (κ' - 1 - i) * W`. -/
def coverDeleteRadius (κ' W i : ℕ) : ℕ := 2 * (κ' - 1 - i) * W

lemma coverPhases_pos {κ n : ℕ} (hκ : 1 ≤ κ) (hn : 2 ≤ n) : 1 ≤ coverPhases κ n := by
  unfold coverPhases
  refine le_min hκ ?_
  have h1 : 1 = Nat.clog 2 2 := by decide
  rw [h1]
  exact Nat.clog_mono_right 2 hn

lemma coverPhases_le_kappa (κ n : ℕ) : coverPhases κ n ≤ κ := min_le_left _ _

lemma coverPhases_le_n (κ n : ℕ) : coverPhases κ n ≤ n := by
  refine (min_le_right _ _).trans ?_
  have hpow : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr hpow

lemma coverRadius_eq_delete_add {κ' W i : ℕ} (hi : i < κ') :
    coverRadius κ' W i = coverDeleteRadius κ' W i + 2 * W := by
  unfold coverRadius coverDeleteRadius
  have hsub : κ' - i = (κ' - 1 - i) + 1 := by omega
  rw [hsub]
  ring

lemma coverDeleteRadius_eq_next_radius {κ' W i : ℕ} (hi : i + 1 < κ') :
    coverDeleteRadius κ' W i = coverRadius κ' W (i + 1) := by
  unfold coverDeleteRadius coverRadius
  have : κ' - 1 - i = κ' - (i + 1) := by omega
  rw [this]

lemma coverDeleteRadius_last {κ' W i : ℕ} (hi : i + 1 = κ') :
    coverDeleteRadius κ' W i = 0 := by
  unfold coverDeleteRadius
  have : κ' - 1 - i = 0 := by omega
  simp [this]

lemma coverRadius_le (κ' W i : ℕ) : coverRadius κ' W i ≤ 2 * κ' * W := by
  unfold coverRadius
  exact Nat.mul_le_mul_right W (Nat.mul_le_mul_left 2 (Nat.sub_le κ' i))

/-- Key rpow comparison: for `κ ≥ 1` and `n ≥ 2`, `n ^ (1 / κ') ≤ 2 * n ^ (1 / κ)`. -/
lemma rpow_inv_coverPhases_le {κ n : ℕ} (hκ : 1 ≤ κ) (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 / (coverPhases κ n : ℝ)) ≤ 2 * (n : ℝ) ^ (1 / (κ : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by positivity
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (κ : ℝ)) :=
    Real.one_le_rpow hn_ge1 (by positivity)
  by_cases hle : κ ≤ Nat.clog 2 n
  · have heq : coverPhases κ n = κ := min_eq_left hle
    rw [heq]
    linarith
  · have heq : coverPhases κ n = Nat.clog 2 n := min_eq_right (le_of_not_ge hle)
    rw [heq]
    have hc_pos : 0 < Nat.clog 2 n := by
      have := coverPhases_pos hκ hn
      omega
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.le_pow_clog (by decide) n
    have hinv_nn : (0 : ℝ) ≤ 1 / (Nat.clog 2 n : ℝ) := by positivity
    have hle2 : (n : ℝ) ^ (1 / (Nat.clog 2 n : ℝ)) ≤ 2 := by
      calc
        (n : ℝ) ^ (1 / (Nat.clog 2 n : ℝ))
            ≤ ((2 : ℝ) ^ (Nat.clog 2 n : ℝ)) ^ (1 / (Nat.clog 2 n : ℝ)) :=
              Real.rpow_le_rpow hn_pos.le hpow hinv_nn
        _ = (2 : ℝ) ^ ((Nat.clog 2 n : ℝ) * (1 / (Nat.clog 2 n : ℝ))) := by
              rw [← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ (1 : ℝ) := by
              congr 1
              have hne : (Nat.clog 2 n : ℝ) ≠ 0 := by positivity
              exact mul_one_div_cancel hne
        _ = 2 := Real.rpow_one 2
    linarith

/-- Numeric log lower bound `1 / 2 ≤ Real.log 2` (reused from elementary `exp(-1/2) ≥ 1/2`). -/
lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hinv : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
    rw [hinv] at h1
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2)
          ≤ (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have hlog := Real.log_le_log hpos h2
  rwa [Real.log_exp] at hlog

/-- Oversampling constant `a(c) = 3 * (c + 4)` yielding failure probability `≤ n ^ (-c)`. -/
def coverAlpha (c : ℕ) : ℝ := 3 * ((c : ℝ) + 4)

lemma coverAlpha_pos (c : ℕ) : 0 < coverAlpha c := by
  unfold coverAlpha; positivity

lemma coverAlpha_eq (c : ℕ) : coverAlpha c = 3 * ((c : ℝ) + 4) := by rfl

lemma coverAlpha_ge_twelve (c : ℕ) : (12 : ℝ) ≤ coverAlpha c := by
  rw [coverAlpha_eq]
  linarith [Nat.cast_nonneg (α := ℝ) c]

/-- Real-valued sampling probability `p_i ∈ [0, 1]` for phase `i : Fin κ'`. -/
noncomputable def coverProbReal (n κ' c : ℕ) (i : Fin κ') : ℝ :=
  if i.val + 1 = κ' then 1
  else min 1 (max 0 (coverAlpha c * Real.log n /
    (n : ℝ) ^ (1 - ((i.val + 1 : ℕ) : ℝ) / (κ' : ℝ))))

lemma coverProbReal_nonneg (n κ' c : ℕ) (i : Fin κ') : 0 ≤ coverProbReal n κ' c i := by
  unfold coverProbReal
  split_ifs
  · norm_num
  · exact le_min zero_le_one (le_max_left _ _)

lemma coverProbReal_le_one (n κ' c : ℕ) (i : Fin κ') : coverProbReal n κ' c i ≤ 1 := by
  unfold coverProbReal
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- `NNReal`-valued sampling probability `p_i ≤ 1` for phase `i : Fin κ'`. -/
noncomputable def coverProbNN (n κ' c : ℕ) (i : Fin κ') : NNReal :=
  ⟨coverProbReal n κ' c i, coverProbReal_nonneg n κ' c i⟩

lemma coverProbNN_le_one (n κ' c : ℕ) (i : Fin κ') : coverProbNN n κ' c i ≤ 1 := by
  exact_mod_cast coverProbReal_le_one n κ' c i

/-- Product PMF of independent per-phase, per-vertex Bernoulli coins for `CoverConstruction`. -/
noncomputable def coverCoinsPMF (V : Type*) [Fintype V] (κ' c : ℕ) : PMF (Fin κ' → V → Bool) :=
  Cslib.Probability.PMF.pi fun i : Fin κ' ↦
    Cslib.Probability.PMF.pi fun _ : V ↦
      bernoulliPMF (coverProbNN (Fintype.card V) κ' c i)
        (coverProbNN_le_one (Fintype.card V) κ' c i)

/-- Every outcome in the support of `coverCoinsPMF` sets all coins in the last phase to `true`. -/
lemma coverCoinsPMF_support_last {V : Type*} [Fintype V] {κ' c : ℕ}
    {coins : Fin κ' → V → Bool} (hsupp : coins ∈ (coverCoinsPMF V κ' c).support)
    (i : Fin κ') (hlast : i.val + 1 = κ') (v : V) :
    coins i v = true := by
  rw [coverCoinsPMF, Cslib.Probability.PMF.mem_support_pi_iff] at hsupp
  have hi := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp (hsupp i) v
  rw [mem_support_bernoulliPMF_iff] at hi
  have hp1 : coverProbNN (Fintype.card V) κ' c i = 1 :=
    NNReal.coe_inj.mp (by change coverProbReal _ _ _ _ = 1; simp [coverProbReal, hlast])
  rw [hp1] at hi
  cases hc : coins i v
  · rw [hc] at hi; simp at hi
  · rfl

/-! ### Deterministic Phase Dynamics & Neighborhood Property -/

section Dynamics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Active (uncovered) vertex set at the start of phase `t` (`0 ≤ t ≤ κ'`). -/
noncomputable def coverActiveVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) : ℕ → Finset V
  | 0 => Finset.univ
  | t + 1 =>
    if ht : t < κ' then
      let A := coverActiveVerts G κ' W coins t
      let H := restrictGraph G A
      let S := A.filter fun s ↦ coins ⟨t, ht⟩ s = true
      let D := coverDeleteRadius κ' W t
      A \ S.biUnion fun s ↦ H.metricBallFinset s D
    else coverActiveVerts G κ' W coins t

/-- Induced active subgraph `G_i` during phase `i : Fin κ'`. -/
noncomputable def coverPhaseGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') : SimpleGraph V :=
  restrictGraph G (coverActiveVerts G κ' W coins i.val)

lemma coverPhaseGraph_adj_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') (u v : V) :
    (coverPhaseGraph G κ' W coins i).Adj u v ↔
      G.Adj u v ∧ u ∈ coverActiveVerts G κ' W coins i.val ∧
        v ∈ coverActiveVerts G κ' W coins i.val :=
  restrictGraph_adj_iff G _ u v

noncomputable instance instDecidableRelCoverPhaseGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') :
    DecidableRel (coverPhaseGraph G κ' W coins i).Adj := fun u v ↦
  decidable_of_iff _ (coverPhaseGraph_adj_iff G κ' W coins i u v).symm

lemma coverPhaseGraph_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') :
    coverPhaseGraph G κ' W coins i ≤ G :=
  restrictGraph_le G _

/-- Sampled source vertices `S_i ⊆ A_i` in phase `i : Fin κ'`. -/
noncomputable def coverPhaseSources (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') : Finset V :=
  (coverActiveVerts G κ' W coins i.val).filter fun s ↦ coins i s = true

/-- Cluster tree constructed by source `s` in phase `i`, lifted to `ClusterTree G`. -/
noncomputable def coverClusterTree (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') (s : V) : ClusterTree G :=
  (bfsClusterTree (coverPhaseGraph G κ' W coins i) id s (coverRadius κ' W i.val)).liftOfLe
    (coverPhaseGraph_le G κ' W coins i)

/-- Number of cover clusters (across all `κ'` phases) containing vertex `v`. -/
noncomputable def coverVertexDegree (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (v : V) : ℕ :=
  ∑ i : Fin κ',
    ((coverPhaseSources G κ' W coins i).filter fun s ↦
      v ∈ (coverClusterTree G id κ' W coins i s).verts).card

lemma coverPhaseGraph_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') :
    coverPhaseGraph G κ' W coins i = restrictGraph G (coverActiveVerts G κ' W coins i.val) := by rfl

lemma coverPhaseSources_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') :
    coverPhaseSources G κ' W coins i =
      (coverActiveVerts G κ' W coins i.val).filter fun s ↦ coins i s = true := by rfl

lemma coverActiveVerts_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) :
    coverActiveVerts G κ' W coins 0 = Finset.univ := by rfl

lemma coverActiveVerts_succ_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) {t : ℕ} (ht : t < κ') :
    coverActiveVerts G κ' W coins (t + 1) =
      coverActiveVerts G κ' W coins t \
        (coverPhaseSources G κ' W coins ⟨t, ht⟩).biUnion fun s ↦
          (coverPhaseGraph G κ' W coins ⟨t, ht⟩).metricBallFinset s (coverDeleteRadius κ' W t) := by
  simp only [coverActiveVerts, coverPhaseSources, coverPhaseGraph, ht, ↓reduceDIte]

lemma coverVertexDegree_eq (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (v : V) :
    coverVertexDegree G id κ' W coins v =
      ∑ i : Fin κ',
        ((coverPhaseSources G κ' W coins i).filter fun s ↦
          v ∈ (coverClusterTree G id κ' W coins i s).verts).card := by rfl

lemma coverClusterTree_localView_eq (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') (s u : V) :
    (coverClusterTree G id κ' W coins i s).localView id u =
      (bfsClusterTree (coverPhaseGraph G κ' W coins i) id s (coverRadius κ' W i.val)).localView
        id u := by
  unfold coverClusterTree
  exact ClusterTree.localView_liftOfLe _ _ id u

lemma coverClusterTree_verts (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') (s : V) :
    (coverClusterTree G id κ' W coins i s).verts =
      (coverPhaseGraph G κ' W coins i).metricBallFinset s (coverRadius κ' W i.val) := by
  unfold coverClusterTree
  rw [ClusterTree.liftOfLe_verts]
  exact (bfsClusterTree_verts_and_level _ id s _).1

lemma coverClusterTree_depth (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') (s : V) :
    (coverClusterTree G id κ' W coins i s).depth = coverRadius κ' W i.val := by
  unfold coverClusterTree
  rw [ClusterTree.liftOfLe_depth]
  exact (bfsClusterTree_verts_and_level _ id s _).2.1

/-- `coverActiveVerts ... t` depends only on coins from phases strictly before `t`. -/
lemma coverActiveVerts_congr_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) {c₁ c₂ : Fin κ' → V → Bool} :
    ∀ t, (∀ j : Fin κ', j.val < t → c₁ j = c₂ j) →
      coverActiveVerts G κ' W c₁ t = coverActiveVerts G κ' W c₂ t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    have hprev := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    simp only [coverActiveVerts]
    split_ifs with ht
    · have hcur : c₁ ⟨t, ht⟩ = c₂ ⟨t, ht⟩ := h ⟨t, ht⟩ (Nat.lt_succ_self t)
      simp only [hprev, hcur]
    · exact hprev

/-- Active vertex sets shrink monotonically across phases. -/
lemma coverActiveVerts_succ_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (t : ℕ) :
    coverActiveVerts G κ' W coins (t + 1) ⊆ coverActiveVerts G κ' W coins t := by
  simp only [coverActiveVerts]
  split_ifs
  · exact Finset.sdiff_subset
  · exact Finset.Subset.refl _

/-- If every vertex in the last phase flips `true`, no active vertices remain after `κ'` phases. -/
lemma coverActiveVerts_end_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ' W : ℕ} (hκ' : 1 ≤ κ') {coins : Fin κ' → V → Bool}
    (hlast : ∀ v : V, coins ⟨κ' - 1, by omega⟩ v = true) :
    coverActiveVerts G κ' W coins κ' = ∅ := by
  have hstep : κ' = (κ' - 1) + 1 := by omega
  rw [congrArg (coverActiveVerts G κ' W coins) hstep]
  simp only [coverActiveVerts, show κ' - 1 < κ' by omega, ↓reduceDIte]
  rw [Finset.sdiff_eq_empty_iff_subset]
  intro v hv
  refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hlast v⟩, ?_⟩
  rw [SimpleGraph.mem_metricBallFinset_iff]
  simp

omit [DecidableEq V] in
/-- If `G.metricBallFinset v W ⊆ A`, then every `x ∈ G.metricBallFinset v W` also lies within
distance `W` of `v` in the induced subgraph `restrictGraph G A`. -/
lemma edist_restrictGraph_le_of_ball_subset (G : SimpleGraph V)
    {A : Finset V} {v x : V} {W : ℕ}
    (hball : G.metricBallFinset v W ⊆ A) (hx : x ∈ G.metricBallFinset v W) :
    (restrictGraph G A).edist v x ≤ W := by
  classical
  rw [SimpleGraph.mem_metricBallFinset_iff] at hx
  have hreach : G.Reachable v x :=
    G.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top W) hx)
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hlen : p.length ≤ W := by
    rw [hp]
    have hcoe := hreach.coe_dist_eq_edist
    exact Nat.cast_le.mp (hcoe.symm ▸ hx)
  have hverts_in : ∀ u ∈ p.support, u ∈ A := by
    intro u hu
    apply hball
    rw [SimpleGraph.mem_metricBallFinset_iff]
    let q := p.takeUntil u hu
    have hq_le : q.length ≤ p.length := SimpleGraph.Walk.length_takeUntil_le_length p hu
    exact (G.edist_le q).trans (Nat.cast_le.mpr (hq_le.trans hlen))
  have hwalk : ∀ {a b : V} (w : G.Walk a b),
      (∀ u ∈ w.support, u ∈ A) → ∃ w' : (restrictGraph G A).Walk a b, w'.length = w.length := by
    intro a b w
    induction w with
    | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons a c b hadj tail ih =>
      intro hsup
      have haA : a ∈ A := hsup a (by simp)
      have hcA : c ∈ A := hsup c (by simp)
      obtain ⟨tail', hlen'⟩ := ih fun u hu ↦ hsup u (by simp [hu])
      exact ⟨SimpleGraph.Walk.cons ((restrictGraph_adj_iff G A a c).mpr ⟨hadj, haA, hcA⟩) tail',
        by simp [hlen']⟩
  obtain ⟨p', hp'⟩ := hwalk p hverts_in
  exact ((restrictGraph G A).edist_le p').trans (Nat.cast_le.mpr (hp'.symm ▸ hlen))

/-- **Deterministic Neighborhood Property**: whenever the last phase selects all remaining active
vertices (`∀ u, coins ⟨κ' - 1, _⟩ u = true`), for every vertex `v` there exists a phase `i` and a
source `s ∈ coverPhaseSources ... i` whose cluster `coverClusterTree ... i s` contains the entire
`W`-ball `G.metricBallFinset v W`. -/
theorem cover_covers_ball (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    {κ' W : ℕ} (hκ' : 1 ≤ κ') {coins : Fin κ' → V → Bool}
    (hlast : ∀ u : V, coins ⟨κ' - 1, by omega⟩ u = true) (v : V) :
    ∃ (i : Fin κ') (s : V), s ∈ coverPhaseSources G κ' W coins i ∧
      G.metricBallFinset v W ⊆ (coverClusterTree G id κ' W coins i s).verts := by
  let B := G.metricBallFinset v W
  have hvB : v ∈ B := by simp [B, SimpleGraph.mem_metricBallFinset_iff]
  have hnot_end : ¬ B ⊆ coverActiveVerts G κ' W coins κ' := by
    rw [coverActiveVerts_end_empty G hκ' hlast]
    intro hsub
    exact Finset.notMem_empty v (hsub hvB)
  have hex : ∃ t < κ', B ⊆ coverActiveVerts G κ' W coins t ∧
      ¬ B ⊆ coverActiveVerts G κ' W coins (t + 1) := by
    suffices ∀ m ≤ κ', ¬ B ⊆ coverActiveVerts G κ' W coins m →
        ∃ t < m, B ⊆ coverActiveVerts G κ' W coins t ∧
          ¬ B ⊆ coverActiveVerts G κ' W coins (t + 1) from
      this κ' le_rfl hnot_end
    intro m
    induction m with
    | zero =>
      intro _ hnot
      exact absurd (fun _ _ ↦ Finset.mem_univ _) hnot
    | succ m ih =>
      intro hm hnot
      by_cases hprev : B ⊆ coverActiveVerts G κ' W coins m
      · exact ⟨m, Nat.lt_succ_self m, hprev, hnot⟩
      · obtain ⟨t, ht, h1, h2⟩ := ih (Nat.le_of_succ_le hm) hprev
        exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2⟩
  obtain ⟨t, ht, hB_sub, hB_notsub⟩ := hex
  rw [Finset.not_subset] at hB_notsub
  obtain ⟨w, hwB, hw_not⟩ := hB_notsub
  have hwA : w ∈ coverActiveVerts G κ' W coins t := hB_sub hwB
  simp only [coverActiveVerts, ht, ↓reduceDIte, Finset.mem_sdiff, not_and, not_not] at hw_not
  rcases Finset.mem_biUnion.mp (hw_not hwA) with ⟨s, hsS, hws⟩
  refine ⟨⟨t, ht⟩, s, hsS, ?_⟩
  intro x hxB
  rw [coverClusterTree_verts, SimpleGraph.mem_metricBallFinset_iff]
  rw [SimpleGraph.mem_metricBallFinset_iff] at hws
  have hvw : (coverPhaseGraph G κ' W coins ⟨t, ht⟩).edist v w ≤ W :=
    edist_restrictGraph_le_of_ball_subset G hB_sub hwB
  have hvx : (coverPhaseGraph G κ' W coins ⟨t, ht⟩).edist v x ≤ W :=
    edist_restrictGraph_le_of_ball_subset G hB_sub hxB
  have hwv : (coverPhaseGraph G κ' W coins ⟨t, ht⟩).edist w v ≤ W := by
    rwa [SimpleGraph.edist_comm]
  calc
    (coverPhaseGraph G κ' W coins ⟨t, ht⟩).edist s x
        ≤ (coverPhaseGraph G κ' W coins ⟨t, ht⟩).edist s w +
          (coverPhaseGraph G κ' W coins ⟨t, ht⟩).edist w x := SimpleGraph.edist_triangle
    _ ≤ (coverPhaseGraph G κ' W coins ⟨t, ht⟩).edist s w +
        ((coverPhaseGraph G κ' W coins ⟨t, ht⟩).edist w v +
          (coverPhaseGraph G κ' W coins ⟨t, ht⟩).edist v x) :=
          add_le_add le_rfl SimpleGraph.edist_triangle
    _ ≤ (coverDeleteRadius κ' W t : ℕ∞) + ((W : ℕ∞) + (W : ℕ∞)) :=
          add_le_add hws (add_le_add hwv hvx)
    _ = ((coverRadius κ' W t : ℕ) : ℕ∞) := by
          rw [coverRadius_eq_delete_add ht]
          push_cast
          ring

/-- Symmetry rewrite: a vertex `v` lies in `coverClusterTree ... i s` iff `s` lies in the
`r_i`-ball around `v` in `coverPhaseGraph ... i`. -/
lemma mem_coverClusterTree_iff (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (κ' W : ℕ) (coins : Fin κ' → V → Bool) (i : Fin κ') (s v : V) :
    v ∈ (coverClusterTree G id κ' W coins i s).verts ↔
      s ∈ (coverPhaseGraph G κ' W coins i).metricBallFinset v (coverRadius κ' W i.val) := by
  rw [coverClusterTree_verts, SimpleGraph.mem_metricBallFinset_iff,
    SimpleGraph.mem_metricBallFinset_iff, SimpleGraph.edist_comm]

end Dynamics

/-! ### Probabilistic Sparsity Proof (`lem:smallMaxDegreeOfCover`, `main.tex:375-379`) -/

section Sparsity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Per-phase, per-vertex bad-miss event: vertex `v` has a large `D_i`-ball in `G_i` yet no vertex
in that ball is sampled as a source in phase `i`. -/
def coverBadMiss (G : SimpleGraph V) [DecidableRel G.Adj] (κ' W : ℕ) (i : Fin κ') (v : V) :
    Set (Fin κ' → V → Bool) :=
  { coins |
    i.val + 1 < κ' ∧
    ((Fintype.card V : ℝ) ^ (1 - ((i.val + 1 : ℕ) : ℝ) / (κ' : ℝ))) <
      (((coverPhaseGraph G κ' W coins i).metricBallFinset v (coverDeleteRadius κ' W i.val)).card :
        ℝ) ∧
    ∀ s ∈ coverPhaseSources G κ' W coins i,
      s ∉ (coverPhaseGraph G κ' W coins i).metricBallFinset v (coverDeleteRadius κ' W i.val) }

/-- Per-phase, per-vertex bad-degree event: vertex `v`'s `r_i`-ball in `G_i` has bounded size
`≤ n ^ (1 - i / κ')` yet receives more than `2 * coverAlpha c * n ^ (1 / κ') * log n` sources. -/
def coverBadDeg (G : SimpleGraph V) [DecidableRel G.Adj] (κ' W c : ℕ) (i : Fin κ') (v : V) :
    Set (Fin κ' → V → Bool) :=
  { coins |
    ((((coverPhaseGraph G κ' W coins i).metricBallFinset v (coverRadius κ' W i.val)).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ (1 - (i.val : ℝ) / (κ' : ℝ))) ∧
    (2 * coverAlpha c * (Fintype.card V : ℝ) ^ (1 / (κ' : ℝ)) * Real.log (Fintype.card V) ≤
      (((coverPhaseSources G κ' W coins i).filter fun s ↦
        s ∈ (coverPhaseGraph G κ' W coins i).metricBallFinset v
          (coverRadius κ' W i.val)).card : ℝ)) }

/-- The good probabilistic event for `CoverConstruction`: last-phase full coverage holds and every
vertex belongs to at most `2 * coverAlpha c * n ^ (1 / κ') * log n` clusters per phase. -/
def coverGoodEvent (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (κ' W c : ℕ) : Set (Fin κ' → V → Bool) :=
  { coins |
    (∀ (i : Fin κ'), i.val + 1 = κ' → ∀ u : V, coins i u = true) ∧
    (∀ (i : Fin κ') (v : V),
      (((coverPhaseSources G κ' W coins i).filter fun s ↦
          v ∈ (coverClusterTree G id κ' W coins i s).verts).card : ℝ) ≤
        2 * coverAlpha c * (Fintype.card V : ℝ) ^ (1 / (κ' : ℝ)) * Real.log (Fintype.card V)) }

lemma coverGoodEvent_last {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ}
    {κ' W c : ℕ} {coins : Fin κ' → V → Bool}
    (hgood : coins ∈ coverGoodEvent G id κ' W c)
    (i : Fin κ') (hlast : i.val + 1 = κ') (u : V) :
    coins i u = true :=
  hgood.1 i hlast u

omit [DecidableEq V] in
private lemma ball_subset_active_of_card_gt_one (G : SimpleGraph V)
    {A : Finset V} {v : V} {r : ℕ}
    (hcard : 1 < ((restrictGraph G A).metricBallFinset v r).card) :
    (restrictGraph G A).metricBallFinset v r ⊆ A := by
  classical
  have hvA : v ∈ A := by
    by_contra hvNot
    have hsub : (restrictGraph G A).metricBallFinset v r ⊆ {v} := by
      intro x hx
      rw [SimpleGraph.mem_metricBallFinset_iff] at hx
      rw [Finset.mem_singleton]
      by_contra hxv
      have hreach := (restrictGraph G A).reachable_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hx)
      obtain ⟨w⟩ := hreach
      cases w with
      | nil => exact hxv rfl
      | cons hadj _ => exact hvNot ((restrictGraph_adj_iff G A _ _).mp hadj).2.1
    have hle := (Finset.card_le_card hsub).trans (by simp : ({v} : Finset V).card ≤ 1)
    omega
  intro x hx
  by_cases hxv : x = v
  · exact hxv ▸ hvA
  · rw [SimpleGraph.mem_metricBallFinset_iff] at hx
    have hreach := (restrictGraph G A).reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hx)
    obtain ⟨w⟩ := hreach
    have hnil : ¬ w.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hxv)
    exact ((restrictGraph_adj_iff G A _ _).mp (w.adj_penultimate hnil)).2.2

private lemma prob_coverBadMiss_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ' W c : ℕ} (hn : 2 ≤ Fintype.card V) (i : Fin κ') (v : V) :
    ((coverCoinsPMF V κ' c).toOuterMeasure (coverBadMiss G κ' W i v)).toReal ≤
      (Fintype.card V : ℝ) ^ (-((c : ℝ) + 4)) := by
  let n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  refine pi_toOuterMeasure_le_of_slice_le _ i _ fun x ↦ ?_
  have hA_eq : ∀ b : V → Bool,
      coverActiveVerts G κ' W (Function.update x i b) i.val =
        coverActiveVerts G κ' W x i.val := fun b ↦
    coverActiveVerts_congr_lt G κ' W i.val fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ by subst h; omega
      simp [Function.update, hne]
  have hG_eq : ∀ b : V → Bool,
      coverPhaseGraph G κ' W (Function.update x i b) i = coverPhaseGraph G κ' W x i := fun b ↦ by
    simp only [coverPhaseGraph, hA_eq b]
  let A := coverActiveVerts G κ' W x i.val
  let B := (coverPhaseGraph G κ' W x i).metricBallFinset v (coverDeleteRadius κ' W i.val)
  let exp_i : ℝ := 1 - ((i.val + 1 : ℕ) : ℝ) / (κ' : ℝ)
  by_cases hcond : i.val + 1 < κ' ∧ (n : ℝ) ^ exp_i < (B.card : ℝ)
  · rcases hcond with ⟨hlt, hB_big⟩
    have hexp_nn : 0 ≤ exp_i := by
      have hle : ((i.val + 1 : ℕ) : ℝ) ≤ (κ' : ℝ) := by exact_mod_cast hlt.le
      have hκ'_pos : (0 : ℝ) < (κ' : ℝ) := by exact_mod_cast (show 0 < κ' by omega)
      have hdiv : ((i.val + 1 : ℕ) : ℝ) / (κ' : ℝ) ≤ 1 := (div_le_one hκ'_pos).mpr hle
      dsimp only [exp_i]; linarith
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ exp_i := Real.one_le_rpow hn_ge1 hexp_nn
    have hB_gt1 : 1 < B.card := by
      have : (1 : ℝ) < (B.card : ℝ) := hpow_ge1.trans_lt hB_big
      exact_mod_cast this
    have hB_sub_A : B ⊆ A := ball_subset_active_of_card_gt_one G hB_gt1
    have hsub_ev : { b : V → Bool | Function.update x i b ∈ coverBadMiss G κ' W i v } ⊆
        { b : V → Bool | ∀ u ∈ B, b u = false } := by
      intro b hb u huB
      rcases hb with ⟨_, _, hmiss⟩
      have huA : u ∈ A := hB_sub_A huB
      cases hbu : b u with
      | false => rfl
      | true =>
        exfalso
        have huS : u ∈ coverPhaseSources G κ' W (Function.update x i b) i :=
          Finset.mem_filter.mpr ⟨(hA_eq b).symm ▸ huA, by simp [hbu]⟩
        exact hmiss u huS (by rw [hG_eq b]; exact huB)
    have hmono :
        ((Cslib.Probability.PMF.pi fun _ : V ↦
          bernoulliPMF (coverProbNN n κ' c i) (coverProbNN_le_one n κ' c i)).toOuterMeasure
          { b : V → Bool | Function.update x i b ∈ coverBadMiss G κ' W i v }).toReal ≤
        ((Cslib.Probability.PMF.pi fun _ : V ↦
          bernoulliPMF (coverProbNN n κ' c i) (coverProbNN_le_one n κ' c i)).toOuterMeasure
          { b : V → Bool | ∀ u ∈ B, b u = false }).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hsub_ev)
    have hprob_val : (coverProbNN n κ' c i : ℝ) =
        min 1 (coverAlpha c * Real.log n / (n : ℝ) ^ exp_i) := by
      have hne : i.val + 1 ≠ κ' := by omega
      have hpos_frac : 0 ≤ coverAlpha c * Real.log n / (n : ℝ) ^ exp_i := by
        have ha : 0 ≤ coverAlpha c := by unfold coverAlpha; positivity
        positivity
      change coverProbReal n κ' c i = _
      unfold coverProbReal
      simp only [hne, ↓reduceIte]
      dsimp only [exp_i] at hpos_frac ⊢
      rw [max_eq_right hpos_frac]
    by_cases h1 : 1 ≤ coverAlpha c * Real.log n / (n : ℝ) ^ exp_i
    · have hp1 : (coverProbNN n κ' c i : ℝ) = 1 := by rw [hprob_val, min_eq_left h1]
      have hmiss0 := pi_bernoulli_all_false_eq (coverProbNN n κ' c i)
        (coverProbNN_le_one n κ' c i) B
      rw [hp1, sub_self, zero_pow (by omega : B.card ≠ 0)] at hmiss0
      exact (hmono.trans hmiss0.le).trans (by positivity)
    · push Not at h1
      have hmiss_le := pi_bernoulli_all_false_le (coverProbNN n κ' c i)
        (coverProbNN_le_one n κ' c i) B
      have hp_eq : (coverProbNN n κ' c i : ℝ) = coverAlpha c * Real.log n / (n : ℝ) ^ exp_i := by
        rw [hprob_val, min_eq_right h1.le]
      have hpow_pos : (0 : ℝ) < (n : ℝ) ^ exp_i := Real.rpow_pos_of_pos hn_pos _
      have hca_ge : (c : ℝ) + 4 ≤ coverAlpha c := by unfold coverAlpha; linarith
      have h1' : coverAlpha c * Real.log n ≤
          (coverAlpha c * Real.log n / (n : ℝ) ^ exp_i) * (B.card : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
        exact mul_le_mul_of_nonneg_left hB_big.le (by unfold coverAlpha; positivity)
      have hprod_ge : ((c : ℝ) + 4) * Real.log n ≤ (coverProbNN n κ' c i : ℝ) * (B.card : ℝ) := by
        rw [hp_eq]
        nlinarith
      exact (hmono.trans hmiss_le).trans (by
        rw [Real.rpow_def_of_pos hn_pos]
        exact Real.exp_le_exp.mpr (by linarith))
  · have hempty : { b : V → Bool | Function.update x i b ∈ coverBadMiss G κ' W i v } = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hb
      exact hcond ⟨hb.1, by simpa only [n, B, exp_i, hG_eq b] using hb.2.1⟩
    rw [hempty]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity

private lemma prob_coverBadDeg_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {κ' W c : ℕ} (hn : 2 ≤ Fintype.card V) (i : Fin κ') (v : V) :
    ((coverCoinsPMF V κ' c).toOuterMeasure (coverBadDeg G κ' W c i v)).toReal ≤
      (Fintype.card V : ℝ) ^ (-((c : ℝ) + 4)) := by
  let n := Fintype.card V
  have hi_lt : i.val < κ' := i.isLt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog_pos : 0 < Real.log n := by linarith
  have hκ'_pos : (0 : ℝ) < (κ' : ℝ) := by exact_mod_cast (show 0 < κ' by omega)
  have hrpow_inv_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (κ' : ℝ)) :=
    Real.one_le_rpow hn_ge1 (by positivity)
  have ha_ge : (12 : ℝ) ≤ coverAlpha c := by unfold coverAlpha; linarith
  refine pi_toOuterMeasure_le_of_slice_le _ i _ fun x ↦ ?_
  have hA_eq : ∀ b : V → Bool,
      coverActiveVerts G κ' W (Function.update x i b) i.val =
        coverActiveVerts G κ' W x i.val := fun b ↦
    coverActiveVerts_congr_lt G κ' W i.val fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ by subst h; omega
      simp [Function.update, hne]
  have hG_eq : ∀ b : V → Bool,
      coverPhaseGraph G κ' W (Function.update x i b) i = coverPhaseGraph G κ' W x i := fun b ↦ by
    simp only [coverPhaseGraph, hA_eq b]
  let A := coverActiveVerts G κ' W x i.val
  let B := (coverPhaseGraph G κ' W x i).metricBallFinset v (coverRadius κ' W i.val)
  let exp_cur : ℝ := 1 - (i.val : ℝ) / (κ' : ℝ)
  let μ : ℝ := coverAlpha c * (n : ℝ) ^ (1 / (κ' : ℝ)) * Real.log n
  by_cases hB_le : (B.card : ℝ) ≤ (n : ℝ) ^ exp_cur
  · by_cases hlast : i.val + 1 = κ'
    · -- Last phase: `1 - i / κ' = 1 / κ'`, so `|B| ≤ n ^ (1 / κ') < 2 * μ` deterministically!
      have hexp_eq : exp_cur = 1 / (κ' : ℝ) := by
        have h1 : (i.val : ℝ) + 1 = (κ' : ℝ) := by exact_mod_cast hlast
        have hne : (κ' : ℝ) ≠ 0 := hκ'_pos.ne'
        dsimp only [exp_cur]
        rw [sub_eq_iff_eq_add, ← add_div, add_comm, h1, div_self hne]
      have hempty : { b : V → Bool | Function.update x i b ∈ coverBadDeg G κ' W c i v } = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hb
        have hcard_le_B : (((coverPhaseSources G κ' W (Function.update x i b) i).filter fun s ↦
            s ∈ (coverPhaseGraph G κ' W (Function.update x i b) i).metricBallFinset v
              (coverRadius κ' W i.val)).card : ℝ) ≤ (B.card : ℝ) := by
          exact_mod_cast Finset.card_le_card fun s hs ↦ by
            simpa [B, hG_eq b] using (Finset.mem_filter.mp hs).2
        have hle1 : (B.card : ℝ) ≤ (n : ℝ) ^ (1 / (κ' : ℝ)) := hexp_eq ▸ hB_le
        have hprod : (1 : ℝ) < 2 * coverAlpha c * Real.log n := by nlinarith
        have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 / (κ' : ℝ)) := by linarith
        have hstrict : (n : ℝ) ^ (1 / (κ' : ℝ)) < 2 * μ := by
          have := mul_lt_mul_of_pos_right hprod hrpow_pos
          dsimp only [μ]
          linarith
        linarith [hb.2]
      rw [hempty]
      simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
    · -- Non-last phase `i + 1 < κ'`:
      let exp_next : ℝ := 1 - ((i.val + 1 : ℕ) : ℝ) / (κ' : ℝ)
      have hexp_split : exp_cur = exp_next + 1 / (κ' : ℝ) := by
        dsimp only [exp_cur, exp_next]
        push_cast
        ring
      have hpow_split : (n : ℝ) ^ exp_cur = (n : ℝ) ^ exp_next * (n : ℝ) ^ (1 / (κ' : ℝ)) := by
        rw [hexp_split, Real.rpow_add hn_pos]
      have hpow_next_pos : (0 : ℝ) < (n : ℝ) ^ exp_next := Real.rpow_pos_of_pos hn_pos _
      have hprob_val : (coverProbNN n κ' c i : ℝ) =
          min 1 (coverAlpha c * Real.log n / (n : ℝ) ^ exp_next) := by
        have hpos_frac : 0 ≤ coverAlpha c * Real.log n / (n : ℝ) ^ exp_next := by
          have ha : 0 ≤ coverAlpha c := by unfold coverAlpha; positivity
          positivity
        change coverProbReal n κ' c i = _
        unfold coverProbReal
        simp only [hlast, ↓reduceIte]
        dsimp only [exp_next] at hpos_frac ⊢
        rw [max_eq_right hpos_frac]
      by_cases h1 : 1 ≤ coverAlpha c * Real.log n / (n : ℝ) ^ exp_next
      · -- `p_i = 1`: `n ^ exp_next ≤ a * log n`, so `|B| ≤ n ^ exp_cur ≤ μ < 2 * μ`!
        have hnext_le : (n : ℝ) ^ exp_next ≤ coverAlpha c * Real.log n :=
          (one_le_div hpow_next_pos).mp h1
        have hB_lt : (B.card : ℝ) < 2 * μ := by
          have hB_le_μ : (B.card : ℝ) ≤ μ := by
            calc
              (B.card : ℝ) ≤ (n : ℝ) ^ exp_next * (n : ℝ) ^ (1 / (κ' : ℝ)) := hpow_split ▸ hB_le
              _ ≤ (coverAlpha c * Real.log n) * (n : ℝ) ^ (1 / (κ' : ℝ)) :=
                mul_le_mul_of_nonneg_right hnext_le (by positivity)
              _ = μ := by dsimp only [μ]; ring
          have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
          linarith
        have hempty : { b : V → Bool | Function.update x i b ∈ coverBadDeg G κ' W c i v } = ∅ := by
          ext b
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hb
          have hcard_le_B : (((coverPhaseSources G κ' W (Function.update x i b) i).filter fun s ↦
              s ∈ (coverPhaseGraph G κ' W (Function.update x i b) i).metricBallFinset v
                (coverRadius κ' W i.val)).card : ℝ) ≤ (B.card : ℝ) := by
            exact_mod_cast Finset.card_le_card fun s hs ↦ by
              simpa [B, hG_eq b] using (Finset.mem_filter.mp hs).2
          linarith [hb.2]
        rw [hempty]
        simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
        positivity
      · -- `p_i < 1`: apply `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one` with `δ = 1`!
        push Not at h1
        have hp_eq : (coverProbNN n κ' c i : ℝ) =
            coverAlpha c * Real.log n / (n : ℝ) ^ exp_next := by
          rw [hprob_val, min_eq_right h1.le]
        let score : V → Bool → ℝ := fun u b ↦ if u ∈ A ∧ u ∈ B ∧ b = true then 1 else 0
        have hscore : ∀ u b, b ∈ (bernoulliPMF (coverProbNN n κ' c i)
            (coverProbNN_le_one n κ' c i)).support → score u b ∈ Set.Icc (0 : ℝ) 1 := by
          intro u b _
          dsimp only [score]
          split_ifs <;> simp
        have hmean_le : (∑ u : V, ∑ b : Bool,
            (bernoulliPMF (coverProbNN n κ' c i) (coverProbNN_le_one n κ' c i) b).toReal *
              score u b) ≤ μ := by
          have hterm : ∀ u : V,
              (∑ b : Bool, (bernoulliPMF (coverProbNN n κ' c i)
                (coverProbNN_le_one n κ' c i) b).toReal * score u b) =
              if u ∈ A ∧ u ∈ B then (coverProbNN n κ' c i : ℝ) else 0 := by
            intro u
            rw [Fintype.sum_bool]
            by_cases hu : u ∈ A ∧ u ∈ B
            · simp [score, hu, bernoulliPMF_apply]
            · simp [score, hu]
          simp_rw [hterm]
          have hsum_le : (∑ u : V, if u ∈ A ∧ u ∈ B then (coverProbNN n κ' c i : ℝ) else 0) ≤
              (B.card : ℝ) * (coverProbNN n κ' c i : ℝ) := by
            have h1' : (∑ u : V, if u ∈ A ∧ u ∈ B then (coverProbNN n κ' c i : ℝ) else 0) ≤
                ∑ u : V, if u ∈ B then (coverProbNN n κ' c i : ℝ) else 0 := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              by_cases huB : u ∈ B
              · by_cases huA : u ∈ A <;> simp [huA, huB]
              · simp [huB]
            refine h1'.trans (le_of_eq ?_)
            simp
          calc
            (∑ u : V, if u ∈ A ∧ u ∈ B then (coverProbNN n κ' c i : ℝ) else 0)
                ≤ (B.card : ℝ) * (coverProbNN n κ' c i : ℝ) := hsum_le
            _ ≤ (n : ℝ) ^ exp_cur * (coverProbNN n κ' c i : ℝ) :=
                  mul_le_mul_of_nonneg_right hB_le (NNReal.coe_nonneg _)
            _ = ((n : ℝ) ^ exp_next * (n : ℝ) ^ (1 / (κ' : ℝ))) *
                  (coverAlpha c * Real.log n / (n : ℝ) ^ exp_next) := by
                  rw [hpow_split, hp_eq]
            _ = μ := by
                  dsimp only [μ]
                  field_simp [hpow_next_pos.ne']
        have hsub_ev : { b : V → Bool | Function.update x i b ∈ coverBadDeg G κ' W c i v } ⊆
            { b : V → Bool | (1 + (1 : ℝ)) * μ ≤ ∑ u : V, score u (b u) } := by
          intro b hb
          have hcard_eq : ∑ u : V, score u (b u) =
              (((coverPhaseSources G κ' W (Function.update x i b) i).filter fun s ↦
                s ∈ (coverPhaseGraph G κ' W (Function.update x i b) i).metricBallFinset v
                  (coverRadius κ' W i.val)).card : ℝ) := by
            simp only [score, Finset.sum_boole]
            congr 2
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, coverPhaseSources, hA_eq b,
              hG_eq b, Function.update_self]
            tauto
          change (1 + (1 : ℝ)) * μ ≤ ∑ u : V, score u (b u)
          rw [hcard_eq]
          dsimp only [μ, n]
          linarith [hb.2]
        have hmono :
            ((Cslib.Probability.PMF.pi fun _ : V ↦
              bernoulliPMF (coverProbNN n κ' c i) (coverProbNN_le_one n κ' c i)).toOuterMeasure
              { b : V → Bool | Function.update x i b ∈ coverBadDeg G κ' W c i v }).toReal ≤
            ((Cslib.Probability.PMF.pi fun _ : V ↦
              bernoulliPMF (coverProbNN n κ' c i) (coverProbNN_le_one n κ' c i)).toOuterMeasure
              { b : V → Bool | (1 + (1 : ℝ)) * μ ≤ ∑ u : V, score u (b u) }).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.OuterMeasure.mono _ hsub_ev)
        have hchern := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
          (fun _ : V ↦ bernoulliPMF (coverProbNN n κ' c i) (coverProbNN_le_one n κ' c i))
          score hscore hmean_le (by norm_num : (0 : ℝ) ≤ 1) (le_rfl : (1 : ℝ) ≤ 1)
        refine (hmono.trans hchern).trans ?_
        rw [Real.rpow_def_of_pos hn_pos]
        apply Real.exp_le_exp.mpr
        have hμ_ge : coverAlpha c * Real.log n ≤ μ := by
          dsimp only [μ]
          have ha0 : 0 ≤ coverAlpha c := by unfold coverAlpha; positivity
          have hmul : coverAlpha c * 1 * Real.log n ≤
              coverAlpha c * (n : ℝ) ^ (1 / (κ' : ℝ)) * Real.log n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_inv_ge1 ha0) hlog_pos.le
          linarith
        have hdiv3 : ((c : ℝ) + 4) * Real.log n = coverAlpha c * Real.log n / 3 := by
          unfold coverAlpha; ring
        linarith
  · have hempty : { b : V → Bool | Function.update x i b ∈ coverBadDeg G κ' W c i v } = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hb
      exact hB_le (by simpa [B, hG_eq b] using hb.1)
    rw [hempty]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity

/-- High-probability bound on the good event `coverGoodEvent`: for every graph `G` with `n ≥ 2`,
`1 ≤ κ' ≤ n`, `W ≥ 1`, and exponent `c ≥ 1`, the failure probability is at most `n ^ (-c)`. -/
theorem cover_whp_goodEvent (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    {κ' W c : ℕ} (hn : 2 ≤ Fintype.card V) (hκ'_le : κ' ≤ Fintype.card V) :
    ((coverCoinsPMF V κ' c).toOuterMeasure (coverGoodEvent G id κ' W c)ᶜ).toReal ≤
      (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- On support, if no `coverBadMiss` and no `coverBadDeg` occurs, then `coverGoodEvent` holds!
  let badUnion : Set (Fin κ' → V → Bool) :=
    (⋃ p ∈ (Finset.univ : Finset (Fin κ' × V)), coverBadMiss G κ' W p.1 p.2) ∪
    (⋃ p ∈ (Finset.univ : Finset (Fin κ' × V)), coverBadDeg G κ' W c p.1 p.2) ∪
    (coverCoinsPMF V κ' c).supportᶜ
  have hcompl_sub : (coverGoodEvent G id κ' W c)ᶜ ⊆ badUnion := by
    intro coins hnotGood
    by_contra hnotBad
    simp only [badUnion, Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, not_or, not_exists,
      not_not] at hnotBad
    rcases hnotBad with ⟨⟨hnoMiss, hnoDeg⟩, hsupp⟩
    apply hnotGood
    refine ⟨fun i hlast u ↦ coverCoinsPMF_support_last hsupp i hlast u, fun i v ↦ ?_⟩
    -- Rewrite vertex-membership count as ball-membership count by symmetry of `edist`.
    have hfilt_eq :
        ((coverPhaseSources G κ' W coins i).filter fun s ↦
          v ∈ (coverClusterTree G id κ' W coins i s).verts) =
        ((coverPhaseSources G κ' W coins i).filter fun s ↦
          s ∈ (coverPhaseGraph G κ' W coins i).metricBallFinset v (coverRadius κ' W i.val)) := by
      ext s
      simp only [Finset.mem_filter, mem_coverClusterTree_iff]
    rw [hfilt_eq]
    by_cases hv_act : v ∈ coverActiveVerts G κ' W coins i.val
    · -- Prove `|B_{G_i}(v, r_i)| ≤ n ^ (1 - i / κ')`, then apply `¬ coverBadDeg`!
      have hB_le :
          (((coverPhaseGraph G κ' W coins i).metricBallFinset v (coverRadius κ' W i.val)).card :
            ℝ) ≤ (n : ℝ) ^ (1 - (i.val : ℝ) / (κ' : ℝ)) := by
        cases hi0 : i.val with
        | zero =>
          simp only [Nat.cast_zero, zero_div, sub_zero, Real.rpow_one]
          exact_mod_cast Finset.card_le_univ _
        | succ j =>
          have hj_lt : j < κ' := by omega
          have hj1_lt : j + 1 < κ' := by omega
          let jFin : Fin κ' := ⟨j, hj_lt⟩
          -- Since `v ∈ A_{j+1}`, no source in `S_j` was in `B_{G_j}(v, D_j)`!
          have hv_next : v ∈ coverActiveVerts G κ' W coins (j + 1) := hi0 ▸ hv_act
          simp only [coverActiveVerts, hj_lt, ↓reduceDIte, Finset.mem_sdiff, Finset.mem_biUnion,
            not_exists, not_and] at hv_next
          have hno_src : ∀ s ∈ coverPhaseSources G κ' W coins jFin,
              s ∉ (coverPhaseGraph G κ' W coins jFin).metricBallFinset v
                (coverDeleteRadius κ' W j) := by
            intro s hsS hsB
            rw [SimpleGraph.mem_metricBallFinset_iff, SimpleGraph.edist_comm] at hsB
            exact hv_next.2 s hsS (SimpleGraph.mem_metricBallFinset_iff.mpr hsB)
          have hnot_miss := hnoMiss (jFin, v) (Finset.mem_univ _)
          simp only [coverBadMiss, Set.mem_ofPred_eq, not_and] at hnot_miss
          have hj_card_le :
              (((coverPhaseGraph G κ' W coins jFin).metricBallFinset v
                (coverDeleteRadius κ' W j)).card : ℝ) ≤
              (n : ℝ) ^ (1 - ((j + 1 : ℕ) : ℝ) / (κ' : ℝ)) := by
            by_contra hgt
            push Not at hgt
            exact hnot_miss hj1_lt hgt hno_src
          -- `B_{G_{j+1}}(v, r_{j+1}) ⊆ B_{G_j}(v, D_j)` since `G_{j+1} ≤ G_j` and `r_{j+1} = D_j`.
          have hsub_ball :
              (coverPhaseGraph G κ' W coins i).metricBallFinset v (coverRadius κ' W i.val) ⊆
              (coverPhaseGraph G κ' W coins jFin).metricBallFinset v
                (coverDeleteRadius κ' W j) := by
            intro w hw
            rw [SimpleGraph.mem_metricBallFinset_iff] at hw ⊢
            have hle_G : coverPhaseGraph G κ' W coins i ≤ coverPhaseGraph G κ' W coins jFin := by
              unfold coverPhaseGraph
              rw [hi0]
              exact restrictGraph_mono G (coverActiveVerts_succ_subset G κ' W coins j)
            have hrad : coverRadius κ' W i.val = coverDeleteRadius κ' W j := by
              rw [hi0, coverDeleteRadius_eq_next_radius hj1_lt]
            exact (SimpleGraph.edist_anti hle_G).trans (hrad ▸ hw)
          have hcard_mono :
              (((coverPhaseGraph G κ' W coins i).metricBallFinset v (coverRadius κ' W i.val)).card :
                ℝ) ≤
              (((coverPhaseGraph G κ' W coins jFin).metricBallFinset v
                (coverDeleteRadius κ' W j)).card : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsub_ball
          rw [hi0] at hcard_mono
          exact hcard_mono.trans hj_card_le
      have hnot_deg := hnoDeg (i, v) (Finset.mem_univ _)
      simp only [coverBadDeg, Set.mem_ofPred_eq, not_and, not_le] at hnot_deg
      exact (hnot_deg hB_le).le
    · -- If `v ∉ A_i`, then `B_{G_i}(v, r_i) = {v}` and `v ∉ S_i`, so filter is empty (`0 ≤ ...`)!
      have hempty : ((coverPhaseSources G κ' W coins i).filter fun s ↦
          s ∈ (coverPhaseGraph G κ' W coins i).metricBallFinset v
            (coverRadius κ' W i.val)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s hsS hsB
        have hsA : s ∈ coverActiveVerts G κ' W coins i.val := (Finset.mem_filter.mp hsS).1
        have hsv : s ≠ v := fun h ↦ hv_act (h ▸ hsA)
        rw [SimpleGraph.mem_metricBallFinset_iff] at hsB
        have hreach := (coverPhaseGraph G κ' W coins i).reachable_of_edist_ne_top
          (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hsB)
        obtain ⟨w⟩ := hreach
        cases w with
        | nil => exact hsv rfl
        | cons hadj _ => exact hv_act ((restrictGraph_adj_iff G _ _ _).mp hadj).2.1
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have ha_nn : 0 ≤ coverAlpha c := by unfold coverAlpha; positivity
      positivity
  have hsupp0 : (coverCoinsPMF V κ' c).toOuterMeasure (coverCoinsPMF V κ' c).supportᶜ = 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_eq_zero]
    intro x _
    by_cases hx : x ∈ (coverCoinsPMF V κ' c).support
    · simp [Set.indicator, hx]
    · simp only [PMF.mem_support_iff, not_not] at hx
      simp [Set.indicator, hx]
  have houter_le :
      ((coverCoinsPMF V κ' c).toOuterMeasure (coverGoodEvent G id κ' W c)ᶜ).toReal ≤
      ((coverCoinsPMF V κ' c).toOuterMeasure
        (⋃ p ∈ (Finset.univ : Finset (Fin κ' × V)), coverBadMiss G κ' W p.1 p.2)).toReal +
      ((coverCoinsPMF V κ' c).toOuterMeasure
        (⋃ p ∈ (Finset.univ : Finset (Fin κ' × V)), coverBadDeg G κ' W c p.1 p.2)).toReal := by
    have h1 := ENNReal.toReal_mono
      (Cslib.Probability.PMF.toOuterMeasure_ne_top (coverCoinsPMF V κ' c) badUnion)
      ((coverCoinsPMF V κ' c).toOuterMeasure.mono hcompl_sub)
    have h2 : (coverCoinsPMF V κ' c).toOuterMeasure badUnion ≤
        (coverCoinsPMF V κ' c).toOuterMeasure
          (⋃ p ∈ (Finset.univ : Finset (Fin κ' × V)), coverBadMiss G κ' W p.1 p.2) +
        (coverCoinsPMF V κ' c).toOuterMeasure
          (⋃ p ∈ (Finset.univ : Finset (Fin κ' × V)), coverBadDeg G κ' W c p.1 p.2) := by
      have hu1 := MeasureTheory.measure_union_le (μ := (coverCoinsPMF V κ' c).toOuterMeasure)
        ((⋃ p ∈ (Finset.univ : Finset (Fin κ' × V)), coverBadMiss G κ' W p.1 p.2) ∪
          (⋃ p ∈ (Finset.univ : Finset (Fin κ' × V)), coverBadDeg G κ' W c p.1 p.2))
        (coverCoinsPMF V κ' c).supportᶜ
      rw [hsupp0, add_zero] at hu1
      exact hu1.trans (MeasureTheory.measure_union_le _ _)
    refine h1.trans ?_
    have hne1 := Cslib.Probability.PMF.toOuterMeasure_ne_top (coverCoinsPMF V κ' c)
      (⋃ p ∈ (Finset.univ : Finset (Fin κ' × V)), coverBadMiss G κ' W p.1 p.2)
    have hne2 := Cslib.Probability.PMF.toOuterMeasure_ne_top (coverCoinsPMF V κ' c)
      (⋃ p ∈ (Finset.univ : Finset (Fin κ' × V)), coverBadDeg G κ' W c p.1 p.2)
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) h2).trans
      (le_of_eq (ENNReal.toReal_add hne1 hne2))
  have hsum1 := (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
    (coverCoinsPMF V κ' c) (Finset.univ : Finset (Fin κ' × V))
    (fun p ↦ coverBadMiss G κ' W p.1 p.2)).trans
    (Finset.sum_le_sum fun p _ ↦ prob_coverBadMiss_le G hn p.1 p.2)
  have hsum2 := (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
    (coverCoinsPMF V κ' c) (Finset.univ : Finset (Fin κ' × V))
    (fun p ↦ coverBadDeg G κ' W c p.1 p.2)).trans
    (Finset.sum_le_sum fun p _ ↦ prob_coverBadDeg_le G hn p.1 p.2)
  have hcard_univ : ((Finset.univ : Finset (Fin κ' × V)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (Finset.univ : Finset (Fin κ' × V)).card = κ' * n := by
      simp [Fintype.card_prod, n]
    rw [this]
    have hle : (κ' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hκ'_le
    push_cast
    nlinarith
  have h2_le : (2 : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ (-((c : ℝ) + 4)) ≤ (n : ℝ) ^ (-(c : ℝ)) := by
    have hpow4 : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 4)) =
        (n : ℝ) ^ (-(c : ℝ)) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; ring
    have hcast2 : (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hinv : (2 : ℝ) * ((n : ℝ) ^ (2 : ℝ))⁻¹ ≤ 1 := by
      have hpos2 : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by positivity
      rw [← div_eq_mul_inv, div_le_one hpos2]
      linarith
    calc
      2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-((c : ℝ) + 4))
          = 2 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 4))) := by rw [hcast2]; ring
      _ = (2 * ((n : ℝ) ^ (2 : ℝ))⁻¹) * (n : ℝ) ^ (-(c : ℝ)) := by rw [hpow4]; ring
      _ ≤ 1 * (n : ℝ) ^ (-(c : ℝ)) :=
            mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(c : ℝ)) := one_mul _
  have hsum_const : ∀ (f : Fin κ' × V → ℝ), (∀ p, f p = (n : ℝ) ^ (-((c : ℝ) + 4))) →
      ∑ p ∈ (Finset.univ : Finset (Fin κ' × V)), f p ≤
        (n : ℝ) ^ 2 * (n : ℝ) ^ (-((c : ℝ) + 4)) := by
    intro f hf
    simp_rw [hf, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_univ (Real.rpow_nonneg hn_pos.le _)
  have h1' : (∑ _p ∈ (Finset.univ : Finset (Fin κ' × V)), (n : ℝ) ^ (-((c : ℝ) + 4))) ≤
      (n : ℝ) ^ 2 * (n : ℝ) ^ (-((c : ℝ) + 4)) := hsum_const _ fun _ ↦ rfl
  linarith

/-- On `coverGoodEvent`, every vertex appears in at most
`4 * coverAlpha c * κ * n ^ (1 / κ) * log n` clusters across all phases. -/
theorem coverVertexDegree_le_of_goodEvent (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    {κ W c : ℕ} (hκ : 1 ≤ κ) (hn : 2 ≤ Fintype.card V)
    {coins : Fin (coverPhases κ (Fintype.card V)) → V → Bool}
    (hgood : coins ∈ coverGoodEvent G id (coverPhases κ (Fintype.card V)) W c) (v : V) :
    (coverVertexDegree G id (coverPhases κ (Fintype.card V)) W coins v : ℝ) ≤
      4 * coverAlpha c * (κ : ℝ) * (Fintype.card V : ℝ) ^ (1 / (κ : ℝ)) *
        Real.log (Fintype.card V) := by
  let n := Fintype.card V
  let κ' := coverPhases κ n
  have hsum : (coverVertexDegree G id κ' W coins v : ℝ) ≤
      (κ' : ℝ) * (2 * coverAlpha c * (n : ℝ) ^ (1 / (κ' : ℝ)) * Real.log n) := by
    unfold coverVertexDegree
    push_cast
    calc
      ∑ i : Fin κ', (((coverPhaseSources G κ' W coins i).filter fun s ↦
          v ∈ (coverClusterTree G id κ' W coins i s).verts).card : ℝ)
          ≤ ∑ _i : Fin κ',
              (2 * coverAlpha c * (n : ℝ) ^ (1 / (κ' : ℝ)) * Real.log n) :=
            Finset.sum_le_sum fun i _ ↦ hgood.2 i v
      _ = (κ' : ℝ) * (2 * coverAlpha c * (n : ℝ) ^ (1 / (κ' : ℝ)) * Real.log n) := by simp
  have hκ'_le : (κ' : ℝ) ≤ (κ : ℝ) := by exact_mod_cast coverPhases_le_kappa κ n
  have hrpow_le := rpow_inv_coverPhases_le hκ hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have ha_nn : 0 ≤ coverAlpha c := by unfold coverAlpha; positivity
  refine hsum.trans ?_
  calc
    (κ' : ℝ) * (2 * coverAlpha c * (n : ℝ) ^ (1 / (κ' : ℝ)) * Real.log n)
        ≤ (κ : ℝ) * (2 * coverAlpha c * (2 * (n : ℝ) ^ (1 / (κ : ℝ))) * Real.log n) := by
          gcongr
    _ = 4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n := by ring

/-- Variant of `coverVertexDegree_le_of_goodEvent` avoiding dependent rewrites on `coverPhases`. -/
theorem coverVertexDegree_le_of_goodEvent_of_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) {κ κ' W c : ℕ} (hκ : 1 ≤ κ) (hn : 2 ≤ Fintype.card V)
    (heq : coverPhases κ (Fintype.card V) = κ')
    {coins : Fin κ' → V → Bool} (hgood : coins ∈ coverGoodEvent G id κ' W c) (v : V) :
    (coverVertexDegree G id κ' W coins v : ℝ) ≤
      4 * coverAlpha c * (κ : ℝ) * (Fintype.card V : ℝ) ^ (1 / (κ : ℝ)) *
        Real.log (Fintype.card V) := by
  subst heq
  exact coverVertexDegree_le_of_goodEvent G id hκ hn hgood v

/-- **Lemma `lem:smallMaxDegreeOfCover` (`main.tex:375-379`, Corollary A.6 in `[Elkin06]`)**:
For every polynomial high-probability exponent `c : ℕ`, there exists a constant `C_deg > 0`
(specifically `C_deg = 12 * (c + 4)`) such that for every finite graph `G` (`n ≥ 2`), `κ ≥ 1`, and
`W ≥ 1`, with probability at least `1 - n ^ (-c)` under `coverCoinsPMF`, every vertex `v ∈ V`
appears in at most `C_deg * κ * n ^ (1 / κ) * log n` clusters of the cover computed by
`CoverConstruction`. -/
theorem lem_smallMaxDegreeOfCover (c : ℕ) :
    ∃ C_deg : ℝ, 0 < C_deg ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hn : 2 ≤ Fintype.card V) (id : V → ℕ)
        (κ W : ℕ) (_hκ : 1 ≤ κ),
        let n := Fintype.card V
        let κ' := coverPhases κ n
        ((coverCoinsPMF V κ' c).toOuterMeasure
          { coins | ∀ v : V,
              (coverVertexDegree G id κ' W coins v : ℝ) ≤
                C_deg * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n }).toReal ≥
          1 - (n : ℝ) ^ (-(c : ℝ)) := by
  refine ⟨4 * coverAlpha c, by unfold coverAlpha; positivity, ?_⟩
  intro V _ _ G _ hn id κ W hκ n κ'
  have hsub : coverGoodEvent G id κ' W c ⊆
      { coins | ∀ v : V,
          (coverVertexDegree G id κ' W coins v : ℝ) ≤
            4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n } :=
    fun _ hgood v ↦ coverVertexDegree_le_of_goodEvent G id hκ hn hgood v
  have hcompl :
      { coins | ∀ v : V,
          (coverVertexDegree G id κ' W coins v : ℝ) ≤
            4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n }ᶜ ⊆
      (coverGoodEvent G id κ' W c)ᶜ :=
    Set.compl_subset_compl.mpr hsub
  have hfail :
      ((coverCoinsPMF V κ' c).toOuterMeasure
        { coins | ∀ v : V,
            (coverVertexDegree G id κ' W coins v : ℝ) ≤
              4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n }ᶜ).toReal ≤
        (n : ℝ) ^ (-(c : ℝ)) :=
    (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hcompl)).trans
        (cover_whp_goodEvent G id hn (coverPhases_le_n κ n))
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (coverCoinsPMF V κ' c)
    { coins | ∀ v : V,
        (coverVertexDegree G id κ' W coins v : ℝ) ≤
          4 * coverAlpha c * (κ : ℝ) * (n : ℝ) ^ (1 / (κ : ℝ)) * Real.log n }
  linarith

end Sparsity

end Papers.arxiv_2411_07011
