module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.Preliminaries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Concentrated Operators and Commutator Decomposition

This module formalizes the concentrated-operator foundations of Appendix D in `arXiv:2404.02966`:
exponentially decaying lattice sums, concentrated operators `C_i(c, κ)`
(`def:concentrated-operator`), their norm bound `‖O‖ ≤ c (1 + κ)`, convexity and compactness, and
the sharp commutator decomposition `lem_comm_decomposition` (`lem:comm-decomposition`).

## Main definitions

* `Papers.arxiv_2404_02966.IsConcentrated`: exponentially concentrated operators
  `C_i(c, κ)` centered at site `i` (Appendix D, `def:concentrated-operator`).

## Main results

* `summable_exp_neg_div`, `tsum_exp_neg_div_le`, `sum_lattice_exp_neg_dist_le`: geometric and
  two-sided 1D lattice exponential sum bounds.
* `IsConcentrated.norm_le`: `‖O‖ ≤ c * (1 + κ)` for `O ∈ C_i(c, κ)` (main.tex:L766).
* `isCompact_isConcentrated`: compactness of `C_i(c, κ)` via Tychonoff's theorem.
* `lem_comm_decomposition`: commutator decomposition of two concentrated operators
  (Appendix D, `lem:comm-decomposition`, sharp two-commutator identity).
-/

public section

noncomputable section

open Complex Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section ExponentialSums

/-- Geometric series summability for exponential decay `r ↦ exp (-r / κ)`. -/
lemma summable_exp_neg_div {κ : ℝ} (hκ : 0 < κ) :
    Summable (fun r : ℕ => Real.exp (-(r : ℝ) / κ)) := by
  have hfun : (fun r : ℕ => Real.exp (-(r : ℝ) / κ)) = fun r : ℕ => (Real.exp (-1 / κ)) ^ r := by
    funext r
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hfun]
  refine summable_geometric_of_lt_one (Real.exp_pos _).le ?_
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) hκ

/-- Exact upper bound `∑' r : ℕ, exp (-r / κ) ≤ 1 + κ` for `κ > 0`. -/
lemma tsum_exp_neg_div_le {κ : ℝ} (hκ : 0 < κ) :
    (∑' r : ℕ, Real.exp (-(r : ℝ) / κ)) ≤ 1 + κ := by
  have hfun : (fun r : ℕ => Real.exp (-(r : ℝ) / κ)) = fun r : ℕ => (Real.exp (-1 / κ)) ^ r := by
    funext r
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hfun, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hκ))]
  have hpos : 0 < 1 - Real.exp (-1 / κ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hκ))
  rw [inv_le_iff_one_le_mul₀' hpos]
  have hexp : 1 / κ + 1 ≤ Real.exp (1 / κ) := Real.add_one_le_exp (1 / κ)
  have hinv : Real.exp (-1 / κ) = (Real.exp (1 / κ))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have h1 : (1 + κ) * Real.exp (-1 / κ) ≤ κ := by
    rw [hinv, mul_inv_le_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hexp hκ.le
    have hsimp : κ * (1 / κ + 1) = 1 + κ := by field_simp [hκ.ne']
    linarith
  linarith

/-- Tail bound `∑_{d=1}^{M} exp (-d / κ) ≤ κ` for `κ > 0`. -/
private lemma sum_Ico_exp_neg_div_le {κ : ℝ} (hκ : 0 < κ) (M : ℕ) :
    ∑ d ∈ Finset.Ico 1 (M + 1), Real.exp (-(d : ℝ) / κ) ≤ κ := by
  have htsum : ∑ d ∈ Finset.Ico 1 (M + 1), Real.exp (-(d : ℝ) / κ) ≤
      ∑' d : ℕ, Real.exp (-((d + 1 : ℕ) : ℝ) / κ) := by
    have hshift : ∑ d ∈ Finset.Ico 1 (M + 1), Real.exp (-(d : ℝ) / κ) =
        ∑ d ∈ Finset.range M, Real.exp (-((d + 1 : ℕ) : ℝ) / κ) := by
      refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_Ico] at hd; rw [Finset.mem_range]; omega
      · intro d₁ hd₁ d₂ hd₂ h; rw [Finset.mem_Ico] at hd₁ hd₂; omega
      · intro d hd; rw [Finset.mem_range] at hd
        exact ⟨d + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro d hd; rw [Finset.mem_Ico] at hd
        have : d - 1 + 1 = d := by omega
        rw [this]
    rw [hshift]
    have hsum : Summable (fun d : ℕ => Real.exp (-((d + 1 : ℕ) : ℝ) / κ)) := by
      have hEq : (fun d : ℕ => Real.exp (-((d + 1 : ℕ) : ℝ) / κ)) =
          fun d : ℕ => Real.exp (-1 / κ) * Real.exp (-(d : ℝ) / κ) := by
        funext d
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hEq]
      exact (summable_exp_neg_div hκ).mul_left _
    exact hsum.sum_le_tsum (Finset.range M) (fun _ _ => (Real.exp_pos _).le)
  have hgeom : (∑' d : ℕ, Real.exp (-((d + 1 : ℕ) : ℝ) / κ)) ≤ κ := by
    have hEq : (fun d : ℕ => Real.exp (-((d + 1 : ℕ) : ℝ) / κ)) =
        fun d : ℕ => Real.exp (-1 / κ) * Real.exp (-(d : ℝ) / κ) := by
      funext d
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hEq, tsum_mul_left]
    have hfun : (fun r : ℕ => Real.exp (-(r : ℝ) / κ)) = fun r : ℕ => (Real.exp (-1 / κ)) ^ r := by
      funext r; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hfun, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hκ))]
    have hpos : 0 < 1 - Real.exp (-1 / κ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hκ))
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    have hexp : 1 / κ + 1 ≤ Real.exp (1 / κ) := Real.add_one_le_exp (1 / κ)
    have hinv : Real.exp (-1 / κ) = (Real.exp (1 / κ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have h1 : (1 + κ) * Real.exp (-1 / κ) ≤ κ := by
      rw [hinv, mul_inv_le_iff₀ (Real.exp_pos _)]
      have hmul := mul_le_mul_of_nonneg_left hexp hκ.le
      have hsimp : κ * (1 / κ + 1) = 1 + κ := by field_simp [hκ.ne']
      linarith
    linarith
  exact htsum.trans hgeom

/-- Two-sided 1D lattice exponential sum bound:
`∑ j ∈ Lattice n, exp (-dist i j / κ) ≤ 1 + 2 κ` for `κ > 0`. -/
lemma sum_lattice_exp_neg_dist_le (n i : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∑ j ∈ Lattice n, Real.exp (-(Nat.dist i j : ℝ) / κ) ≤ 1 + 2 * κ := by
  let M : ℕ := ((Lattice n).image (fun j => Nat.dist i j)).sup id
  have hfiber : ∑ j ∈ Lattice n, Real.exp (-(Nat.dist i j : ℝ) / κ) =
      ∑ d ∈ Finset.range (M + 1),
        ∑ j ∈ (Lattice n).filter (fun j => Nat.dist i j = d),
          Real.exp (-(d : ℝ) / κ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Lattice n) (t := Finset.range (M + 1))
      (g := fun j => Nat.dist i j)]
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    · intro j hj
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hj))
  rw [hfiber]
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : ∑ _j ∈ (Lattice n).filter (fun j => Nat.dist i j = 0),
      Real.exp (-((0 : ℕ) : ℝ) / κ) ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    have hsub : (Lattice n).filter (fun j => Nat.dist i j = 0) ⊆ {i} := by
      intro j hj
      rw [Finset.mem_singleton]
      have hd := (Finset.mem_filter.mp hj).2
      rw [Nat.dist] at hd
      omega
    have hcard : ((Lattice n).filter (fun j => Nat.dist i j = 0)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hcard
  have hpos : ∑ d ∈ Finset.Ico 1 (M + 1),
      ∑ _j ∈ (Lattice n).filter (fun j => Nat.dist i j = d),
        Real.exp (-(d : ℝ) / κ) ≤ 2 * κ := by
    calc ∑ d ∈ Finset.Ico 1 (M + 1),
          ∑ _j ∈ (Lattice n).filter (fun j => Nat.dist i j = d),
            Real.exp (-(d : ℝ) / κ)
        = ∑ d ∈ Finset.Ico 1 (M + 1),
            (((Lattice n).filter (fun j => Nat.dist i j = d)).card : ℝ) *
              Real.exp (-(d : ℝ) / κ) := by
          refine Finset.sum_congr rfl fun d _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Finset.Ico 1 (M + 1), 2 * Real.exp (-(d : ℝ) / κ) := by
          refine Finset.sum_le_sum fun d _ =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_dist_eq_le_two n i d)
              (Real.exp_pos _).le
      _ = 2 * ∑ d ∈ Finset.Ico 1 (M + 1), Real.exp (-(d : ℝ) / κ) := by rw [← Finset.mul_sum]
      _ ≤ 2 * κ := mul_le_mul_of_nonneg_left (sum_Ico_exp_neg_div_le hκ M) (by norm_num)
  linarith

end ExponentialSums

section ConcentratedOperators

/-- Continuity of a finite sum of continuous functions into a topological additive monoid. -/
lemma continuous_finset_sum_poly {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- An operator `O : QubitOp n` is *concentrated* at site `i` with parameters `(c, κ)`
(Appendix D, `def:concentrated-operator`) if `O = ∑_{r=0}^∞ O_{i,r}` with each `O_{i,r}`
supported on `ball n i r` and satisfying `‖O_{i,r}‖ ≤ c * exp (-r / κ)`. -/
def IsConcentrated (n i : ℕ) (c κ : ℝ) (O : QubitOp n) : Prop :=
  ∃ f : ℕ → QubitOp n,
    HasSum f O ∧
    ∀ r : ℕ, SupportedOn n (ball n i r) (f r) ∧ ‖f r‖ ≤ c * Real.exp (-(r : ℝ) / κ)

/-- Unfolding characterization of `IsConcentrated`. -/
lemma isConcentrated_iff {n i : ℕ} {c κ : ℝ} {O : QubitOp n} :
    IsConcentrated n i c κ O ↔
      ∃ f : ℕ → QubitOp n,
        HasSum f O ∧
        ∀ r : ℕ, SupportedOn n (ball n i r) (f r) ∧ ‖f r‖ ≤ c * Real.exp (-(r : ℝ) / κ) :=
  Iff.rfl

/-- Norm bound for concentrated operators: if `O ∈ C_i(c, κ)` with `0 ≤ c` and `0 < κ`,
then `‖O‖ ≤ c * (1 + κ)` (Appendix D, line 766). -/
lemma IsConcentrated.norm_le {n i : ℕ} {c κ : ℝ} {O : QubitOp n}
    (hc : 0 ≤ c) (hκ : 0 < κ) (hO : IsConcentrated n i c κ O) :
    ‖O‖ ≤ c * (1 + κ) := by
  rcases hO with ⟨f, hsum, hf⟩
  have hmaj : Summable (fun r : ℕ => c * Real.exp (-(r : ℝ) / κ)) :=
    (summable_exp_neg_div hκ).mul_left c
  have hnorm_sum : Summable (fun r : ℕ => ‖f r‖) :=
    Summable.of_nonneg_of_le (fun r => norm_nonneg _) (fun r => (hf r).2) hmaj
  calc ‖O‖ = ‖∑' r : ℕ, f r‖ := by rw [hsum.tsum_eq]
    _ ≤ ∑' r : ℕ, ‖f r‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' r : ℕ, c * Real.exp (-(r : ℝ) / κ) := hnorm_sum.tsum_le_tsum (fun r => (hf r).2) hmaj
    _ = c * ∑' r : ℕ, Real.exp (-(r : ℝ) / κ) := tsum_mul_left
    _ ≤ c * (1 + κ) := mul_le_mul_of_nonneg_left (tsum_exp_neg_div_le hκ) hc

/-- The zero operator is concentrated at any site `i` for `0 ≤ c`. -/
lemma isConcentrated_zero {n i : ℕ} {c κ : ℝ} (hc : 0 ≤ c) :
    IsConcentrated n i c κ (0 : QubitOp n) :=
  ⟨fun _ => 0, hasSum_zero, fun r =>
    ⟨supportedOn_zero (ball_subset_lattice n i r), by
      rw [norm_zero]; exact mul_nonneg hc (Real.exp_pos _).le⟩⟩

/-- The identity operator is concentrated at any site `i` for `1 ≤ c`. -/
lemma isConcentrated_one {n i : ℕ} {c κ : ℝ} (hc : 1 ≤ c) :
    IsConcentrated n i c κ (1 : QubitOp n) := by
  refine ⟨fun r => if r = 0 then 1 else 0, hasSum_ite_eq 0 (1 : QubitOp n), fun r => ?_⟩
  by_cases hr : r = 0
  · subst hr
    simp only [↓reduceIte, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact ⟨supportedOn_one (ball_subset_lattice n i 0), by simpa using hc⟩
  · simp only [hr, ↓reduceIte]
    exact ⟨supportedOn_zero (ball_subset_lattice n i r), by
      rw [norm_zero]; exact mul_nonneg (by linarith) (Real.exp_pos _).le⟩

/-- Monotonicity of `IsConcentrated` in `(c, κ)` (Appendix D, line 767). -/
lemma IsConcentrated.mono {n i : ℕ} {c c' κ κ' : ℝ} {O : QubitOp n}
    (hc : 0 ≤ c) (hcc' : c ≤ c') (hκ : 0 < κ) (hκκ' : κ ≤ κ')
    (hO : IsConcentrated n i c κ O) : IsConcentrated n i c' κ' O := by
  rcases hO with ⟨f, hsum, hf⟩
  refine ⟨f, hsum, fun r => ⟨(hf r).1, (hf r).2.trans ?_⟩⟩
  have hexp : Real.exp (-(r : ℝ) / κ) ≤ Real.exp (-(r : ℝ) / κ') := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg r) hκ hκκ'
  exact mul_le_mul hcc' hexp (Real.exp_pos _).le (hc.trans hcc')

/-- Real scalar multiplication on concentrated operators. -/
lemma IsConcentrated.smul_real {n i : ℕ} {c κ : ℝ} {O : QubitOp n} (a : ℝ)
    (hO : IsConcentrated n i c κ O) : IsConcentrated n i (|a| * c) κ (a • O) := by
  rcases hO with ⟨f, hsum, hf⟩
  refine ⟨fun r => a • f r, hsum.const_smul a, fun r =>
    ⟨(hf r).1.smul_real a, ?_⟩⟩
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf r).2 (abs_nonneg a)

/-- Complex scalar multiplication on concentrated operators. -/
lemma IsConcentrated.smul_complex {n i : ℕ} {c κ : ℝ} {O : QubitOp n} (a : ℂ)
    (hO : IsConcentrated n i c κ O) : IsConcentrated n i (‖a‖ * c) κ (a • O) := by
  rcases hO with ⟨f, hsum, hf⟩
  refine ⟨fun r => a • f r, hsum.const_smul a, fun r =>
    ⟨(hf r).1.smul a, ?_⟩⟩
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf r).2 (norm_nonneg a)

/-- Negation preserves `IsConcentrated`. -/
lemma IsConcentrated.neg {n i : ℕ} {c κ : ℝ} {O : QubitOp n}
    (hO : IsConcentrated n i c κ O) : IsConcentrated n i c κ (-O) := by
  rcases hO with ⟨f, hsum, hf⟩
  exact ⟨fun r => -f r, hsum.neg, fun r => ⟨(hf r).1.neg, by rw [norm_neg]; exact (hf r).2⟩⟩

/-- Conjugate transpose preserves `IsConcentrated`. -/
lemma IsConcentrated.conjTranspose {n i : ℕ} {c κ : ℝ} {O : QubitOp n}
    (hO : IsConcentrated n i c κ O) : IsConcentrated n i c κ Oᴴ := by
  rcases hO with ⟨f, hsum, hf⟩
  refine ⟨fun r => (f r)ᴴ, ?_, fun r =>
    ⟨(hf r).1.conjTranspose, by
      change ‖star (f r)‖ ≤ _
      rw [norm_star]; exact (hf r).2⟩⟩
  exact hsum.map (starAddEquiv : QubitOp n ≃+ QubitOp n) continuous_star

/-- An operator supported on `ball n i r₀` with norm `≤ M` belongs to
`C_i(M * exp (r₀ / κ), κ)`. -/
lemma isConcentrated_of_supportedOn_ball {n i r₀ : ℕ} {M κ : ℝ} {O : QubitOp n}
    (hM : 0 ≤ M) (hsupp : SupportedOn n (ball n i r₀) O) (hnorm : ‖O‖ ≤ M) :
    IsConcentrated n i (M * Real.exp ((r₀ : ℝ) / κ)) κ O := by
  refine ⟨fun r => if r = r₀ then O else 0, hasSum_ite_eq r₀ O, fun r => ?_⟩
  by_cases hr : r = r₀
  · subst hr
    simp only [↓reduceIte]
    refine ⟨hsupp, ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    have h0 : (r : ℝ) / κ + -(r : ℝ) / κ = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
    exact hnorm
  · simp only [hr, ↓reduceIte]
    exact ⟨supportedOn_zero (ball_subset_lattice n i r), by
      rw [norm_zero]; positivity⟩

/-- Convexity of the set of concentrated operators `C_i(c, κ)`. -/
lemma convex_isConcentrated (n i : ℕ) (c κ : ℝ) :
    Convex ℝ {O : QubitOp n | IsConcentrated n i c κ O} := by
  intro O₁ h₁ O₂ h₂ a b ha hb hab
  rcases h₁ with ⟨f₁, hsum₁, hf₁⟩
  rcases h₂ with ⟨f₂, hsum₂, hf₂⟩
  refine ⟨fun r => a • f₁ r + b • f₂ r, (hsum₁.const_smul a).add (hsum₂.const_smul b), fun r => ?_⟩
  refine ⟨((hf₁ r).1.smul_real a).add ((hf₂ r).1.smul_real b), ?_⟩
  calc ‖a • f₁ r + b • f₂ r‖
      ≤ ‖a • f₁ r‖ + ‖b • f₂ r‖ := norm_add_le _ _
    _ = a * ‖f₁ r‖ + b * ‖f₂ r‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (c * Real.exp (-(r : ℝ) / κ)) + b * (c * Real.exp (-(r : ℝ) / κ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf₁ r).2 ha) (mul_le_mul_of_nonneg_left (hf₂ r).2 hb)
    _ = (a + b) * (c * Real.exp (-(r : ℝ) / κ)) := by ring
    _ = c * Real.exp (-(r : ℝ) / κ) := by rw [hab, one_mul]

/-- Compactness of the set of concentrated operators `C_i(c, κ)` for `0 ≤ c` and `0 < κ`. -/
lemma isCompact_isConcentrated (n i : ℕ) {c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 < κ) :
    IsCompact {O : QubitOp n | IsConcentrated n i c κ O} := by
  let u : ℕ → ℝ := fun r => c * Real.exp (-(r : ℝ) / κ)
  have hu_sum : Summable u := (summable_exp_neg_div hκ).mul_left c
  let K : ℕ → Set (QubitOp n) := fun r =>
    {A : QubitOp n | SupportedOn n (ball n i r) A ∧ ‖A‖ ≤ u r}
  have hK_compact : ∀ r, IsCompact (K r) := fun r => by
    have hcl : IsClosed (K r) :=
      (isClosed_supportedOn n (ball n i r)).inter (isClosed_le continuous_norm continuous_const)
    have hsub : K r ⊆ Metric.closedBall 0 (u r) := fun A hA => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hA.2
    exact (isCompact_closedBall (0 : QubitOp n) (u r)).of_isClosed_subset hcl hsub
  let P : Set (ℕ → QubitOp n) := Set.univ.pi K
  have hP_compact : IsCompact P := isCompact_univ_pi hK_compact
  let eval : (ℕ → QubitOp n) → QubitOp n := fun f => ∑' r, f r
  have heval_cont : ContinuousOn eval P := by
    rw [continuousOn_iff]
    intro f hf U hU hfe
    rcases Metric.isOpen_iff.mp hU (eval f) hfe with ⟨ε, hε, hball⟩
    have htail : Tendsto (fun N => ∑ r ∈ Finset.range N, u r) atTop (𝓝 (∑' r, u r)) :=
      hu_sum.hasSum.tendsto_sum_nat
    rcases Metric.tendsto_atTop.mp htail (ε / 3) (by linarith) with ⟨N, hN⟩
    have htail_le : (∑' r, u (r + N)) < ε / 3 := by
      have hdist := hN N le_rfl
      rw [Real.dist_eq] at hdist
      have hsplit := hu_sum.sum_add_tsum_nat_add N
      have hnn : 0 ≤ ∑' r, u (r + N) := tsum_nonneg fun r => mul_nonneg hc (Real.exp_pos _).le
      have hsub : (∑ r ∈ Finset.range N, u r) - (∑' r, u r) = -(∑' r, u (r + N)) := by linarith
      rw [hsub, abs_neg, abs_of_nonneg hnn] at hdist
      exact hdist
    let S : (ℕ → QubitOp n) → QubitOp n := fun g => ∑ r ∈ Finset.range N, g r
    have hS_cont : Continuous S := continuous_finset_sum_poly _ fun r _ => continuous_apply r
    let V : Set (ℕ → QubitOp n) := S ⁻¹' Metric.ball (S f) (ε / 3)
    have hV_open : IsOpen V := Metric.isOpen_ball.preimage hS_cont
    have hfV : f ∈ V := Metric.mem_ball_self (by linarith)
    refine ⟨V, hV_open, hfV, fun g ⟨hgV, hgP⟩ => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have htail_bound : ∀ h ∈ P, ‖eval h - S h‖ ≤ ∑' r, u (r + N) := by
      intro h hh
      have hsum_norm : Summable (fun r => ‖h r‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun r => (hh r (Set.mem_univ r)).2) hu_sum
      have hsum_h : Summable h := hsum_norm.of_norm
      have hsub : eval h - S h = ∑' r, h (r + N) := by
        dsimp only [eval, S]
        rw [← hsum_h.sum_add_tsum_nat_add N, add_sub_cancel_left]
      rw [hsub]
      have hshift_norm : Summable (fun r => ‖h (r + N)‖) :=
        (summable_nat_add_iff N).mpr hsum_norm
      have hshift_u : Summable (fun r => u (r + N)) :=
        (summable_nat_add_iff N).mpr hu_sum
      calc ‖∑' r, h (r + N)‖
          ≤ ∑' r, ‖h (r + N)‖ := norm_tsum_le_tsum_norm hshift_norm
        _ ≤ ∑' r, u (r + N) :=
            hshift_norm.tsum_le_tsum (fun r => (hh (r + N) (Set.mem_univ _)).2) hshift_u
    have hSg : ‖S g - S f‖ < ε / 3 := by
      simpa [V, Metric.mem_ball, dist_eq_norm] using hgV
    have h1 := htail_bound g hgP
    have h2 := htail_bound f hf
    have htri : eval g - eval f = (eval g - S g) + (S g - S f) - (eval f - S f) := by abel
    rw [htri]
    calc ‖(eval g - S g) + (S g - S f) - (eval f - S f)‖
        ≤ ‖(eval g - S g) + (S g - S f)‖ + ‖eval f - S f‖ := norm_sub_le _ _
      _ ≤ (‖eval g - S g‖ + ‖S g - S f‖) + ‖eval f - S f‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have himage : eval '' P = {O : QubitOp n | IsConcentrated n i c κ O} := by
    ext O
    simp only [Set.mem_image, Set.mem_ofPred_eq, IsConcentrated]
    constructor
    · rintro ⟨f, hfP, rfl⟩
      have hnorm_sum : Summable (fun r => ‖f r‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun r => (hfP r (Set.mem_univ r)).2) hu_sum
      exact ⟨f, hnorm_sum.of_norm.hasSum, fun r => hfP r (Set.mem_univ r)⟩
    · rintro ⟨f, hsum, hf⟩
      exact ⟨f, fun r _ => hf r, hsum.tsum_eq⟩
  rw [← himage]
  exact hP_compact.image_of_continuousOn heval_cont

/-- Commutator decomposition of two concentrated operators (Appendix D, `lem:comm-decomposition`,
refined via the sharp two-commutator identity so non-commuting factor orderings `Â B̂` and `B̂ Â`
are both explicit and the total `ℓ¹` coefficient weight is `≤ 2 exp (-d_{ij} / (4κ))`). -/
theorem lem_comm_decomposition {n i j : ℕ} {c κ : ℝ} {A B : QubitOp n}
    (hc : 0 ≤ c) (hκ : 0 < κ)
    (hA : IsConcentrated n i c κ A) (hB : IsConcentrated n j c κ B) :
    ∃ (a : Fin 2 → ℝ) (Ah Bh : Fin 2 → QubitOp n),
      ⁅A, B⁆ = ∑ ℓ : Fin 2, a ℓ • (Ah ℓ * Bh ℓ - Bh ℓ * Ah ℓ) ∧
      (∀ ℓ : Fin 2, IsConcentrated n i c (2 * κ) (Ah ℓ)) ∧
      (∀ ℓ : Fin 2, IsConcentrated n j c (2 * κ) (Bh ℓ)) ∧
      (∑ ℓ : Fin 2, 2 * |a ℓ|) ≤ 2 * Real.exp (-(Nat.dist i j : ℝ) / (4 * κ)) := by
  rcases hA with ⟨f, hsumA, hf⟩
  rcases hB with ⟨g, hsumB, hg⟩
  let d : ℕ := Nat.dist i j
  let m : ℕ := (d + 1) / 2
  have hmaj : Summable (fun r : ℕ => c * Real.exp (-(r : ℝ) / κ)) :=
    (summable_exp_neg_div hκ).mul_left c
  have hsplit_sum : ∀ {h : ℕ → QubitOp n} {O : QubitOp n}, HasSum h O →
      (∀ r, ‖h r‖ ≤ c * Real.exp (-(r : ℝ) / κ)) →
      O = (∑ r ∈ Finset.range m, h r) + ∑' r : ℕ, if m ≤ r then h r else 0 := by
    intro h O hsum hh
    have hlt : HasSum (fun r => if r < m then h r else 0) (∑ r ∈ Finset.range m, h r) := by
      have h0 : HasSum (fun r => if r < m then h r else 0)
          (∑ r ∈ Finset.range m, if r < m then h r else 0) :=
        hasSum_sum_of_ne_finset_zero fun r hr => by
          rw [Finset.mem_range] at hr; simp [hr]
      have hEq : (∑ r ∈ Finset.range m, if r < m then h r else 0) = ∑ r ∈ Finset.range m, h r :=
        Finset.sum_congr rfl fun r hr => by rw [Finset.mem_range] at hr; simp [hr]
      rwa [hEq] at h0
    have hge_sum : Summable (fun r : ℕ => if m ≤ r then h r else 0) :=
      Summable.of_norm_bounded hmaj fun r => by
        split_ifs
        · exact hh r
        · rw [norm_zero]; exact mul_nonneg hc (Real.exp_pos _).le
    have hadd : HasSum h ((∑ r ∈ Finset.range m, h r) + ∑' r : ℕ, if m ≤ r then h r else 0) := by
      convert hlt.add hge_sum.hasSum using 1
      funext r
      by_cases hr : r < m
      · have hnot : ¬ m ≤ r := by omega
        simp [hr, hnot]
      · have hge : m ≤ r := by omega
        simp [hr, hge]
    exact hsum.unique hadd
  let A_lt : QubitOp n := ∑ r ∈ Finset.range m, f r
  let A_ge : QubitOp n := ∑' r : ℕ, if m ≤ r then f r else 0
  let B_lt : QubitOp n := ∑ r ∈ Finset.range m, g r
  let B_ge : QubitOp n := ∑' r : ℕ, if m ≤ r then g r else 0
  have hA_split : A = A_lt + A_ge := hsplit_sum hsumA fun r => (hf r).2
  have hB_split : B = B_lt + B_ge := hsplit_sum hsumB fun r => (hg r).2
  -- Disjointness: `[A_<, B_<] = 0`
  have hcomm_lt : ⁅A_lt, B_lt⁆ = 0 := by
    dsimp only [A_lt, B_lt]
    rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r₁ hr₁ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r₂ hr₂ => ?_
    rw [Finset.mem_range] at hr₁ hr₂
    have hlt_dist : r₁ + r₂ < Nat.dist i j := by omega
    have hdisj := disjoint_ball_of_lt_dist (n := n) hlt_dist
    have := lie_eq_zero_of_supportedOn_disjoint hdisj (hf r₁).1 (hg r₂).1
    rwa [Ring.lie_def] at this
  have hAB_comm : A_lt * B_lt = B_lt * A_lt :=
    sub_eq_zero.mp (by rwa [Ring.lie_def] at hcomm_lt)
  let lam : ℝ := Real.exp (-(m : ℝ) / (2 * κ))
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hlam_le_one : lam ≤ 1 := by
    dsimp only [lam]
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) (by positivity))
  have hlam_le_exp : lam ≤ Real.exp (-(d : ℝ) / (4 * κ)) := by
    dsimp only [lam]
    apply Real.exp_le_exp.mpr
    have hdm : (d : ℝ) / 2 ≤ (m : ℝ) := by
      have hnat : d ≤ 2 * m := by omega
      have hreal : (d : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
      linarith
    rw [neg_div, neg_div, neg_le_neg_iff]
    have h4 : (d : ℝ) / (4 * κ) = ((d : ℝ) / 2) / (2 * κ) := by ring
    rw [h4]
    exact div_le_div_of_nonneg_right hdm (by positivity)
  let At_ge : QubitOp n := lam⁻¹ • A_ge
  let Bt_ge : QubitOp n := lam⁻¹ • B_ge
  have hA_ge_eq : A_ge = lam • At_ge := by
    dsimp only [At_ge]; rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
  have hB_ge_eq : B_ge = lam • Bt_ge := by
    dsimp only [Bt_ge]; rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
  -- Helper proving `A_< + sgn • Ã_≥ ∈ C_i(c, 2κ)` for `|sgn| = 1`
  have hconc_comb : ∀ {site : ℕ} {h : ℕ → QubitOp n}
      (hh : ∀ r, SupportedOn n (ball n site r) (h r) ∧ ‖h r‖ ≤ c * Real.exp (-(r : ℝ) / κ))
      (sgn : ℝ), |sgn| = 1 →
      IsConcentrated n site c (2 * κ)
        ((∑ r ∈ Finset.range m, h r) + sgn • (lam⁻¹ • ∑' r : ℕ, if m ≤ r then h r else 0)) := by
    intro site h hh sgn hsgn
    let term : ℕ → QubitOp n := fun r => if r < m then h r else (sgn * lam⁻¹) • h r
    have hsum_tail : Summable (fun r : ℕ => if m ≤ r then h r else 0) :=
      Summable.of_norm_bounded hmaj fun r => by
        split_ifs
        · exact (hh r).2
        · rw [norm_zero]; exact mul_nonneg hc (Real.exp_pos _).le
    have hsum_lt : HasSum (fun r => if r < m then h r else 0) (∑ r ∈ Finset.range m, h r) := by
      have h0 : HasSum (fun r => if r < m then h r else 0)
          (∑ r ∈ Finset.range m, if r < m then h r else 0) :=
        hasSum_sum_of_ne_finset_zero fun r hr => by
          rw [Finset.mem_range] at hr; simp [hr]
      have hEq : (∑ r ∈ Finset.range m, if r < m then h r else 0) = ∑ r ∈ Finset.range m, h r :=
        Finset.sum_congr rfl fun r hr => by rw [Finset.mem_range] at hr; simp [hr]
      rwa [hEq] at h0
    have hsum_term : HasSum term
        ((∑ r ∈ Finset.range m, h r) + sgn • (lam⁻¹ • ∑' r : ℕ, if m ≤ r then h r else 0)) := by
      have h2 := (hsum_tail.hasSum.const_smul lam⁻¹).const_smul sgn
      have hadd := hsum_lt.add h2
      convert hadd using 1
      funext r
      dsimp only [term]
      by_cases hr : r < m
      · have hnot : ¬ m ≤ r := by omega
        simp [hr, hnot]
      · have hge : m ≤ r := by omega
        simp [hr, hge, smul_smul]
    refine ⟨term, hsum_term, fun r => ?_⟩
    dsimp only [term]
    by_cases hr : r < m
    · simp only [hr, ↓reduceIte]
      refine ⟨(hh r).1, (hh r).2.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hc
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg r) hκ (by linarith)
    · simp only [hr, ↓reduceIte]
      have hmr : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show m ≤ r by omega)
      refine ⟨(hh r).1.smul_real _, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
      calc lam⁻¹ * ‖h r‖
          ≤ lam⁻¹ * (c * Real.exp (-(r : ℝ) / κ)) :=
            mul_le_mul_of_nonneg_left (hh r).2 (inv_pos.mpr hlam_pos).le
        _ = c * (Real.exp ((m : ℝ) / (2 * κ)) * Real.exp (-(r : ℝ) / κ)) := by
            dsimp only [lam]; rw [← Real.exp_neg, neg_div, neg_neg]; ring
        _ = c * Real.exp ((m : ℝ) / (2 * κ) + -(r : ℝ) / κ) := by rw [Real.exp_add]
        _ ≤ c * Real.exp (-(r : ℝ) / (2 * κ)) := by
            apply mul_le_mul_of_nonneg_left _ hc
            apply Real.exp_le_exp.mpr
            have hdiv : (m : ℝ) / (2 * κ) ≤ (r : ℝ) / (2 * κ) :=
              div_le_div_of_nonneg_right hmr (by positivity)
            have hEq : (r : ℝ) / (2 * κ) + -(r : ℝ) / κ = -(r : ℝ) / (2 * κ) := by
              field_simp [hκ.ne']; ring
            linarith
  let p : ℝ := (1 + lam) / 2
  let q : ℝ := (1 - lam) / 2
  have hp_nn : 0 ≤ p := by dsimp only [p]; linarith
  have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
  let a : Fin 2 → ℝ := ![lam * p, -(lam * q)]
  let Ah : Fin 2 → QubitOp n := ![A_lt + At_ge, A_lt - At_ge]
  let Bh : Fin 2 → QubitOp n := ![B_lt + Bt_ge, B_lt - Bt_ge]
  refine ⟨a, Ah, Bh, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, a, Ah, Bh, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (A_lt + At_ge) * (B_lt + Bt_ge) - (B_lt + Bt_ge) * (A_lt + At_ge) =
        ⁅A_lt, Bt_ge⁆ + ⁅At_ge, B_lt⁆ + ⁅At_ge, Bt_ge⁆ := by
      simp only [Ring.lie_def, mul_add, add_mul, hAB_comm]; abel
    have h2 : (A_lt - At_ge) * (B_lt - Bt_ge) - (B_lt - Bt_ge) * (A_lt - At_ge) =
        -⁅A_lt, Bt_ge⁆ - ⁅At_ge, B_lt⁆ + ⁅At_ge, Bt_ge⁆ := by
      simp only [Ring.lie_def, mul_sub, sub_mul, hAB_comm]; abel
    have hAB : ⁅A, B⁆ =
        lam • ⁅A_lt, Bt_ge⁆ + lam • ⁅At_ge, B_lt⁆ + (lam * lam) • ⁅At_ge, Bt_ge⁆ := by
      rw [hA_split, hB_split, hA_ge_eq, hB_ge_eq]
      simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_sub, smul_smul, hAB_comm]
      abel
    have hpq1 : lam * p + lam * q = lam := by dsimp only [p, q]; ring
    have hpq2 : lam * p - lam * q = lam * lam := by dsimp only [p, q]; ring
    have h12 : (lam * p) • (⁅A_lt, Bt_ge⁆ + ⁅At_ge, B_lt⁆ + ⁅At_ge, Bt_ge⁆) +
        (-(lam * q)) • (-⁅A_lt, Bt_ge⁆ - ⁅At_ge, B_lt⁆ + ⁅At_ge, Bt_ge⁆) =
        (lam * p + lam * q) • ⁅A_lt, Bt_ge⁆ + (lam * p + lam * q) • ⁅At_ge, B_lt⁆ +
        (lam * p - lam * q) • ⁅At_ge, Bt_ge⁆ := by
      simp only [add_smul, sub_smul, smul_add, smul_sub, smul_neg, neg_smul]
      abel
    rw [h1, h2, hAB, h12, hpq1, hpq2]
  · intro ℓ
    fin_cases ℓ
    · simpa [Ah, At_ge] using hconc_comb hf 1 (by norm_num)
    · simpa [Ah, At_ge, sub_eq_add_neg] using hconc_comb hf (-1) (by norm_num)
  · intro ℓ
    fin_cases ℓ
    · simpa [Bh, Bt_ge] using hconc_comb hg 1 (by norm_num)
    · simpa [Bh, Bt_ge, sub_eq_add_neg] using hconc_comb hg (-1) (by norm_num)
  · simp only [Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_neg, abs_of_nonneg (mul_nonneg hlam_pos.le hp_nn),
      abs_of_nonneg (mul_nonneg hlam_pos.le hq_nn)]
    have hsum_val : 2 * (lam * p) + 2 * (lam * q) = 2 * lam := by dsimp only [p, q]; ring
    rw [hsum_val]
    exact mul_le_mul_of_nonneg_left hlam_le_exp (by norm_num)

end ConcentratedOperators

end Papers.arxiv_2404_02966
