module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Young-San Lin, Maoyuan
   Song, "A Simple Learning-Augmented Algorithm for Online Packing with Concave Objectives",
   arXiv:2406.03574 (v1), https://arxiv.org/abs/2406.03574. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03574.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Switching Algorithm for Learning-Augmented Online Concave Packing

This module formalizes Algorithm 1, Theorem 2, Remark 3 (time-varying thresholds and convex
weights), the Section 4 post-scaling feasibility analysis, and horizon-agnostic online causality
for Grigorescu, Lin, and Song (`arXiv:2406.03574v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.03574».prefixLoad`,
  `Papers.«arxiv-2406.03574».PackingProblem.IsPrefixFeasible`,
  `Papers.«arxiv-2406.03574».PackingProblem.switchingSol`,
  `Papers.«arxiv-2406.03574».PackingProblem.trimmedAdvice`: Algorithm 1 and its trimmed advice.
* `Papers.«arxiv-2406.03574».PackingProblem.switchingSol_horizon_eq_of_prefix_eq`,
  `Papers.«arxiv-2406.03574».switchingLearningAlg_isHorizonCausalLearningAlg`:
  horizon-agnostic causality.
* `Papers.«arxiv-2406.03574».PackingProblem.switchingSol_isConsistentRobustFeasible`,
  `Papers.«arxiv-2406.03574».thm_Main`: Theorem 2 ($(2, \beta)$-consistent, $2\alpha$-robust,
  $(3\beta / 2)$-feasible).
* `Papers.«arxiv-2406.03574».PackingProblem.dynamicSwitchingSol`,
  `Papers.«arxiv-2406.03574».PackingProblem.weightedSwitchingSol`: Remark 3 generalizations.
* `Papers.«arxiv-2406.03574».PackingProblem.violationRatio`,
  `Papers.«arxiv-2406.03574».PackingProblem.scaleToFeasible`,
  `Papers.«arxiv-2406.03574».PackingProblem.f_scaleToFeasible_switchingSol_ge`: Section 4 scaling.
* `Papers.«arxiv-2406.03574».benchmarkProblem_switching_witness`: concrete non-vacuity and
  active advice-trimming witness.
-/

public section

namespace Papers.arxiv_2406_03574

open Matrix Finset

variable {m n : ℕ}

/-! ### Section 2: Algorithm 1 (Switching) and Causality -/

/-- The round-$j$ prefix load on constraint $i$ induced by advice $x'$, summing
$A_{ik} x'_k$ over all columns $k \le j$ revealed up to round $j$. -/
def prefixLoad (A : Matrix (Fin m) (Fin n) ℝ) (x' : Fin n → ℝ) (j : Fin n) (i : Fin m) : ℝ :=
  ∑ k ∈ univ.filter (· ≤ j), A i k * x' k

@[simp, grind =]
theorem prefixLoad_apply (A : Matrix (Fin m) (Fin n) ℝ) (x' : Fin n → ℝ)
    (j : Fin n) (i : Fin m) :
    prefixLoad A x' j i = ∑ k ∈ univ.filter (· ≤ j), A i k * x' k := by
  unfold prefixLoad
  rfl

/-- Fixed-horizon prefix invariance of `prefixLoad`. -/
theorem prefixLoad_eq_of_prefix_eq {A₁ A₂ : Matrix (Fin m) (Fin n) ℝ} {x'₁ x'₂ : Fin n → ℝ}
    {j : Fin n} (hA : ∀ i, ∀ k ≤ j, A₁ i k = A₂ i k) (hx' : ∀ k ≤ j, x'₁ k = x'₂ k)
    (i : Fin m) : prefixLoad A₁ x'₁ j i = prefixLoad A₂ x'₂ j i := by
  rw [prefixLoad_apply, prefixLoad_apply]
  refine sum_congr rfl fun k hk => ?_
  have hkj : k ≤ j := (mem_filter.mp hk).2
  rw [hA i k hkj, hx' k hkj]

/-- Horizon-agnostic prefix invariance of `prefixLoad`: if two matrices and advice vectors of
possibly different horizons `n₁, n₂` agree on rounds `0, ..., k`, their round-`k` prefix loads
are equal. -/
theorem prefixLoad_horizon_eq_of_prefix_eq {n₁ n₂ : ℕ}
    {A₁ : Matrix (Fin m) (Fin n₁) ℝ} {A₂ : Matrix (Fin m) (Fin n₂) ℝ}
    {x'₁ : Fin n₁ → ℝ} {x'₂ : Fin n₂ → ℝ} {k : ℕ} (hk₁ : k < n₁) (hk₂ : k < n₂)
    (hA : MatrixPrefixEq A₁ A₂ k) (hx' : VectorPrefixEq x'₁ x'₂ k) (i : Fin m) :
    prefixLoad A₁ x'₁ ⟨k, hk₁⟩ i = prefixLoad A₂ x'₂ ⟨k, hk₂⟩ i := by
  rw [prefixLoad_apply, prefixLoad_apply]
  refine sum_bij (fun t ht => ⟨t.val, Nat.lt_of_le_of_lt (mem_filter.mp ht).2 hk₂⟩)
    ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
  · intro t₁ _ t₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro t ht
    have htk : t.val ≤ k := (mem_filter.mp ht).2
    exact ⟨⟨t.val, Nat.lt_of_le_of_lt htk hk₁⟩,
      mem_filter.mpr ⟨mem_univ _, htk⟩, Fin.ext rfl⟩
  · intro t ht
    have htk : t.val ≤ k := (mem_filter.mp ht).2
    have hA_eq := hA.apply i t.val t.isLt (Nat.lt_of_le_of_lt htk hk₂) htk
    have hx_eq := hx'.apply t.val t.isLt (Nat.lt_of_le_of_lt htk hk₂) htk
    have hmk₁ : (⟨t.val, t.isLt⟩ : Fin n₁) = t := Fin.ext rfl
    rw [hmk₁] at hA_eq hx_eq
    rw [hA_eq, hx_eq]

namespace PackingProblem

/-- At round $j$, the advice $x'$ is prefix $\beta$-feasible if the prefix load on every
constraint $i$ is at most $\beta b_i$. -/
def IsPrefixFeasible (P : PackingProblem m n) (β : ℝ) (x' : Fin n → ℝ) (j : Fin n) : Prop :=
  ∀ i : Fin m, prefixLoad P.A x' j i ≤ β * P.b i

@[simp, grind =]
theorem isPrefixFeasible_iff (P : PackingProblem m n) (β : ℝ) (x' : Fin n → ℝ) (j : Fin n) :
    P.IsPrefixFeasible β x' j ↔ ∀ i : Fin m, prefixLoad P.A x' j i ≤ β * P.b i := Iff.rfl

/-- The learning-augmented switching algorithm (Algorithm 1): at round $j$, if $x'$ is prefix
$\beta$-feasible, output $(x^{\mathcal{O}}_j + x'_j) / 2$; otherwise discard $x'_j$ and output
$x^{\mathcal{O}}_j$. -/
noncomputable def switchingSol (P : PackingProblem m n) (β : ℝ)
    (xO x' : Fin n → ℝ) (j : Fin n) : ℝ :=
  have := Classical.propDecidable (P.IsPrefixFeasible β x' j)
  if P.IsPrefixFeasible β x' j then (xO j + x' j) / 2 else xO j

theorem switchingSol_apply (P : PackingProblem m n) (β : ℝ) (xO x' : Fin n → ℝ) (j : Fin n) :
    P.switchingSol β xO x' j =
      @ite ℝ (P.IsPrefixFeasible β x' j) (Classical.propDecidable _)
        ((xO j + x' j) / 2) (xO j) := by
  unfold switchingSol
  rfl

/-- The trimmed advice vector $x'_{\mathrm{trim}}$: $x'_j / 2$ where prefix $\beta$-feasible and
$0$ otherwise. -/
noncomputable def trimmedAdvice (P : PackingProblem m n) (β : ℝ)
    (x' : Fin n → ℝ) (j : Fin n) : ℝ :=
  have := Classical.propDecidable (P.IsPrefixFeasible β x' j)
  if P.IsPrefixFeasible β x' j then x' j / 2 else 0

theorem trimmedAdvice_apply (P : PackingProblem m n) (β : ℝ) (x' : Fin n → ℝ) (j : Fin n) :
    P.trimmedAdvice β x' j =
      @ite ℝ (P.IsPrefixFeasible β x' j) (Classical.propDecidable _) (x' j / 2) 0 := by
  unfold trimmedAdvice
  rfl

/-- Fixed-horizon prefix invariance of `IsPrefixFeasible`. -/
theorem isPrefixFeasible_iff_of_prefix_eq {P₁ P₂ : PackingProblem m n} {β : ℝ}
    {x'₁ x'₂ : Fin n → ℝ} {j : Fin n} (hb : P₁.b = P₂.b)
    (hA : ∀ i, ∀ k ≤ j, P₁.A i k = P₂.A i k) (hx' : ∀ k ≤ j, x'₁ k = x'₂ k) :
    P₁.IsPrefixFeasible β x'₁ j ↔ P₂.IsPrefixFeasible β x'₂ j := by
  simp only [isPrefixFeasible_iff, hb]
  refine forall_congr' fun i => ?_
  rw [prefixLoad_eq_of_prefix_eq hA hx' i]

/-- Horizon-agnostic prefix invariance of `IsPrefixFeasible`. -/
theorem isPrefixFeasible_horizon_iff_of_prefix_eq {n₁ n₂ : ℕ}
    {P₁ : PackingProblem m n₁} {P₂ : PackingProblem m n₂} {β : ℝ}
    {x'₁ : Fin n₁ → ℝ} {x'₂ : Fin n₂ → ℝ} {k : ℕ} (hk₁ : k < n₁) (hk₂ : k < n₂)
    (hb : P₁.b = P₂.b) (hA : MatrixPrefixEq P₁.A P₂.A k) (hx' : VectorPrefixEq x'₁ x'₂ k) :
    P₁.IsPrefixFeasible β x'₁ ⟨k, hk₁⟩ ↔ P₂.IsPrefixFeasible β x'₂ ⟨k, hk₂⟩ := by
  simp only [isPrefixFeasible_iff, hb]
  refine forall_congr' fun i => ?_
  rw [prefixLoad_horizon_eq_of_prefix_eq hk₁ hk₂ hA hx' i]

/-- Fixed-horizon online causality of `switchingSol`. -/
theorem switchingSol_eq_of_prefix_eq {P₁ P₂ : PackingProblem m n} {β : ℝ}
    {xO₁ xO₂ x'₁ x'₂ : Fin n → ℝ} {j : Fin n} (hb : P₁.b = P₂.b)
    (hxO : xO₁ j = xO₂ j) (hA : ∀ i, ∀ k ≤ j, P₁.A i k = P₂.A i k)
    (hx' : ∀ k ≤ j, x'₁ k = x'₂ k) :
    P₁.switchingSol β xO₁ x'₁ j = P₂.switchingSol β xO₂ x'₂ j := by
  classical
  have hiff := isPrefixFeasible_iff_of_prefix_eq (β := β) hb hA hx'
  have hx'j : x'₁ j = x'₂ j := hx' j (le_refl j)
  simp only [switchingSol_apply]
  by_cases h1 : P₁.IsPrefixFeasible β x'₁ j
  · have h2 : P₂.IsPrefixFeasible β x'₂ j := hiff.mp h1
    simp only [h1, h2, ↓reduceIte, hxO, hx'j]
  · have h2 : ¬ P₂.IsPrefixFeasible β x'₂ j := fun h => h1 (hiff.mpr h)
    simp only [h1, h2, ↓reduceIte, hxO]

/-- Horizon-agnostic online causality of `switchingSol`: round `k` agrees across problems of
different unknown horizons `n₁, n₂` sharing `b`, columns `0, ..., k`, `xO k`, and `x' 0, ..., k`. -/
theorem switchingSol_horizon_eq_of_prefix_eq {n₁ n₂ : ℕ}
    {P₁ : PackingProblem m n₁} {P₂ : PackingProblem m n₂} {β : ℝ}
    {xO₁ : Fin n₁ → ℝ} {xO₂ : Fin n₂ → ℝ} {x'₁ : Fin n₁ → ℝ} {x'₂ : Fin n₂ → ℝ}
    {k : ℕ} (hk₁ : k < n₁) (hk₂ : k < n₂) (hb : P₁.b = P₂.b)
    (hxO : xO₁ ⟨k, hk₁⟩ = xO₂ ⟨k, hk₂⟩)
    (hA : MatrixPrefixEq P₁.A P₂.A k) (hx' : VectorPrefixEq x'₁ x'₂ k) :
    P₁.switchingSol β xO₁ x'₁ ⟨k, hk₁⟩ = P₂.switchingSol β xO₂ x'₂ ⟨k, hk₂⟩ := by
  classical
  have hiff := isPrefixFeasible_horizon_iff_of_prefix_eq (β := β) hk₁ hk₂ hb hA hx'
  have hx'k : x'₁ ⟨k, hk₁⟩ = x'₂ ⟨k, hk₂⟩ := hx'.apply k hk₁ hk₂ (le_refl k)
  simp only [switchingSol_apply]
  by_cases h1 : P₁.IsPrefixFeasible β x'₁ ⟨k, hk₁⟩
  · have h2 : P₂.IsPrefixFeasible β x'₂ ⟨k, hk₂⟩ := hiff.mp h1
    simp only [h1, h2, ↓reduceIte, hxO, hx'k]
  · have h2 : ¬ P₂.IsPrefixFeasible β x'₂ ⟨k, hk₂⟩ := fun h => h1 (hiff.mpr h)
    simp only [h1, h2, ↓reduceIte, hxO]

end PackingProblem

/-- The switching operator viewed as a learning-augmented online decision rule satisfies
horizon-agnostic causality. -/
noncomputable def switchingLearningAlg (β : ℝ) {n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (xO x' : Fin n → ℝ) (j : Fin n) : ℝ :=
  have := Classical.propDecidable (∀ i : Fin m, prefixLoad A x' j i ≤ β * b i)
  if ∀ i : Fin m, prefixLoad A x' j i ≤ β * b i then (xO j + x' j) / 2 else xO j

theorem switchingLearningAlg_apply (β : ℝ) {n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (xO x' : Fin n → ℝ) (j : Fin n) :
    switchingLearningAlg β A b xO x' j =
      @ite ℝ (∀ i : Fin m, prefixLoad A x' j i ≤ β * b i) (Classical.propDecidable _)
        ((xO j + x' j) / 2) (xO j) := by
  unfold switchingLearningAlg
  rfl

theorem switchingLearningAlg_eq_switchingSol (P : PackingProblem m n) (β : ℝ)
    (xO x' : Fin n → ℝ) : switchingLearningAlg β P.A P.b xO x' = P.switchingSol β xO x' := by
  classical
  ext j
  unfold switchingLearningAlg
  rw [PackingProblem.switchingSol_apply]
  rfl

theorem switchingLearningAlg_isHorizonCausalLearningAlg (m : ℕ) (β : ℝ) :
    IsHorizonCausalLearningAlg m (switchingLearningAlg β) := by
  classical
  rw [isHorizonCausalLearningAlg_iff]
  intro n₁ n₂ A₁ A₂ b xO₁ xO₂ x'₁ x'₂ k hk₁ hk₂ hxO hA hx'
  have hx'k : x'₁ ⟨k, hk₁⟩ = x'₂ ⟨k, hk₂⟩ := hx'.apply k hk₁ hk₂ (le_refl k)
  have hiff :
      (∀ i : Fin m, prefixLoad A₁ x'₁ ⟨k, hk₁⟩ i ≤ β * b i) ↔
        (∀ i : Fin m, prefixLoad A₂ x'₂ ⟨k, hk₂⟩ i ≤ β * b i) := by
    refine forall_congr' fun i => ?_
    rw [prefixLoad_horizon_eq_of_prefix_eq hk₁ hk₂ hA hx' i]
  unfold switchingLearningAlg
  split_ifs with h1 h2 h3
  · rw [hxO, hx'k]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h3)).elim
  · exact hxO

/-! ### Analysis of Algorithm 1 (Proof of Theorem 2) -/

namespace PackingProblem

theorem trimmedAdvice_nonneg (P : PackingProblem m n) (β : ℝ) {x' : Fin n → ℝ} (hx' : 0 ≤ x') :
    0 ≤ P.trimmedAdvice β x' := by
  classical
  intro j
  simp only [trimmedAdvice_apply]
  split_ifs
  · exact div_nonneg (hx' j) zero_le_two
  · exact le_refl 0

theorem switchingSol_nonneg (P : PackingProblem m n) (β : ℝ) {xO x' : Fin n → ℝ}
    (hxO : 0 ≤ xO) (hx' : 0 ≤ x') : 0 ≤ P.switchingSol β xO x' := by
  classical
  intro j
  simp only [switchingSol_apply]
  split_ifs
  · exact div_nonneg (add_nonneg (hxO j) (hx' j)) zero_le_two
  · exact hxO j

theorem half_add_trimmedAdvice_le_switchingSol (P : PackingProblem m n) (β : ℝ)
    {xO : Fin n → ℝ} (hxO : 0 ≤ xO) (x' : Fin n → ℝ) :
    (1 / 2 : ℝ) • xO + P.trimmedAdvice β x' ≤ P.switchingSol β xO x' := by
  classical
  intro j
  have hj : 0 ≤ xO j := hxO j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, trimmedAdvice_apply, switchingSol_apply]
  split_ifs <;> linarith

theorem switchingSol_le_add_trimmedAdvice (P : PackingProblem m n) (β : ℝ)
    {xO : Fin n → ℝ} (hxO : 0 ≤ xO) (x' : Fin n → ℝ) :
    P.switchingSol β xO x' ≤ xO + P.trimmedAdvice β x' := by
  classical
  intro j
  have hj : 0 ≤ xO j := hxO j
  simp only [Pi.add_apply, trimmedAdvice_apply, switchingSol_apply]
  split_ifs <;> linarith

theorem f_switchingSol_ge_f_half_add_trimmedAdvice (P : PackingProblem m n) (β : ℝ)
    {xO x' : Fin n → ℝ} (hxO : 0 ≤ xO) (hx' : 0 ≤ x') :
    P.f ((1 / 2 : ℝ) • xO + P.trimmedAdvice β x') ≤ P.f (P.switchingSol β xO x') := by
  have h1 : (1 / 2 : ℝ) • xO + P.trimmedAdvice β x' ∈ Set.Ici (0 : Fin n → ℝ) :=
    Set.mem_Ici.mpr fun j =>
      add_nonneg (mul_nonneg (by norm_num) (hxO j)) (P.trimmedAdvice_nonneg β hx' j)
  have h2 : P.switchingSol β xO x' ∈ Set.Ici (0 : Fin n → ℝ) :=
    Set.mem_Ici.mpr (P.switchingSol_nonneg β hxO hx')
  exact P.f_mono h1 h2 (P.half_add_trimmedAdvice_le_switchingSol β hxO x')

theorem f_switchingSol_ge_half_f_online (P : PackingProblem m n) (β : ℝ)
    {xO x' : Fin n → ℝ} (hxO : 0 ≤ xO) (hx' : 0 ≤ x') :
    P.f xO / 2 ≤ P.f (P.switchingSol β xO x') := by
  have hhalf_mem : (1 / 2 : ℝ) • xO ∈ Set.Ici (0 : Fin n → ℝ) :=
    Set.mem_Ici.mpr fun j => mul_nonneg (by norm_num) (hxO j)
  have htrim_mem : (1 / 2 : ℝ) • xO + P.trimmedAdvice β x' ∈ Set.Ici (0 : Fin n → ℝ) :=
    Set.mem_Ici.mpr fun j =>
      add_nonneg (mul_nonneg (by norm_num) (hxO j)) (P.trimmedAdvice_nonneg β hx' j)
  have hle : (1 / 2 : ℝ) • xO ≤ (1 / 2 : ℝ) • xO + P.trimmedAdvice β x' :=
    fun j => le_add_of_nonneg_right (P.trimmedAdvice_nonneg β hx' j)
  calc
    P.f xO / 2 ≤ P.f ((1 / 2 : ℝ) • xO) := P.f_half_ge hxO
    _ ≤ P.f ((1 / 2 : ℝ) • xO + P.trimmedAdvice β x') := P.f_mono hhalf_mem htrim_mem hle
    _ ≤ P.f (P.switchingSol β xO x') := P.f_switchingSol_ge_f_half_add_trimmedAdvice β hxO hx'

theorem f_switchingSol_ge_opt_div_two_mul (P : PackingProblem m n) {α β : ℝ}
    {xO x' : Fin n → ℝ} (hxO : P.IsCompetitiveFeasible α β xO) (hx' : 0 ≤ x') :
    P.opt / (2 * α) ≤ P.f (P.switchingSol β xO x') := by
  have honline : P.opt / α ≤ P.f xO := hxO.opt_div_le
  have hhalf : P.f xO / 2 ≤ P.f (P.switchingSol β xO x') :=
    P.f_switchingSol_ge_half_f_online β hxO.isVFeasible.nonneg hx'
  calc
    P.opt / (2 * α) = (P.opt / α) / 2 := by ring
    _ ≤ P.f xO / 2 := by linarith
    _ ≤ P.f (P.switchingSol β xO x') := hhalf

theorem f_switchingSol_ge_div_two_mul_of_isFeasible (P : PackingProblem m n) {α β : ℝ}
    {xO x' : Fin n → ℝ} (hxO : P.IsCompetitiveFeasible α β xO) (hx' : 0 ≤ x')
    {xStar : Fin n → ℝ} (hxStar : P.IsFeasible xStar) :
    P.f xStar / (2 * α) ≤ P.f (P.switchingSol β xO x') := by
  have hcomp : P.f xStar / α ≤ P.f xO := hxO.f_div_le hxStar
  have hhalf : P.f xO / 2 ≤ P.f (P.switchingSol β xO x') :=
    P.f_switchingSol_ge_half_f_online β hxO.isVFeasible.nonneg hx'
  calc
    P.f xStar / (2 * α) = (P.f xStar / α) / 2 := by ring
    _ ≤ P.f xO / 2 := by linarith
    _ ≤ P.f (P.switchingSol β xO x') := hhalf

theorem prefixLoad_le_mulVec (P : PackingProblem m n) {x' : Fin n → ℝ} (hx' : 0 ≤ x')
    (j : Fin n) (i : Fin m) : prefixLoad P.A x' j i ≤ (P.A *ᵥ x') i := by
  rw [prefixLoad_apply]
  change (∑ k ∈ univ.filter (· ≤ j), P.A i k * x' k) ≤ ∑ k ∈ univ, P.A i k * x' k
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ =>
    mul_nonneg (P.A_nonneg i k) (hx' k)

theorem isPrefixFeasible_of_isVFeasible (P : PackingProblem m n) {β : ℝ} {x' : Fin n → ℝ}
    (hx' : P.IsVFeasible β x') (j : Fin n) : P.IsPrefixFeasible β x' j :=
  fun i => (P.prefixLoad_le_mulVec hx'.nonneg j i).trans (hx'.mulVec_apply_le i)

theorem trimmedAdvice_eq_half_of_isVFeasible (P : PackingProblem m n) {β : ℝ} {x' : Fin n → ℝ}
    (hx' : P.IsVFeasible β x') : P.trimmedAdvice β x' = (1 / 2 : ℝ) • x' := by
  classical
  ext j
  have hpref : P.IsPrefixFeasible β x' j := P.isPrefixFeasible_of_isVFeasible hx' j
  simp only [trimmedAdvice_apply, hpref, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  ring

theorem switchingSol_eq_half_add_of_isVFeasible (P : PackingProblem m n) {β : ℝ}
    (xO : Fin n → ℝ) {x' : Fin n → ℝ} (hx' : P.IsVFeasible β x') :
    P.switchingSol β xO x' = (1 / 2 : ℝ) • (xO + x') := by
  classical
  ext j
  have hpref : P.IsPrefixFeasible β x' j := P.isPrefixFeasible_of_isVFeasible hx' j
  simp only [switchingSol_apply, hpref, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem f_switchingSol_ge_half_f_advice (P : PackingProblem m n) {β : ℝ}
    {xO x' : Fin n → ℝ} (hxO : 0 ≤ xO) (hx' : P.IsVFeasible β x') :
    P.f x' / 2 ≤ P.f (P.switchingSol β xO x') := by
  have hhalf_mem : (1 / 2 : ℝ) • x' ∈ Set.Ici (0 : Fin n → ℝ) :=
    Set.mem_Ici.mpr fun j => mul_nonneg (by norm_num) (hx'.nonneg j)
  have hsol_mem : P.switchingSol β xO x' ∈ Set.Ici (0 : Fin n → ℝ) :=
    Set.mem_Ici.mpr (P.switchingSol_nonneg β hxO hx'.nonneg)
  have hle : (1 / 2 : ℝ) • x' ≤ P.switchingSol β xO x' := by
    rw [P.switchingSol_eq_half_add_of_isVFeasible xO hx']
    intro j
    have hj : 0 ≤ xO j := hxO j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith
  exact (P.f_half_ge hx'.nonneg).trans (P.f_mono hhalf_mem hsol_mem hle)

theorem mulVec_trimmedAdvice_le (P : PackingProblem m n) {β : ℝ} (hβ : 0 ≤ β)
    {x' : Fin n → ℝ} (hx' : 0 ≤ x') :
    P.A *ᵥ P.trimmedAdvice β x' ≤ (β / 2) • P.b := by
  classical
  intro i
  change (∑ j : Fin n, P.A i j * P.trimmedAdvice β x' j) ≤ (β / 2) * P.b i
  let S : Finset (Fin n) := univ.filter fun j => P.IsPrefixFeasible β x' j
  have hsum_eq :
      (∑ j : Fin n, P.A i j * P.trimmedAdvice β x' j) =
        ∑ j ∈ S, P.A i j * (x' j / 2) := by
    rw [← sum_filter_add_sum_filter_not univ (fun j => P.IsPrefixFeasible β x' j)]
    have hnot :
        (∑ j ∈ univ.filter (fun j => ¬ P.IsPrefixFeasible β x' j),
          P.A i j * P.trimmedAdvice β x' j) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' : ¬ P.IsPrefixFeasible β x' j := (mem_filter.mp hj).2
      simp only [trimmedAdvice_apply, hj', ↓reduceIte, mul_zero]
    rw [hnot, add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hj' : P.IsPrefixFeasible β x' j := (mem_filter.mp hj).2
    simp only [trimmedAdvice_apply, hj', ↓reduceIte]
  rw [hsum_eq]
  by_cases hS : S.Nonempty
  · let jStar : Fin n := S.max' hS
    have hjStar_pref : P.IsPrefixFeasible β x' jStar := (mem_filter.mp (S.max'_mem hS)).2
    have hsub : S ⊆ univ.filter (· ≤ jStar) := fun k hk =>
      mem_filter.mpr ⟨mem_univ k, S.le_max' k hk⟩
    have hle_prefix :
        (∑ j ∈ S, P.A i j * (x' j / 2)) ≤ (1 / 2 : ℝ) * prefixLoad P.A x' jStar i := by
      have hfactor :
          (∑ j ∈ S, P.A i j * (x' j / 2)) = (1 / 2 : ℝ) * ∑ j ∈ S, P.A i j * x' j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [prefixLoad_apply]
      exact sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg (P.A_nonneg i k) (hx' k)
    have hbound : prefixLoad P.A x' jStar i ≤ β * P.b i := hjStar_pref i
    linarith
  · rw [not_nonempty_iff_eq_empty] at hS
    rw [hS, sum_empty]
    exact mul_nonneg (div_nonneg hβ zero_le_two) (P.b_nonneg i)

theorem switchingSol_isVFeasible (P : PackingProblem m n) {β : ℝ} (hβ : 0 ≤ β)
    {xO x' : Fin n → ℝ} (hxO : P.IsVFeasible β xO) (hx' : 0 ≤ x') :
    P.IsVFeasible (3 * β / 2) (P.switchingSol β xO x') := by
  rw [isVFeasible_iff]
  refine ⟨P.switchingSol_nonneg β hxO.nonneg hx', fun i => ?_⟩
  have hmono :
      (P.A *ᵥ P.switchingSol β xO x') i ≤ (P.A *ᵥ (xO + P.trimmedAdvice β x')) i :=
    P.mulVec_mono (P.switchingSol_le_add_trimmedAdvice β hxO.nonneg x') i
  rw [mulVec_add, Pi.add_apply] at hmono
  have hO : (P.A *ᵥ xO) i ≤ β * P.b i := hxO.mulVec_apply_le i
  have htrim : (P.A *ᵥ P.trimmedAdvice β x') i ≤ (β / 2) * P.b i :=
    P.mulVec_trimmedAdvice_le hβ hx' i
  linarith

/-- Theorem 2 for `P.switchingSol`: if $x^{\mathcal{O}}$ is $\alpha$-competitive and
$\beta$-feasible, then `P.switchingSol β xO x'` is $(2, \beta)$-consistent, $2\alpha$-robust, and
$(3\beta / 2)$-feasible. -/
theorem switchingSol_isConsistentRobustFeasible (P : PackingProblem m n) {α β : ℝ}
    {xO x' : Fin n → ℝ} (hxO : P.IsCompetitiveFeasible α β xO) (hx' : 0 ≤ x') :
    P.IsConsistentRobustFeasible 2 β (2 * α) (3 * β / 2) x' (P.switchingSol β xO x') := by
  have hα : 0 < α := hxO.alpha_pos
  have hβ : 0 ≤ β := hxO.beta_nonneg
  rw [isConsistentRobustFeasible_iff]
  refine ⟨two_pos, hβ, mul_pos two_pos hα, div_nonneg (mul_nonneg (by norm_num) hβ) zero_le_two,
    P.switchingSol_isVFeasible hβ hxO.isVFeasible hx',
    P.f_switchingSol_ge_opt_div_two_mul hxO hx',
    fun hx'V => P.f_switchingSol_ge_half_f_advice hxO.isVFeasible.nonneg hx'V⟩

end PackingProblem

/-- Theorem 2 (`arXiv_intro.tex:51–54`, `arXiv_packing.tex:29–38`): given any online concave
packing problem $P$, any $\alpha$-competitive $\beta$-feasible online subroutine solution
$x^{\mathcal{O}}$, and advice $x' \in \mathbb{R}_{\ge 0}^n$, `P.switchingSol β xO x'` is
$(2, \beta)$-consistent, $2\alpha$-robust, and $(3\beta / 2)$-feasible, and depends causally on
`xO j` and the prefix `0, ..., j` of `A` and `x'`. -/
theorem thm_Main (P : PackingProblem m n) {α β : ℝ}
    {xO x' : Fin n → ℝ} (hxO : P.IsCompetitiveFeasible α β xO) (hx' : 0 ≤ x') :
    ∃ x : Fin n → ℝ,
      P.IsConsistentRobustFeasible 2 β (2 * α) (3 * β / 2) x' x ∧
      (∀ xStar ∈ P.feasibleSet, P.f xStar / (2 * α) ≤ P.f x) ∧
      x = P.switchingSol β xO x' :=
  ⟨P.switchingSol β xO x',
    P.switchingSol_isConsistentRobustFeasible hxO hx',
    fun xStar hxStar =>
      P.f_switchingSol_ge_div_two_mul_of_isFeasible hxO hx'
        ((P.mem_feasibleSet_iff xStar).mp hxStar),
    rfl⟩

/-! ### Section 3: Remark 3 (Time-Varying Thresholds and Weighted Switching) -/

namespace PackingProblem

theorem prefixLoad_mono_round (P : PackingProblem m n) {x' : Fin n → ℝ} (hx' : 0 ≤ x')
    {j₁ j₂ : Fin n} (hj : j₁ ≤ j₂) (i : Fin m) :
    prefixLoad P.A x' j₁ i ≤ prefixLoad P.A x' j₂ i := by
  rw [prefixLoad_apply, prefixLoad_apply]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => mul_nonneg (P.A_nonneg i k) (hx' k)
  intro k hk
  exact mem_filter.mpr ⟨mem_univ k, (mem_filter.mp hk).2.trans hj⟩

theorem isPrefixFeasible_of_le (P : PackingProblem m n) {β : ℝ} {x' : Fin n → ℝ} (hx' : 0 ≤ x')
    {j₁ j₂ : Fin n} (hj : j₁ ≤ j₂) (h₂ : P.IsPrefixFeasible β x' j₂) :
    P.IsPrefixFeasible β x' j₁ :=
  fun i => (P.prefixLoad_mono_round hx' hj i).trans (h₂ i)

/-- Switching algorithm with time-varying threshold schedule
$\beta : \mathrm{Fin}\,n \to \mathbb{R}$. -/
noncomputable def dynamicSwitchingSol (P : PackingProblem m n) (β : Fin n → ℝ)
    (xO x' : Fin n → ℝ) (j : Fin n) : ℝ :=
  have := Classical.propDecidable (P.IsPrefixFeasible (β j) x' j)
  if P.IsPrefixFeasible (β j) x' j then (xO j + x' j) / 2 else xO j

theorem dynamicSwitchingSol_apply (P : PackingProblem m n) (β : Fin n → ℝ)
    (xO x' : Fin n → ℝ) (j : Fin n) :
    P.dynamicSwitchingSol β xO x' j =
      @ite ℝ (P.IsPrefixFeasible (β j) x' j) (Classical.propDecidable _)
        ((xO j + x' j) / 2) (xO j) := by
  unfold dynamicSwitchingSol
  rfl

/-- Trimmed advice for the dynamic threshold schedule $\beta_j$. -/
noncomputable def dynamicTrimmedAdvice (P : PackingProblem m n) (β : Fin n → ℝ)
    (x' : Fin n → ℝ) (j : Fin n) : ℝ :=
  have := Classical.propDecidable (P.IsPrefixFeasible (β j) x' j)
  if P.IsPrefixFeasible (β j) x' j then x' j / 2 else 0

theorem dynamicTrimmedAdvice_apply (P : PackingProblem m n) (β : Fin n → ℝ)
    (x' : Fin n → ℝ) (j : Fin n) :
    P.dynamicTrimmedAdvice β x' j =
      @ite ℝ (P.IsPrefixFeasible (β j) x' j) (Classical.propDecidable _) (x' j / 2) 0 := by
  unfold dynamicTrimmedAdvice
  rfl

/-- Horizon-agnostic causality of `dynamicSwitchingSol` whenever the threshold schedule itself
depends only on the prefix. -/
theorem dynamicSwitchingSol_horizon_eq_of_prefix_eq {n₁ n₂ : ℕ}
    {P₁ : PackingProblem m n₁} {P₂ : PackingProblem m n₂}
    {β₁ : Fin n₁ → ℝ} {β₂ : Fin n₂ → ℝ}
    {xO₁ : Fin n₁ → ℝ} {xO₂ : Fin n₂ → ℝ} {x'₁ : Fin n₁ → ℝ} {x'₂ : Fin n₂ → ℝ}
    {k : ℕ} (hk₁ : k < n₁) (hk₂ : k < n₂) (hb : P₁.b = P₂.b)
    (hβ : β₁ ⟨k, hk₁⟩ = β₂ ⟨k, hk₂⟩) (hxO : xO₁ ⟨k, hk₁⟩ = xO₂ ⟨k, hk₂⟩)
    (hA : MatrixPrefixEq P₁.A P₂.A k) (hx' : VectorPrefixEq x'₁ x'₂ k) :
    P₁.dynamicSwitchingSol β₁ xO₁ x'₁ ⟨k, hk₁⟩ =
      P₂.dynamicSwitchingSol β₂ xO₂ x'₂ ⟨k, hk₂⟩ := by
  classical
  have hiff :
      P₁.IsPrefixFeasible (β₁ ⟨k, hk₁⟩) x'₁ ⟨k, hk₁⟩ ↔
        P₂.IsPrefixFeasible (β₂ ⟨k, hk₂⟩) x'₂ ⟨k, hk₂⟩ := by
    simp only [isPrefixFeasible_iff, hb, hβ]
    refine forall_congr' fun i => ?_
    rw [prefixLoad_horizon_eq_of_prefix_eq hk₁ hk₂ hA hx' i]
  have hx'k : x'₁ ⟨k, hk₁⟩ = x'₂ ⟨k, hk₂⟩ := hx'.apply k hk₁ hk₂ (le_refl k)
  simp only [dynamicSwitchingSol_apply]
  by_cases h1 : P₁.IsPrefixFeasible (β₁ ⟨k, hk₁⟩) x'₁ ⟨k, hk₁⟩
  · have h2 : P₂.IsPrefixFeasible (β₂ ⟨k, hk₂⟩) x'₂ ⟨k, hk₂⟩ := hiff.mp h1
    simp only [h1, h2, ↓reduceIte, hxO, hx'k]
  · have h2 : ¬ P₂.IsPrefixFeasible (β₂ ⟨k, hk₂⟩) x'₂ ⟨k, hk₂⟩ := fun h => h1 (hiff.mpr h)
    simp only [h1, h2, ↓reduceIte, hxO]

theorem dynamicTrimmedAdvice_nonneg (P : PackingProblem m n) (β : Fin n → ℝ)
    {x' : Fin n → ℝ} (hx' : 0 ≤ x') : 0 ≤ P.dynamicTrimmedAdvice β x' := by
  classical
  intro j
  simp only [dynamicTrimmedAdvice_apply]
  split_ifs
  · exact div_nonneg (hx' j) zero_le_two
  · exact le_refl 0

theorem dynamicSwitchingSol_nonneg (P : PackingProblem m n) (β : Fin n → ℝ)
    {xO x' : Fin n → ℝ} (hxO : 0 ≤ xO) (hx' : 0 ≤ x') :
    0 ≤ P.dynamicSwitchingSol β xO x' := by
  classical
  intro j
  simp only [dynamicSwitchingSol_apply]
  split_ifs
  · exact div_nonneg (add_nonneg (hxO j) (hx' j)) zero_le_two
  · exact hxO j

theorem half_add_dynamicTrimmedAdvice_le (P : PackingProblem m n) (β : Fin n → ℝ)
    {xO : Fin n → ℝ} (hxO : 0 ≤ xO) (x' : Fin n → ℝ) :
    (1 / 2 : ℝ) • xO + P.dynamicTrimmedAdvice β x' ≤ P.dynamicSwitchingSol β xO x' ∧
      P.dynamicSwitchingSol β xO x' ≤ xO + P.dynamicTrimmedAdvice β x' := by
  classical
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hj : 0 ≤ xO j := hxO j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dynamicTrimmedAdvice_apply, dynamicSwitchingSol_apply]
    split_ifs <;> linarith
  · have hj : 0 ≤ xO j := hxO j
    simp only [Pi.add_apply, dynamicTrimmedAdvice_apply, dynamicSwitchingSol_apply]
    split_ifs <;> linarith

theorem mulVec_dynamicTrimmedAdvice_le (P : PackingProblem m n) {β : Fin n → ℝ} {βMax : ℝ}
    (hβMax : 0 ≤ βMax) (hle : ∀ j, β j ≤ βMax) {x' : Fin n → ℝ} (hx' : 0 ≤ x') :
    P.A *ᵥ P.dynamicTrimmedAdvice β x' ≤ (βMax / 2) • P.b := by
  classical
  intro i
  change (∑ j : Fin n, P.A i j * P.dynamicTrimmedAdvice β x' j) ≤ (βMax / 2) * P.b i
  let S : Finset (Fin n) := univ.filter fun j => P.IsPrefixFeasible (β j) x' j
  have hsum_eq :
      (∑ j : Fin n, P.A i j * P.dynamicTrimmedAdvice β x' j) =
        ∑ j ∈ S, P.A i j * (x' j / 2) := by
    rw [← sum_filter_add_sum_filter_not univ (fun j => P.IsPrefixFeasible (β j) x' j)]
    have hnot :
        (∑ j ∈ univ.filter (fun j => ¬ P.IsPrefixFeasible (β j) x' j),
          P.A i j * P.dynamicTrimmedAdvice β x' j) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' : ¬ P.IsPrefixFeasible (β j) x' j := (mem_filter.mp hj).2
      simp only [dynamicTrimmedAdvice_apply, hj', ↓reduceIte, mul_zero]
    rw [hnot, add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hj' : P.IsPrefixFeasible (β j) x' j := (mem_filter.mp hj).2
    simp only [dynamicTrimmedAdvice_apply, hj', ↓reduceIte]
  rw [hsum_eq]
  by_cases hS : S.Nonempty
  · let jStar : Fin n := S.max' hS
    have hjStar_pref : P.IsPrefixFeasible (β jStar) x' jStar := (mem_filter.mp (S.max'_mem hS)).2
    have hsub : S ⊆ univ.filter (· ≤ jStar) := fun k hk =>
      mem_filter.mpr ⟨mem_univ k, S.le_max' k hk⟩
    have hle_prefix :
        (∑ j ∈ S, P.A i j * (x' j / 2)) ≤ (1 / 2 : ℝ) * prefixLoad P.A x' jStar i := by
      have hfactor :
          (∑ j ∈ S, P.A i j * (x' j / 2)) = (1 / 2 : ℝ) * ∑ j ∈ S, P.A i j * x' j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [prefixLoad_apply]
      exact sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg (P.A_nonneg i k) (hx' k)
    have hbound : prefixLoad P.A x' jStar i ≤ βMax * P.b i :=
      (hjStar_pref i).trans (mul_le_mul_of_nonneg_right (hle jStar) (P.b_nonneg i))
    linarith
  · rw [not_nonempty_iff_eq_empty] at hS
    rw [hS, sum_empty]
    exact mul_nonneg (div_nonneg hβMax zero_le_two) (P.b_nonneg i)

theorem f_dynamicSwitchingSol_ge_half_f_advice_of_forall_prefixFeasible (P : PackingProblem m n)
    {β : Fin n → ℝ} {xO x' : Fin n → ℝ} (hxO : 0 ≤ xO) (hx' : 0 ≤ x')
    (hpref : ∀ j, P.IsPrefixFeasible (β j) x' j) :
    P.f x' / 2 ≤ P.f (P.dynamicSwitchingSol β xO x') := by
  have hhalf_mem : (1 / 2 : ℝ) • x' ∈ Set.Ici (0 : Fin n → ℝ) :=
    Set.mem_Ici.mpr fun j => mul_nonneg (by norm_num) (hx' j)
  have hsol_mem : P.dynamicSwitchingSol β xO x' ∈ Set.Ici (0 : Fin n → ℝ) :=
    Set.mem_Ici.mpr (P.dynamicSwitchingSol_nonneg β hxO hx')
  have hle : (1 / 2 : ℝ) • x' ≤ P.dynamicSwitchingSol β xO x' := by
    classical
    intro j
    have hj : 0 ≤ xO j := hxO j
    have hjpref : P.IsPrefixFeasible (β j) x' j := hpref j
    simp only [Pi.smul_apply, smul_eq_mul, dynamicSwitchingSol_apply, hjpref, ↓reduceIte]
    linarith
  exact (P.f_half_ge hx').trans (P.f_mono hhalf_mem hsol_mem hle)

/-- Under a threshold schedule $\beta_{\min} \le \beta_j \le \beta_{\max}$ with
$0 \le \beta_{\min}$, `P.dynamicSwitchingSol β xO x'` is $(2, \beta_{\min})$-consistent,
$2\alpha$-robust, and $(3\beta_{\max} / 2)$-feasible. -/
theorem dynamicSwitchingSol_isConsistentRobustFeasible (P : PackingProblem m n)
    {β : Fin n → ℝ} {α βMin βMax : ℝ} (hβMin : 0 ≤ βMin)
    (hMin : ∀ j, βMin ≤ β j) (hMax : ∀ j, β j ≤ βMax)
    {xO x' : Fin n → ℝ} (hxO : P.IsCompetitiveFeasible α βMax xO) (hx' : 0 ≤ x') :
    P.IsConsistentRobustFeasible 2 βMin (2 * α) (3 * βMax / 2) x'
      (P.dynamicSwitchingSol β xO x') := by
  have hα : 0 < α := hxO.alpha_pos
  have hβMax : 0 ≤ βMax := hxO.beta_nonneg
  rw [isConsistentRobustFeasible_iff, isVFeasible_iff]
  have hxO_nonneg : 0 ≤ xO := hxO.isVFeasible.nonneg
  have hbounds := P.half_add_dynamicTrimmedAdvice_le β hxO_nonneg x'
  have hsol_nonneg := P.dynamicSwitchingSol_nonneg β hxO_nonneg hx'
  refine ⟨two_pos, hβMin, mul_pos two_pos hα,
    div_nonneg (mul_nonneg (by norm_num) hβMax) zero_le_two,
    ⟨hsol_nonneg, fun i => ?_⟩, ?_, fun hx'Min => ?_⟩
  · have hmono :
        (P.A *ᵥ P.dynamicSwitchingSol β xO x') i ≤
          (P.A *ᵥ (xO + P.dynamicTrimmedAdvice β x')) i :=
      P.mulVec_mono hbounds.2 i
    rw [mulVec_add, Pi.add_apply] at hmono
    have hO : (P.A *ᵥ xO) i ≤ βMax * P.b i := hxO.isVFeasible.mulVec_apply_le i
    have htrim : (P.A *ᵥ P.dynamicTrimmedAdvice β x') i ≤ (βMax / 2) * P.b i :=
      P.mulVec_dynamicTrimmedAdvice_le hβMax hMax hx' i
    linarith
  · have hhalf_mem : (1 / 2 : ℝ) • xO ∈ Set.Ici (0 : Fin n → ℝ) :=
      Set.mem_Ici.mpr fun j => mul_nonneg (by norm_num) (hxO_nonneg j)
    have hsol_mem : P.dynamicSwitchingSol β xO x' ∈ Set.Ici (0 : Fin n → ℝ) :=
      Set.mem_Ici.mpr hsol_nonneg
    have hle : (1 / 2 : ℝ) • xO ≤ P.dynamicSwitchingSol β xO x' := fun j =>
      (le_add_of_nonneg_right (P.dynamicTrimmedAdvice_nonneg β hx' j)).trans (hbounds.1 j)
    have honline : P.opt / α ≤ P.f xO := hxO.opt_div_le
    have h1 : P.f xO / 2 ≤ P.f ((1 / 2 : ℝ) • xO) := P.f_half_ge hxO_nonneg
    have h2 : P.f ((1 / 2 : ℝ) • xO) ≤ P.f (P.dynamicSwitchingSol β xO x') :=
      P.f_mono hhalf_mem hsol_mem hle
    calc
      P.opt / (2 * α) = (P.opt / α) / 2 := by ring
      _ ≤ P.f xO / 2 := by linarith
      _ ≤ P.f (P.dynamicSwitchingSol β xO x') := h1.trans h2
  · refine P.f_dynamicSwitchingSol_ge_half_f_advice_of_forall_prefixFeasible hxO_nonneg hx'
      fun j => ?_
    have hprefMin : P.IsPrefixFeasible βMin x' j := P.isPrefixFeasible_of_isVFeasible hx'Min j
    exact fun i => (hprefMin i).trans (mul_le_mul_of_nonneg_right (hMin j) (P.b_nonneg i))

/-- Specialization of `dynamicSwitchingSol_isConsistentRobustFeasible` to a monotone schedule. -/
theorem dynamicSwitchingSol_isConsistentRobustFeasible_of_monotone (P : PackingProblem m n)
    {β : Fin n → ℝ} (hβ_mono : Monotone β) {jMin jMax : Fin n}
    (hjMin : ∀ j, jMin ≤ j) (hjMax : ∀ j, j ≤ jMax) (hβMin : 0 ≤ β jMin)
    {α : ℝ} {xO x' : Fin n → ℝ} (hxO : P.IsCompetitiveFeasible α (β jMax) xO) (hx' : 0 ≤ x') :
    P.IsConsistentRobustFeasible 2 (β jMin) (2 * α) (3 * β jMax / 2) x'
      (P.dynamicSwitchingSol β xO x') :=
  P.dynamicSwitchingSol_isConsistentRobustFeasible hβMin (fun j => hβ_mono (hjMin j))
    (fun j => hβ_mono (hjMax j)) hxO hx'

/-- Parameterized weighted switching algorithm (Remark 3). -/
noncomputable def weightedSwitchingSol (P : PackingProblem m n) (θ γ β : ℝ)
    (xO x' : Fin n → ℝ) (j : Fin n) : ℝ :=
  have := Classical.propDecidable (P.IsPrefixFeasible (γ * β) x' j)
  if P.IsPrefixFeasible (γ * β) x' j then (1 - θ) * xO j + θ * x' j else xO j

theorem weightedSwitchingSol_apply (P : PackingProblem m n) (θ γ β : ℝ)
    (xO x' : Fin n → ℝ) (j : Fin n) :
    P.weightedSwitchingSol θ γ β xO x' j =
      @ite ℝ (P.IsPrefixFeasible (γ * β) x' j) (Classical.propDecidable _)
        ((1 - θ) * xO j + θ * x' j) (xO j) := by
  unfold weightedSwitchingSol
  rfl

/-- Weighted trimmed advice vector $\theta x'_j$ on prefix $(\gamma \beta)$-feasible rounds. -/
noncomputable def weightedTrimmedAdvice (P : PackingProblem m n) (θ γ β : ℝ)
    (x' : Fin n → ℝ) (j : Fin n) : ℝ :=
  have := Classical.propDecidable (P.IsPrefixFeasible (γ * β) x' j)
  if P.IsPrefixFeasible (γ * β) x' j then θ * x' j else 0

theorem weightedTrimmedAdvice_apply (P : PackingProblem m n) (θ γ β : ℝ)
    (x' : Fin n → ℝ) (j : Fin n) :
    P.weightedTrimmedAdvice θ γ β x' j =
      @ite ℝ (P.IsPrefixFeasible (γ * β) x' j) (Classical.propDecidable _) (θ * x' j) 0 := by
  unfold weightedTrimmedAdvice
  rfl

theorem weightedSwitchingSol_half_one (P : PackingProblem m n) (β : ℝ) (xO x' : Fin n → ℝ) :
    P.weightedSwitchingSol (1 / 2) 1 β xO x' = P.switchingSol β xO x' := by
  classical
  ext j
  simp only [weightedSwitchingSol_apply, switchingSol_apply, one_mul]
  split_ifs
  · ring
  · rfl

theorem mulVec_weightedTrimmedAdvice_le (P : PackingProblem m n) {θ γ β : ℝ}
    (hθ0 : 0 ≤ θ) (hγ0 : 0 ≤ γ) (hβ0 : 0 ≤ β) {x' : Fin n → ℝ} (hx' : 0 ≤ x') :
    P.A *ᵥ P.weightedTrimmedAdvice θ γ β x' ≤ (θ * γ * β) • P.b := by
  classical
  intro i
  change (∑ j : Fin n, P.A i j * P.weightedTrimmedAdvice θ γ β x' j) ≤ (θ * γ * β) * P.b i
  let S : Finset (Fin n) := univ.filter fun j => P.IsPrefixFeasible (γ * β) x' j
  have hsum_eq :
      (∑ j : Fin n, P.A i j * P.weightedTrimmedAdvice θ γ β x' j) =
        ∑ j ∈ S, P.A i j * (θ * x' j) := by
    rw [← sum_filter_add_sum_filter_not univ (fun j => P.IsPrefixFeasible (γ * β) x' j)]
    have hnot :
        (∑ j ∈ univ.filter (fun j => ¬ P.IsPrefixFeasible (γ * β) x' j),
          P.A i j * P.weightedTrimmedAdvice θ γ β x' j) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' : ¬ P.IsPrefixFeasible (γ * β) x' j := (mem_filter.mp hj).2
      simp only [weightedTrimmedAdvice_apply, hj', ↓reduceIte, mul_zero]
    rw [hnot, add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hj' : P.IsPrefixFeasible (γ * β) x' j := (mem_filter.mp hj).2
    simp only [weightedTrimmedAdvice_apply, hj', ↓reduceIte]
  rw [hsum_eq]
  by_cases hS : S.Nonempty
  · let jStar : Fin n := S.max' hS
    have hjStar_pref : P.IsPrefixFeasible (γ * β) x' jStar := (mem_filter.mp (S.max'_mem hS)).2
    have hsub : S ⊆ univ.filter (· ≤ jStar) := fun k hk =>
      mem_filter.mpr ⟨mem_univ k, S.le_max' k hk⟩
    have hle_prefix :
        (∑ j ∈ S, P.A i j * (θ * x' j)) ≤ θ * prefixLoad P.A x' jStar i := by
      have hfactor :
          (∑ j ∈ S, P.A i j * (θ * x' j)) = θ * ∑ j ∈ S, P.A i j * x' j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ hθ0
      rw [prefixLoad_apply]
      exact sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg (P.A_nonneg i k) (hx' k)
    have hbound : θ * prefixLoad P.A x' jStar i ≤ θ * ((γ * β) * P.b i) :=
      mul_le_mul_of_nonneg_left (hjStar_pref i) hθ0
    linarith
  · rw [not_nonempty_iff_eq_empty] at hS
    rw [hS, sum_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg hθ0 hγ0) hβ0) (P.b_nonneg i)

/-- Remark 3 tradeoff theorem for `weightedSwitchingSol`: for $\theta \in (0, 1)$,
$\gamma \ge 0$, if $x^{\mathcal{O}}$ is $\alpha$-competitive and $\beta$-feasible, then
`P.weightedSwitchingSol θ γ β xO x'` is $(1 / \theta, \gamma \beta)$-consistent,
$(\alpha / (1 - \theta))$-robust, and $((1 + \theta \gamma) \beta)$-feasible. -/
theorem weightedSwitchingSol_isConsistentRobustFeasible (P : PackingProblem m n)
    {θ γ α β : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hγ : 0 ≤ γ)
    {xO x' : Fin n → ℝ} (hxO : P.IsCompetitiveFeasible α β xO) (hx' : 0 ≤ x') :
    P.IsConsistentRobustFeasible (1 / θ) (γ * β) (α / (1 - θ)) ((1 + θ * γ) * β) x'
      (P.weightedSwitchingSol θ γ β xO x') := by
  classical
  have hα : 0 < α := hxO.alpha_pos
  have hβ : 0 ≤ β := hxO.beta_nonneg
  have hxO_nonneg : 0 ≤ xO := hxO.isVFeasible.nonneg
  rw [isConsistentRobustFeasible_iff, isVFeasible_iff]
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  have hsol_nonneg : 0 ≤ P.weightedSwitchingSol θ γ β xO x' := by
    intro j
    simp only [weightedSwitchingSol_apply]
    split_ifs
    · exact add_nonneg (mul_nonneg (le_of_lt h1θ0) (hxO_nonneg j))
        (mul_nonneg (le_of_lt hθ0) (hx' j))
    · exact hxO_nonneg j
  have hsol_mem : P.weightedSwitchingSol θ γ β xO x' ∈ Set.Ici (0 : Fin n → ℝ) :=
    Set.mem_Ici.mpr hsol_nonneg
  refine ⟨one_div_pos.mpr hθ0, mul_nonneg hγ hβ, div_pos hα h1θ0,
    mul_nonneg (by positivity) hβ, ⟨hsol_nonneg, fun i => ?_⟩, ?_, fun hx'V => ?_⟩
  · have hle_add : P.weightedSwitchingSol θ γ β xO x' ≤ xO + P.weightedTrimmedAdvice θ γ β x' := by
      intro j
      simp only [Pi.add_apply, weightedSwitchingSol_apply, weightedTrimmedAdvice_apply]
      split_ifs
      · have : θ * xO j ≥ 0 := mul_nonneg (le_of_lt hθ0) (hxO_nonneg j)
        linarith
      · linarith
    have hmono :
        (P.A *ᵥ P.weightedSwitchingSol θ γ β xO x') i ≤
          (P.A *ᵥ (xO + P.weightedTrimmedAdvice θ γ β x')) i :=
      P.mulVec_mono hle_add i
    rw [mulVec_add, Pi.add_apply] at hmono
    have hO : (P.A *ᵥ xO) i ≤ β * P.b i := hxO.isVFeasible.mulVec_apply_le i
    have htrim : (P.A *ᵥ P.weightedTrimmedAdvice θ γ β x') i ≤ (θ * γ * β) * P.b i :=
      P.mulVec_weightedTrimmedAdvice_le (le_of_lt hθ0) hγ hβ hx' i
    linarith
  · have h1θ_mem : (1 - θ) • xO ∈ Set.Ici (0 : Fin n → ℝ) :=
      Set.mem_Ici.mpr fun j => mul_nonneg (le_of_lt h1θ0) (hxO_nonneg j)
    have hle : (1 - θ) • xO ≤ P.weightedSwitchingSol θ γ β xO x' := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, weightedSwitchingSol_apply]
      split_ifs
      · have : 0 ≤ θ * x' j := mul_nonneg (le_of_lt hθ0) (hx' j)
        linarith
      · have : 0 ≤ θ * xO j := mul_nonneg (le_of_lt hθ0) (hxO_nonneg j)
        linarith
    have hsmul : (1 - θ) * P.f xO ≤ P.f ((1 - θ) • xO) :=
      P.f_smul_ge hxO_nonneg (le_of_lt h1θ0) (by linarith)
    have hmono : P.f ((1 - θ) • xO) ≤ P.f (P.weightedSwitchingSol θ γ β xO x') :=
      P.f_mono h1θ_mem hsol_mem hle
    have honline : P.opt / α ≤ P.f xO := hxO.opt_div_le
    have hdiv : P.opt / (α / (1 - θ)) = (1 - θ) * (P.opt / α) := by
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
    rw [hdiv]
    calc
      (1 - θ) * (P.opt / α) ≤ (1 - θ) * P.f xO :=
        mul_le_mul_of_nonneg_left honline (le_of_lt h1θ0)
      _ ≤ P.f (P.weightedSwitchingSol θ γ β xO x') := hsmul.trans hmono
  · have hθ_mem : θ • x' ∈ Set.Ici (0 : Fin n → ℝ) :=
      Set.mem_Ici.mpr fun j => mul_nonneg (le_of_lt hθ0) (hx' j)
    have hle : θ • x' ≤ P.weightedSwitchingSol θ γ β xO x' := by
      intro j
      have hpref : P.IsPrefixFeasible (γ * β) x' j := P.isPrefixFeasible_of_isVFeasible hx'V j
      simp only [Pi.smul_apply, smul_eq_mul, weightedSwitchingSol_apply, hpref, ↓reduceIte]
      have : 0 ≤ (1 - θ) * xO j := mul_nonneg (le_of_lt h1θ0) (hxO_nonneg j)
      linarith
    have hsmul : θ * P.f x' ≤ P.f (θ • x') :=
      P.f_smul_ge hx' (le_of_lt hθ0) (le_of_lt hθ1)
    have hmono : P.f (θ • x') ≤ P.f (P.weightedSwitchingSol θ γ β xO x') :=
      P.f_mono hθ_mem hsol_mem hle
    have hdiv : P.f x' / (1 / θ) = θ * P.f x' := by
      rw [one_div, div_inv_eq_mul, mul_comm]
    rw [hdiv]
    exact hsmul.trans hmono

/-! ### Section 4: Post-Scaling Empirical Evaluation Metric -/

/-- The empirical constraint violation ratio $\max(1, \max_{i=1}^m (A x)_i / b_i)$. -/
noncomputable def violationRatio (P : PackingProblem m n) (x : Fin n → ℝ) : ℝ :=
  if h : (univ : Finset (Fin m)).Nonempty then
    max 1 (univ.sup' h fun i => (P.A *ᵥ x) i / P.b i)
  else 1

/-- The post-scaling feasible solution $\tilde{x} = \mathrm{violationRatio}(P, x)^{-1} \cdot x$. -/
noncomputable def scaleToFeasible (P : PackingProblem m n) (x : Fin n → ℝ) : Fin n → ℝ :=
  (P.violationRatio x)⁻¹ • x

theorem one_le_violationRatio (P : PackingProblem m n) (x : Fin n → ℝ) :
    1 ≤ P.violationRatio x := by
  unfold violationRatio
  split_ifs
  · exact le_max_left 1 _
  · exact le_refl 1

theorem violationRatio_pos (P : PackingProblem m n) (x : Fin n → ℝ) :
    0 < P.violationRatio x :=
  zero_lt_one.trans_le (P.one_le_violationRatio x)

theorem mulVec_le_violationRatio_mul (P : PackingProblem m n) (x : Fin n → ℝ) (i : Fin m) :
    (P.A *ᵥ x) i ≤ P.violationRatio x * P.b i := by
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨i, mem_univ i⟩
  rw [← div_le_iff₀ (P.b_pos i)]
  simp only [violationRatio, hne, ↓reduceDIte]
  exact (le_sup' (fun k => (P.A *ᵥ x) k / P.b k) (mem_univ i)).trans (le_max_right 1 _)

theorem isVFeasible_violationRatio (P : PackingProblem m n) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    P.IsVFeasible (P.violationRatio x) x :=
  IsVFeasible.mk' hx (P.mulVec_le_violationRatio_mul x)

theorem scaleToFeasible_isFeasible (P : PackingProblem m n) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    P.IsFeasible (P.scaleToFeasible x) :=
  P.isFeasible_inv_smul_of_isVFeasible (P.violationRatio_pos x) (P.isVFeasible_violationRatio hx)

theorem violationRatio_le_of_isVFeasible (P : PackingProblem m n) {V : ℝ} (hV : 1 ≤ V)
    {x : Fin n → ℝ} (hx : P.IsVFeasible V x) : P.violationRatio x ≤ V := by
  unfold violationRatio
  split_ifs with hne
  · exact max_le hV (sup'_le hne _ fun i _ =>
      (div_le_iff₀ (P.b_pos i)).mpr (hx.mulVec_apply_le i))
  · exact hV

theorem violationRatio_eq_one_of_isFeasible (P : PackingProblem m n)
    {x : Fin n → ℝ} (hx : P.IsFeasible x) : P.violationRatio x = 1 :=
  le_antisymm (P.violationRatio_le_of_isVFeasible (le_refl 1) hx.to_isVFeasible)
    (P.one_le_violationRatio x)

theorem f_scaleToFeasible_ge (P : PackingProblem m n) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    P.f x / P.violationRatio x ≤ P.f (P.scaleToFeasible x) :=
  P.f_inv_smul_ge (P.one_le_violationRatio x) hx

theorem f_scaleToFeasible_ge_of_isVFeasible (P : PackingProblem m n) {V : ℝ} (hV : 1 ≤ V)
    {x : Fin n → ℝ} (hx : P.IsVFeasible V x) :
    P.f x / V ≤ P.f (P.scaleToFeasible x) :=
  (div_le_div_of_nonneg_left (P.f_nonneg hx.nonneg) (P.violationRatio_pos x)
    (P.violationRatio_le_of_isVFeasible hV hx)).trans (P.f_scaleToFeasible_ge hx.nonneg)

/-- Post-scaling performance guarantee for the switching algorithm
(`arXiv_experiments.tex:9–10`). -/
theorem f_scaleToFeasible_switchingSol_ge (P : PackingProblem m n) {α β : ℝ} (hβ : 1 ≤ β)
    {xO x' : Fin n → ℝ} (hxO : P.IsCompetitiveFeasible α β xO) (hx' : 0 ≤ x') :
    let xSw := P.switchingSol β xO x'
    let xScaled := P.scaleToFeasible xSw
    P.IsFeasible xScaled ∧
      P.opt / (3 * α * β) ≤ P.f xScaled ∧
      (P.IsVFeasible β x' → P.f x' / (3 * β) ≤ P.f xScaled) := by
  dsimp only
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have h3β2 : 1 ≤ 3 * β / 2 := by linarith
  have h3β2_pos : 0 < 3 * β / 2 := by linarith
  have hsw_feas : P.IsVFeasible (3 * β / 2) (P.switchingSol β xO x') :=
    P.switchingSol_isVFeasible hβ0 hxO.isVFeasible hx'
  have hscaled_f :
      P.f (P.switchingSol β xO x') / (3 * β / 2) ≤
        P.f (P.scaleToFeasible (P.switchingSol β xO x')) :=
    P.f_scaleToFeasible_ge_of_isVFeasible h3β2 hsw_feas
  refine ⟨P.scaleToFeasible_isFeasible hsw_feas.nonneg, ?_, fun hx'V => ?_⟩
  · have hrob := P.f_switchingSol_ge_opt_div_two_mul hxO hx'
    have hdiv := div_le_div_of_nonneg_right hrob (le_of_lt h3β2_pos)
    have halg : P.opt / (3 * α * β) = (P.opt / (2 * α)) / (3 * β / 2) := by field_simp
    exact halg ▸ hdiv.trans hscaled_f
  · have hcons := P.f_switchingSol_ge_half_f_advice hxO.isVFeasible.nonneg hx'V
    have hdiv := div_le_div_of_nonneg_right hcons (le_of_lt h3β2_pos)
    have halg : P.f x' / (3 * β) = (P.f x' / 2) / (3 * β / 2) := by field_simp
    exact halg ▸ hdiv.trans hscaled_f

end PackingProblem

/-! ### Section 5: Concrete Non-Vacuity and Advice-Trimming Benchmark -/

/-- Concrete $2 \times 3$ strictly positive matrix $A$. -/
def benchmarkMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  fun i j => if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 2

/-- Strictly positive capacity vector $b = (4, 4)^\top$. -/
def benchmarkCap : Fin 2 → ℝ :=
  fun _ => 4

theorem benchmarkMatrix_nonneg (i : Fin 2) (j : Fin 3) : 0 ≤ benchmarkMatrix i j := by
  dsimp [benchmarkMatrix]
  split_ifs <;> norm_num

theorem benchmarkCap_pos (i : Fin 2) : 0 < benchmarkCap i := by
  dsimp [benchmarkCap]
  norm_num

theorem hasPositiveColEntry_benchmarkMatrix : HasPositiveColEntry benchmarkMatrix := by
  rw [hasPositiveColEntry_def]
  intro j
  refine ⟨0, ?_⟩
  dsimp [benchmarkMatrix]
  split_ifs <;> norm_num

/-- Concrete $2 \times 3$ packing LP benchmark. -/
def benchmarkProblem : PackingProblem 2 3 :=
  packingLPProblem benchmarkMatrix benchmarkCap benchmarkMatrix_nonneg benchmarkCap_pos

/-- Concrete $1$-competitive $1$-feasible solution $x^{\mathcal{O}} = (4/3, 4/3, 0)^\top$. -/
noncomputable def benchmarkOnlineSol : Fin 3 → ℝ :=
  fun j => if j = 2 then 0 else 4 / 3

/-- Concrete advice vector $x' = (2, 2, 0)^\top$ triggering advice trimming in round $1$. -/
def benchmarkAdvice : Fin 3 → ℝ :=
  fun j => if j = 2 then 0 else 2

/-- Joint non-vacuity and active advice-trimming witness on `benchmarkProblem`. -/
theorem benchmarkProblem_switching_witness :
    benchmarkProblem.IsPrefixFeasible 1 benchmarkAdvice 0 ∧
      ¬ benchmarkProblem.IsPrefixFeasible 1 benchmarkAdvice 1 ∧
      benchmarkProblem.IsCompetitiveFeasible 1 1 benchmarkOnlineSol ∧
      benchmarkProblem.IsConsistentRobustFeasible 2 1 2 (3 / 2) benchmarkAdvice
        (benchmarkProblem.switchingSol 1 benchmarkOnlineSol benchmarkAdvice) := by
  have hpref0 : benchmarkProblem.IsPrefixFeasible 1 benchmarkAdvice 0 := by
    rw [PackingProblem.isPrefixFeasible_iff]
    intro i
    have hfilter : (univ.filter (· ≤ (0 : Fin 3))) = {0} := by decide
    simp only [prefixLoad_apply, benchmarkProblem, packingLPProblem_A_apply,
      packingLPProblem_b_apply, hfilter, sum_singleton]
    fin_cases i <;>
      norm_num [benchmarkMatrix, benchmarkAdvice, benchmarkCap]
  have hnpref1 : ¬ benchmarkProblem.IsPrefixFeasible 1 benchmarkAdvice 1 := by
    intro h
    have h0 := (PackingProblem.isPrefixFeasible_iff _ _ _ _).mp h 0
    have hfilter : (univ.filter (· ≤ (1 : Fin 3))) = {0, 1} := by decide
    simp only [prefixLoad_apply, benchmarkProblem, packingLPProblem_A_apply,
      packingLPProblem_b_apply, hfilter, sum_pair (by decide : (0 : Fin 3) ≠ 1)] at h0
    norm_num [benchmarkMatrix, benchmarkAdvice, benchmarkCap] at h0
  have hxO_feas : benchmarkProblem.IsVFeasible 1 benchmarkOnlineSol := by
    refine PackingProblem.IsVFeasible.mk'
      (fun j => by dsimp [benchmarkOnlineSol]; split_ifs <;> norm_num) fun i => ?_
    change (∑ j : Fin 3, benchmarkProblem.A i j * benchmarkOnlineSol j) ≤ 1 * benchmarkProblem.b i
    simp only [benchmarkProblem, packingLPProblem_A_apply, packingLPProblem_b_apply,
      Fin.sum_univ_three]
    fin_cases i <;>
      norm_num [benchmarkMatrix, benchmarkOnlineSol, benchmarkCap]
  have hf_le : ∀ x, benchmarkProblem.IsFeasible x → benchmarkProblem.f x ≤ 8 / 3 := by
    intro x hx
    have h0 := hx.mulVec_apply_le 0
    have h1 := hx.mulVec_apply_le 1
    change (∑ j : Fin 3, benchmarkProblem.A 0 j * x j) ≤ benchmarkProblem.b 0 at h0
    change (∑ j : Fin 3, benchmarkProblem.A 1 j * x j) ≤ benchmarkProblem.b 1 at h1
    simp only [benchmarkProblem, packingLPProblem_A_apply, packingLPProblem_b_apply,
      Fin.sum_univ_three] at h0 h1
    norm_num [benchmarkMatrix, benchmarkCap] at h0 h1
    have hx2 : 0 ≤ x 2 := hx.nonneg 2
    have hobj : benchmarkProblem.f x = x 0 + x 1 + x 2 := by
      simp only [benchmarkProblem, packingLPProblem_f_apply, linearPackingObj_apply,
        Fin.sum_univ_three]
    linarith
  have hopt_le : benchmarkProblem.opt ≤ 8 / 3 := benchmarkProblem.opt_le hf_le
  have hf_xO : benchmarkProblem.f benchmarkOnlineSol = 8 / 3 := by
    simp only [benchmarkProblem, packingLPProblem_f_apply, linearPackingObj_apply,
      Fin.sum_univ_three]
    norm_num [benchmarkOnlineSol]
  have hxO_comp : benchmarkProblem.IsCompetitiveFeasible 1 1 benchmarkOnlineSol := by
    refine PackingProblem.IsCompetitiveFeasible.mk' zero_lt_one zero_le_one hxO_feas ?_
      fun x hx => ?_
    · rw [div_one, hf_xO]
      exact hopt_le
    · rw [div_one, hf_xO]
      exact hf_le x hx
  have hx'_nonneg : 0 ≤ benchmarkAdvice := fun j => by
    dsimp [benchmarkAdvice]
    split_ifs <;> norm_num
  have hmain := benchmarkProblem.switchingSol_isConsistentRobustFeasible hxO_comp hx'_nonneg
  have hmain' :
      benchmarkProblem.IsConsistentRobustFeasible 2 1 2 (3 / 2) benchmarkAdvice
        (benchmarkProblem.switchingSol 1 benchmarkOnlineSol benchmarkAdvice) := by
    convert hmain using 2 <;> norm_num
  exact ⟨hpref0, hnpref1, hxO_comp, hmain'⟩

end Papers.arxiv_2406_03574
