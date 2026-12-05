module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mauras, Divyarthi Mohan, Rebecca
   Reiffenhäuser, "Optimal Stopping with Interdependent Values", arXiv:2404.06293,
   https://arxiv.org/abs/2404.06293. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2404_06293.Defs
public import Papers.arxiv_2404_06293.ProphetHardness
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secretary Model: Core Infrastructure and Lemma 3

Random arrival orderings, consistent lexicographic `argmax` tie-breaking, uniform permutation and
subset expectations, harmonic-logarithm bounds, and Lemma 3 (`lem:secretary_stopping`) from
Section 4 of Simon Mauras, Divyarthi Mohan, and Rebecca Reiffenhäuser,
*Optimal Stopping with Interdependent Values* (`arXiv:2404.06293`).

## Main definitions

- `arrivedSet`, `arrivedPrefix`: sets of agents arriving on or before a given step.
- `relabelSignal`, `relabelVal`: relabeled signals and valuations under arrival ordering `σ`
  (`main.tex:545`).
- `bestBy`: deterministic `argmax` selector on nonempty subsets breaking ties by agent identity.
- `bestStoppingTime`: stopping rule of Lemma 3 (`main.tex:478-482`) skipping `k` agents and
  stopping at the first `t` (0-indexed, `k ≤ t.val`) with `σ t = best (arrivedSet σ t)`.
- `uniformEquivExpect`, `uniformPermExpect`, `uniformSubsetExpect`: exact expectations over
  uniform arrival orderings and uniform `k`-element subsets.

## Main results

- `secretaryStopping_condProb`: Lemma 3 (`lem:secretary_stopping`, `main.tex:477-518`), showing
  `Pr[T = t | A_t = S] = k / (t (t - 1))` (in 1-indexed time `t₁ = t + 1`) for `1 ≤ k < t₁ ≤ n`.
- `secretaryStopping_k_zero_t_one_counterexample`: counterexample to the literal `k = 0, t = 1`
  boundary case of Lemma 3 (`Pr[T = 1 | A_1 = {0}] = 1 ≠ 0 / (1 * 0)`).
- `secretaryStopping_expect_mul` and `uniformEquivExpect_arrivedSet`: expectation factorization
  and subset-expectation reduction used in Theorems 4, 5, and 6.
- `uniformSubsetExpect_filter_mem`: conditioning `uniformSubsetExpect` on `a⋆ ∈ S` multiplies by
  `m / n`.
- `log_div_le_sum_Ico_inv`: elementary harmonic-sum lower bound `ln(b / a) ≤ ∑_{j=a}^{b-1} 1/j`.
-/

public section

namespace Papers.arxiv_2404_06293

open scoped NNReal

/-! ### Arrival sets, relabeling, and consistent `argmax` -/

/-- The set `A_{t+1} = {σ 0, ..., σ t}` of agents who have arrived by 0-indexed step `t`. -/
@[expose]
public def arrivedSet {n : ℕ} {α : Type*} [DecidableEq α] (σ : Fin n ≃ α) (t : Fin n) :
    Finset α :=
  (Finset.Iic t).image σ

/-- The set `A_m = {σ j | j < m}` of the first `m` arriving agents. -/
@[expose]
public def arrivedPrefix {n : ℕ} {α : Type*} [DecidableEq α] (σ : Fin n ≃ α) (m : ℕ) :
    Finset α :=
  (Finset.univ.filter fun j : Fin n ↦ j.val < m).image σ

/-- Membership characterization for `arrivedSet`. -/
@[simp]
public theorem mem_arrivedSet {n : ℕ} {α : Type*} [DecidableEq α] (σ : Fin n ≃ α) (t : Fin n)
    (a : α) :
    a ∈ arrivedSet σ t ↔ σ.symm a ≤ t := by
  simp only [arrivedSet, Finset.mem_image, Finset.mem_Iic]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro h
    exact ⟨σ.symm a, h, σ.apply_symm_apply a⟩

/-- Membership characterization for `arrivedPrefix`. -/
@[simp]
public theorem mem_arrivedPrefix {n : ℕ} {α : Type*} [DecidableEq α] (σ : Fin n ≃ α) (m : ℕ)
    (a : α) :
    a ∈ arrivedPrefix σ m ↔ (σ.symm a).val < m := by
  simp only [arrivedPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro h
    exact ⟨σ.symm a, h, σ.apply_symm_apply a⟩

/-- `arrivedPrefix σ 0` is empty. -/
@[simp]
public theorem arrivedPrefix_zero {n : ℕ} {α : Type*} [DecidableEq α] (σ : Fin n ≃ α) :
    arrivedPrefix σ 0 = ∅ := by
  ext a
  simp

/-- `arrivedPrefix σ n` is all of `Finset.univ` when `Fintype α`. -/
@[simp]
public theorem arrivedPrefix_self {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (σ : Fin n ≃ α) :
    arrivedPrefix σ n = Finset.univ := by
  ext a
  simp [(σ.symm a).isLt]

/-- `arrivedSet σ t` is always nonempty (contains `σ t`). -/
public theorem arrivedSet_nonempty {n : ℕ} {α : Type*} [DecidableEq α] (σ : Fin n ≃ α)
    (t : Fin n) : (arrivedSet σ t).Nonempty :=
  ⟨σ t, Finset.mem_image.mpr ⟨t, Finset.mem_Iic.mpr le_rfl, rfl⟩⟩

/-- `arrivedSet σ t` has cardinality `t.val + 1`. -/
public theorem card_arrivedSet {n : ℕ} {α : Type*} [DecidableEq α] (σ : Fin n ≃ α) (t : Fin n) :
    (arrivedSet σ t).card = t.val + 1 := by
  rw [arrivedSet, Finset.card_image_of_injective _ σ.injective, Fin.card_Iic]

/-- `arrivedPrefix σ m` has cardinality `m` for `m ≤ n`. -/
public theorem card_arrivedPrefix {n : ℕ} {α : Type*} [DecidableEq α] (σ : Fin n ≃ α) {m : ℕ}
    (hm : m ≤ n) : (arrivedPrefix σ m).card = m := by
  rw [arrivedPrefix, Finset.card_image_of_injective _ σ.injective]
  have hbij : (Finset.univ.filter fun j : Fin n ↦ j.val < m).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ ↦ ⟨⟨k.val, k.isLt.trans_le hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
  simpa using hbij

/-- `arrivedSet σ t` equals `arrivedPrefix σ (t.val + 1)`. -/
public theorem arrivedSet_eq_arrivedPrefix {n : ℕ} {α : Type*} [DecidableEq α] (σ : Fin n ≃ α)
    (t : Fin n) : arrivedSet σ t = arrivedPrefix σ (t.val + 1) := by
  unfold arrivedSet arrivedPrefix
  congr 1
  ext j
  simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

/-- Signal profile relabeled by arrival order `σ`: agent arriving at `i` has signal `s (σ i)`
(`main.tex:545`). -/
@[expose]
public def relabelSignal {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : SignalProfile (Fin n)) :
    SignalProfile (Fin n) :=
  fun i ↦ s (σ i)

/-- Valuation functions relabeled by arrival order `σ` (`main.tex:545`). -/
@[expose]
public def relabelVal {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → Valuation (Fin n)) :
    Fin n → Valuation (Fin n) :=
  fun i s' ↦ v (σ i) (fun a ↦ s' (σ.symm a))

/-- Relabeled valuation evaluated on a subset `J` of arrival times equals the original valuation of
agent `σ i` evaluated on the arrived subset `J.image σ` (`main.tex:545`). -/
public theorem relabelVal_restrictSignal {n : ℕ} (σ : Equiv.Perm (Fin n))
    (v : Fin n → Valuation (Fin n)) (s : SignalProfile (Fin n)) (i : Fin n) (J : Finset (Fin n)) :
    relabelVal σ v i (restrictSignal (relabelSignal σ s) J) =
      v (σ i) (restrictSignal s (J.image σ)) := by
  unfold relabelVal relabelSignal
  congr 1
  ext a
  by_cases ha : σ.symm a ∈ J
  · have himg : a ∈ J.image σ := Finset.mem_image.mpr ⟨σ.symm a, ha, σ.apply_symm_apply a⟩
    simp [ha, himg]
  · have himg : a ∉ J.image σ := by
      intro h
      rcases Finset.mem_image.mp h with ⟨j, hj, hja⟩
      exact ha (hja ▸ (by simpa using hj))
    simp [ha, himg]

/-- Relabeling preserves monotonicity of valuations. -/
public theorem relabelVal_mono {n : ℕ} (σ : Equiv.Perm (Fin n)) {v : Fin n → Valuation (Fin n)}
    (hmono : ∀ a, Monotone (v a)) (i : Fin n) : Monotone (relabelVal σ v i) := by
  intro s₁ s₂ hle
  exact hmono (σ i) fun a ↦ hle (σ.symm a)

/-- Relabeling preserves single crossing. -/
public theorem relabelVal_singleCrossing {n : ℕ} (σ : Equiv.Perm (Fin n))
    {v : Fin n → Valuation (Fin n)} (hsc : IsSingleCrossing v) :
    IsSingleCrossing (relabelVal σ v) := by
  intro i j s z hsz
  have h := hsc (σ i) (σ j) (fun a ↦ s (σ.symm a)) z (by simpa using hsz)
  have hupd : (fun a ↦ Function.update s i z (σ.symm a)) =
      Function.update (fun a ↦ s (σ.symm a)) (σ i) z := by
    ext a
    by_cases ha : a = σ i
    · subst ha; simp
    · have hne : σ.symm a ≠ i := fun heq ↦ ha (by rw [← heq, σ.apply_symm_apply])
      simp [ha, hne]
  simpa [relabelVal, hupd] using h

/-- Deterministic `argmax` selector on nonempty finite subsets of a linearly ordered type `α`,
breaking ties by largest agent identity `a : α`. -/
public noncomputable def bestBy {α : Type*} [LinearOrder α] (score : α → ℝ≥0) (S : Finset α)
    (hS : S.Nonempty) : α :=
  let m := S.sup score
  let M := S.filter fun a ↦ score a = m
  M.max' (by
    obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := Finset.exists_mem_eq_sup S hS score
    exact ⟨a₀, Finset.mem_filter.mpr ⟨ha₀_mem, ha₀_eq.symm⟩⟩)

/-- `bestBy score S hS` belongs to `S`. -/
public theorem bestBy_mem {α : Type*} [LinearOrder α] (score : α → ℝ≥0) (S : Finset α)
    (hS : S.Nonempty) : bestBy score S hS ∈ S := by
  classical
  unfold bestBy
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

/-- Every element of `S` has score at most `score (bestBy score S hS)`. -/
public theorem le_score_bestBy {α : Type*} [LinearOrder α] (score : α → ℝ≥0) {S : Finset α}
    (hS : S.Nonempty) {b : α} (hb : b ∈ S) : score b ≤ score (bestBy score S hS) := by
  classical
  let m := S.sup score
  let M := S.filter fun a ↦ score a = m
  have hM : M.Nonempty := by
    obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := Finset.exists_mem_eq_sup S hS score
    exact ⟨a₀, Finset.mem_filter.mpr ⟨ha₀_mem, ha₀_eq.symm⟩⟩
  have hbest_eq : bestBy score S hS = M.max' hM := rfl
  rw [hbest_eq]
  have hmax : score (M.max' hM) = m := (Finset.mem_filter.mp (Finset.max'_mem M hM)).2
  rw [hmax]
  exact Finset.le_sup hb

/-- Lexicographic characterization of `bestBy`: `a = bestBy score S hS` iff `a ∈ S` and for every
other `b ∈ S`, either `score b < score a` or (`score b = score a` and `b < a`). -/
public theorem eq_bestBy_iff {α : Type*} [LinearOrder α] (score : α → ℝ≥0) {S : Finset α}
    (hS : S.Nonempty) {a : α} :
    a = bestBy score S hS ↔
      a ∈ S ∧ ∀ b ∈ S, b ≠ a → score b < score a ∨ (score b = score a ∧ b < a) := by
  classical
  let m := S.sup score
  let M := S.filter fun x ↦ score x = m
  have hM : M.Nonempty := by
    obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := Finset.exists_mem_eq_sup S hS score
    exact ⟨a₀, Finset.mem_filter.mpr ⟨ha₀_mem, ha₀_eq.symm⟩⟩
  have hbest_eq : bestBy score S hS = M.max' hM := rfl
  rw [hbest_eq]
  constructor
  · rintro rfl
    have hmem := Finset.mem_filter.mp (Finset.max'_mem M hM)
    refine ⟨hmem.1, fun b hb hne ↦ ?_⟩
    have hle : score b ≤ m := Finset.le_sup hb
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (hmem.2.symm ▸ hlt)
    · right
      refine ⟨heq.trans hmem.2.symm, ?_⟩
      have hbM : b ∈ M := Finset.mem_filter.mpr ⟨hb, heq⟩
      exact lt_of_le_of_ne (Finset.le_max' M b hbM) hne
  · rintro ⟨haS, hdom⟩
    have ha_val : score a = m := by
      refine le_antisymm (Finset.le_sup haS) (Finset.sup_le fun b hb ↦ ?_)
      by_cases hba : b = a
      · subst hba; exact le_rfl
      · rcases hdom b hb hba with hlt | ⟨heq, -⟩
        · exact hlt.le
        · exact heq.le
    have haM : a ∈ M := Finset.mem_filter.mpr ⟨haS, ha_val⟩
    refine le_antisymm (Finset.le_max' M a haM) (Finset.max'_le M _ _ fun b hb ↦ ?_)
    by_cases hba : b = a
    · subst hba; exact le_rfl
    · have hb_mem := Finset.mem_filter.mp hb
      rcases hdom b hb_mem.1 hba with hlt | ⟨-, hlt⟩
      · exact absurd (hb_mem.2.trans ha_val.symm) (ne_of_lt hlt)
      · exact hlt.le

/-- When `score` takes pairwise distinct values on `S`, `a = bestBy score S hS` reduces to strict
dominance `∀ b ∈ S, b ≠ a → score b < score a`. -/
public theorem eq_bestBy_iff_of_injOn {α : Type*} [LinearOrder α] {score : α → ℝ≥0}
    {S : Finset α} (hS : S.Nonempty) (hinj : Set.InjOn score (S : Set α)) {a : α} :
    a = bestBy score S hS ↔ a ∈ S ∧ ∀ b ∈ S, b ≠ a → score b < score a := by
  rw [eq_bestBy_iff]
  constructor
  · rintro ⟨ha, hdom⟩
    refine ⟨ha, fun b hb hne ↦ ?_⟩
    rcases hdom b hb hne with hlt | ⟨heq, -⟩
    · exact hlt
    · exact absurd (hinj hb ha heq) hne
  · rintro ⟨ha, hdom⟩
    exact ⟨ha, fun b hb hne ↦ Or.inl (hdom b hb hne)⟩

/-! ### Uniform expectations over bijections and subsets -/

/-- Exact expectation of `f` over a uniformly random arrival bijection `σ : Fin n ≃ α`. -/
public noncomputable def uniformEquivExpect {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (f : (Fin n ≃ α) → ℝ) : ℝ :=
  (∑ σ : Fin n ≃ α, f σ) / (Nat.factorial n : ℝ)

/-- Exact expectation of `f` over a uniformly random arrival permutation `σ : Equiv.Perm (Fin n)`.
-/
public noncomputable abbrev uniformPermExpect {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  uniformEquivExpect f

/-- Exact expectation of `g` over a uniformly random `k`-element subset of `U`. -/
public noncomputable def uniformSubsetExpect {α : Type*} (U : Finset α) (k : ℕ)
    (g : Finset α → ℝ) : ℝ :=
  (∑ X ∈ U.powersetCard k, g X) / (Nat.choose U.card k : ℝ)

/-- Explicit sum-over-factorial formula for `uniformEquivExpect`. -/
public theorem uniformEquivExpect_eq {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (f : (Fin n ≃ α) → ℝ) :
    uniformEquivExpect f = (∑ σ : Fin n ≃ α, f σ) / (Nat.factorial n : ℝ) := by
  rfl

/-- Explicit sum-over-factorial formula for `uniformPermExpect`. -/
public theorem uniformPermExpect_eq {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) :
    uniformPermExpect f = (∑ σ : Equiv.Perm (Fin n), f σ) / (Nat.factorial n : ℝ) := by
  rfl

/-- Nonnegativity of `uniformEquivExpect`. -/
public theorem uniformEquivExpect_nonneg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {f : (Fin n ≃ α) → ℝ} (h : ∀ σ, 0 ≤ f σ) :
    0 ≤ uniformEquivExpect f := by
  unfold uniformEquivExpect
  exact div_nonneg (Finset.sum_nonneg fun σ _ ↦ h σ) (Nat.cast_nonneg _)

/-- Explicit sum-over-binomial formula for `uniformSubsetExpect`. -/
public theorem uniformSubsetExpect_eq {α : Type*} (U : Finset α) (k : ℕ)
    (g : Finset α → ℝ) :
    uniformSubsetExpect U k g = (∑ X ∈ U.powersetCard k, g X) / (Nat.choose U.card k : ℝ) := by
  rfl

/-- Nonnegativity of `uniformSubsetExpect`. -/
public theorem uniformSubsetExpect_nonneg {α : Type*} (U : Finset α) (k : ℕ)
    {g : Finset α → ℝ} (h : ∀ X ∈ U.powersetCard k, 0 ≤ g X) :
    0 ≤ uniformSubsetExpect U k g := by
  unfold uniformSubsetExpect
  exact div_nonneg (Finset.sum_nonneg fun X hX ↦ h X hX) (Nat.cast_nonneg _)

/-- Monotonicity of `uniformEquivExpect`. -/
public theorem uniformEquivExpect_mono {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {f g : (Fin n ≃ α) → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    uniformEquivExpect f ≤ uniformEquivExpect g := by
  unfold uniformEquivExpect
  gcongr
  exact h _

/-- Linearity (additivity) of `uniformEquivExpect`. -/
public theorem uniformEquivExpect_add {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (f g : (Fin n ≃ α) → ℝ) :
    uniformEquivExpect (fun σ ↦ f σ + g σ) = uniformEquivExpect f + uniformEquivExpect g := by
  unfold uniformEquivExpect
  rw [Finset.sum_add_distrib, add_div]

/-- Linearity (finite sum) of `uniformEquivExpect`. -/
public theorem uniformEquivExpect_sum {n : ℕ} {α ι : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (f : ι → (Fin n ≃ α) → ℝ) :
    uniformEquivExpect (fun σ ↦ ∑ i ∈ s, f i σ) = ∑ i ∈ s, uniformEquivExpect (f i) := by
  unfold uniformEquivExpect
  rw [Finset.sum_comm, Finset.sum_div]

/-- Constant scaling of `uniformEquivExpect`. -/
public theorem uniformEquivExpect_const_mul {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℝ) (f : (Fin n ≃ α) → ℝ) :
    uniformEquivExpect (fun σ ↦ c * f σ) = c * uniformEquivExpect f := by
  unfold uniformEquivExpect
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Expectation of a constant over `Fin n ≃ α` (when `Fintype.card α = n`) equals that constant. -/
public theorem uniformEquivExpect_const {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = n) (c : ℝ) :
    uniformEquivExpect (fun _ : Fin n ≃ α ↦ c) = c := by
  unfold uniformEquivExpect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv (Fintype.equivFinOfCardEq hcard).symm,
    Fintype.card_fin, nsmul_eq_mul]
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp

/-- Expectation of a constant over `Equiv.Perm (Fin n)` equals that constant. -/
public theorem uniformPermExpect_const {n : ℕ} (c : ℝ) :
    uniformPermExpect (fun _ : Equiv.Perm (Fin n) ↦ c) = c := by
  rw [uniformPermExpect, uniformEquivExpect_const (Fintype.card_fin n)]

/-- Monotonicity of `uniformSubsetExpect`. -/
public theorem uniformSubsetExpect_mono {α : Type*} (U : Finset α) (k : ℕ)
    {f g : Finset α → ℝ} (h : ∀ X ∈ U.powersetCard k, f X ≤ g X) :
    uniformSubsetExpect U k f ≤ uniformSubsetExpect U k g := by
  unfold uniformSubsetExpect
  gcongr with X hX
  exact h X hX

/-- Additivity of `uniformSubsetExpect`. -/
public theorem uniformSubsetExpect_add {α : Type*} (U : Finset α) (k : ℕ)
    (f g : Finset α → ℝ) :
    uniformSubsetExpect U k (fun X ↦ f X + g X) =
      uniformSubsetExpect U k f + uniformSubsetExpect U k g := by
  unfold uniformSubsetExpect
  rw [Finset.sum_add_distrib, add_div]

/-- Constant expectation under `uniformSubsetExpect` when `k ≤ U.card`. -/
public theorem uniformSubsetExpect_const {α : Type*} {U : Finset α} {k : ℕ}
    (hk : k ≤ U.card) (c : ℝ) :
    uniformSubsetExpect U k (fun _ ↦ c) = c := by
  unfold uniformSubsetExpect
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (Nat.choose U.card k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  field_simp

/-- Symmetry of uniform subset expectation under complementation `X ↦ U \ X`. -/
public theorem uniformSubsetExpect_sdiff {α : Type*} [DecidableEq α] (U : Finset α) {k : ℕ}
    (hk : k ≤ U.card) (g : Finset α → ℝ) :
    uniformSubsetExpect U k (fun X ↦ g (U \ X)) = uniformSubsetExpect U (U.card - k) g := by
  unfold uniformSubsetExpect
  rw [Nat.choose_symm hk]
  congr 1
  refine Finset.sum_bij (fun X _ ↦ U \ X) ?_ ?_ ?_ ?_
  · intro X hX
    rw [Finset.mem_powersetCard] at hX ⊢
    exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hX.1, hX.2]⟩
  · intro X₁ hX₁ X₂ hX₂ h
    rw [Finset.mem_powersetCard] at hX₁ hX₂
    have h1 := Finset.sdiff_sdiff_eq_self hX₁.1
    have h2 := Finset.sdiff_sdiff_eq_self hX₂.1
    rw [← h1, ← h2, h]
  · intro Y hY
    rw [Finset.mem_powersetCard] at hY
    refine ⟨U \ Y, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩,
      Finset.sdiff_sdiff_eq_self hY.1⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hY.1, hY.2]
    omega
  · intro X _; rfl

/-- Conditioning a uniform `m`-subset expectation on containing a fixed element `a ∈ U` extracts
a factor `m / |U|` and reduces to a uniform `(m - 1)`-subset of `U \ {a}` (`main.tex:568,790`). -/
public theorem uniformSubsetExpect_filter_mem {α : Type*} [DecidableEq α] {U : Finset α}
    {a : α} (ha : a ∈ U) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ U.card) (f : Finset α → ℝ) :
    uniformSubsetExpect U m (fun S ↦ if a ∈ S then f S else 0) =
      ((m : ℝ) / (U.card : ℝ)) *
        uniformSubsetExpect (U.erase a) (m - 1) (fun X ↦ f (insert a X)) := by
  unfold uniformSubsetExpect
  have hsum : ∑ S ∈ U.powersetCard m, (if a ∈ S then f S else 0) =
      ∑ X ∈ (U.erase a).powersetCard (m - 1), f (insert a X) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ ↦ S.erase a) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase a hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ h
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, h]
    · intro X hX
      rw [Finset.mem_powersetCard] at hX
      have haX : a ∉ X := fun h ↦ (Finset.notMem_erase a U) (hX.1 h)
      refine ⟨insert a X, ?_, Finset.erase_insert haX⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset ha (hX.1.trans (Finset.erase_subset a U)), ?_⟩,
        Finset.mem_insert_self a X⟩
      rw [Finset.card_insert_of_notMem haX, hX.2]
      omega
    · intro S hS
      rw [Finset.mem_filter] at hS
      rw [Finset.insert_erase hS.2]
  rw [hsum, Finset.card_erase_of_mem ha]
  have hchoose : U.card * Nat.choose (U.card - 1) (m - 1) = m * Nat.choose U.card m := by
    obtain ⟨n', hn'⟩ : ∃ n', U.card = n' + 1 := ⟨U.card - 1, by omega⟩
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hn', hm']
    simp only [Nat.add_sub_cancel]
    have h := Nat.add_one_mul_choose_eq n' m'
    linarith
  have hchooseR : (U.card : ℝ) * (Nat.choose (U.card - 1) (m - 1) : ℝ) =
      (m : ℝ) * (Nat.choose U.card m : ℝ) := by exact_mod_cast hchoose
  have hpos1 : (0 : ℝ) < (Nat.choose U.card m : ℝ) := by exact_mod_cast Nat.choose_pos hmn
  have hpos2 : (0 : ℝ) < (Nat.choose (U.card - 1) (m - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m - 1 ≤ U.card - 1 by omega)
  have hposU : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card by omega)
  field_simp
  calc (∑ X ∈ (U.erase a).powersetCard (m - 1), f (insert a X)) * (U.card : ℝ) *
        (Nat.choose (U.card - 1) (m - 1) : ℝ)
      = (∑ X ∈ (U.erase a).powersetCard (m - 1), f (insert a X)) *
          ((U.card : ℝ) * (Nat.choose (U.card - 1) (m - 1) : ℝ)) := by ring
    _ = (∑ X ∈ (U.erase a).powersetCard (m - 1), f (insert a X)) *
          ((m : ℝ) * (Nat.choose U.card m : ℝ)) := by rw [hchooseR]
    _ = (∑ X ∈ (U.erase a).powersetCard (m - 1), f (insert a X)) * (Nat.choose U.card m : ℝ) *
          (m : ℝ) := by ring

/-! ### Lemma 3: Secretary stopping time conditional probability -/

/-- Stopping time of the general secretary rule of Lemma 3 (`lem:secretary_stopping`,
`main.tex:478-482`): skip the first `k` arrivals (`t.val < k`) and stop at the first `t` with
`k ≤ t.val` and `σ t = best (arrivedSet σ t)`. -/
public def bestStoppingTime {n : ℕ} {α : Type*} [DecidableEq α] (k : ℕ)
    (best : (S : Finset α) → S.Nonempty → α) (σ : Fin n ≃ α) : Option (Fin n) :=
  firstIndex fun t : Fin n ↦
    decide (k ≤ t.val ∧ σ t = best (arrivedSet σ t) (arrivedSet_nonempty σ t))

/-- Characterization of `bestStoppingTime k best σ = some t`. -/
public theorem bestStoppingTime_eq_some_iff {n : ℕ} {α : Type*} [DecidableEq α] (k : ℕ)
    (best : (S : Finset α) → S.Nonempty → α) (σ : Fin n ≃ α) (t : Fin n) :
    bestStoppingTime k best σ = some t ↔
      (k ≤ t.val ∧ σ t = best (arrivedSet σ t) (arrivedSet_nonempty σ t)) ∧
      ∀ j < t, ¬ (k ≤ j.val ∧ σ j = best (arrivedSet σ j) (arrivedSet_nonempty σ j)) := by
  unfold bestStoppingTime
  rw [firstIndex_eq_some_iff]
  simp

/-- Predicate that a prefix ordering `f : Fin m ≃ S` never stops at any step `j ≥ k`. -/
private def Survives {α : Type*} [DecidableEq α] (k : ℕ)
    (best : (S : Finset α) → S.Nonempty → α) {m : ℕ} (S : Finset α) (f : Fin m ≃ S) : Prop :=
  ∀ j : Fin m, k ≤ j.val →
    (f j).1 ≠ best ((Finset.Iic j).image (fun i ↦ (f i).1))
      ⟨(f j).1, Finset.mem_image.mpr ⟨j, Finset.mem_Iic.mpr le_rfl, rfl⟩⟩

/-- Canonical decomposition of bijections `Fin (m + 1) ≃ S` by the image of `Fin.last m`. -/
private def equivSplitLast {α : Type*} [DecidableEq α] {m : ℕ} (S : Finset α) :
    (Fin (m + 1) ≃ S) ≃ Σ a : S, (Fin m ≃ S.erase a.1) where
  toFun f :=
    ⟨f (Fin.last m),
      { toFun := fun j ↦
          ⟨(f j.castSucc).1, Finset.mem_erase.mpr ⟨fun h ↦
            Fin.castSucc_ne_last j (f.injective (Subtype.ext h)), (f j.castSucc).2⟩⟩
        invFun := fun x ↦
          let i := f.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩
          have hi : i ≠ Fin.last m := fun h ↦ by
            have h1 : f i = f (Fin.last m) := congrArg f h
            simp only [i, Equiv.apply_symm_apply] at h1
            exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h1)
          i.castPred hi
        left_inv := fun j ↦ by
          apply Fin.ext
          change (f.symm ⟨(f j.castSucc).1, (f j.castSucc).2⟩).val = j.val
          simp
        right_inv := fun x ↦ by
          apply Subtype.ext
          simp only [Fin.castSucc_castPred]
          exact congrArg Subtype.val (f.apply_symm_apply ⟨x.1, Finset.mem_of_mem_erase x.2⟩) }⟩
  invFun p :=
    { toFun := Fin.lastCases p.1 (fun j ↦ ⟨(p.2 j).1, Finset.mem_of_mem_erase (p.2 j).2⟩)
      invFun := fun y ↦
        if h : y = p.1 then Fin.last m
        else (p.2.symm ⟨y.1, Finset.mem_erase.mpr ⟨fun heq ↦ h (Subtype.ext heq), y.2⟩⟩).castSucc
      left_inv := fun j ↦ by
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i
          have hne : (⟨(p.2 i).1, Finset.mem_of_mem_erase (p.2 i).2⟩ : S) ≠ p.1 := fun h ↦
            (Finset.mem_erase.mp (p.2 i).2).1 (congrArg Subtype.val h)
          simp [hne]
      right_inv := fun y ↦ by
        by_cases h : y = p.1
        · subst h; simp
        · simp [h] }
  left_inv := fun f ↦ by
    ext j
    refine Fin.lastCases ?_ ?_ j <;> simp
  right_inv := fun ⟨a, g⟩ ↦ by
    refine Sigma.ext (by simp) ?_
    have heq_equiv : ∀ {s₁ s₂ : Finset α} (_hs : s₁ = s₂)
        (e₁ : Fin m ≃ s₁) (e₂ : Fin m ≃ s₂),
        (∀ j, HEq (e₁ j) (e₂ j)) → HEq e₁ e₂ := by
      rintro s₁ _ rfl e₁ e₂ h
      exact heq_of_eq (Equiv.ext fun j ↦ eq_of_heq (h j))
    refine heq_equiv (by simp) _ _ fun j ↦ ?_
    have heq_sub : ∀ {s₁ s₂ : Finset α} (_hs : s₁ = s₂) (x : s₁) (y : s₂),
        x.1 = y.1 → HEq x y := by
      rintro s₁ _ rfl ⟨x, hx⟩ ⟨y, hy⟩ hxy
      subst hxy
      rfl
    exact heq_sub (by simp) _ _ (by simp)

/-- Counting surviving prefix orderings: for `1 ≤ k ≤ m` and `S.card = m`, exactly `k * (m - 1)!`
bijections `Fin m ≃ S` survive steps `k, ..., m - 1` (`main.tex:494`). -/
private theorem card_surviving_equivs {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (best : (S : Finset α) → S.Nonempty → α) (hbest : ∀ S hS, best S hS ∈ S) :
    ∀ (m : ℕ), k ≤ m → ∀ (S : Finset α), S.card = m →
      (@Finset.filter (Fin m ≃ S) (fun f ↦ Survives k best S f)
        (Classical.decPred _) Finset.univ).card = k * Nat.factorial (m - 1) := by
  classical
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro S hS
    have hall : (Finset.univ.filter fun f : Fin k ≃ S ↦ Survives k best S f) = Finset.univ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro j hj
      exact absurd hj (not_le.mpr j.isLt)
    rw [hall, Finset.card_univ]
    have hcardS : Fintype.card S = k := by rw [Fintype.card_coe, hS]
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hcardS).symm, Fintype.card_fin]
    cases k with
    | zero => omega
    | succ k' => simp [Nat.factorial_succ]
  | succ m hm ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let b := best S hSne
    have hbS : b ∈ S := hbest S hSne
    -- Characterize survival through `equivSplitLast S`.
    have hsurv_iff : ∀ f : Fin (m + 1) ≃ S,
        Survives k best S f ↔
          (equivSplitLast S f).1.1 ≠ b ∧
          Survives k best (S.erase (equivSplitLast S f).1.1) (equivSplitLast S f).2 := by
      intro f
      have himg_last : (Finset.Iic (Fin.last m)).image (fun i : Fin (m + 1) ↦ (f i).1) = S := by
        ext x
        simp only [Finset.mem_image, Finset.mem_Iic, Fin.le_last, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (f i).2
        · intro hx; exact ⟨f.symm ⟨x, hx⟩, congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩)⟩
      have himg_cast : ∀ j : Fin m,
          (Finset.Iic j).image (fun i : Fin m ↦ ((equivSplitLast S f).2 i).1) =
            (Finset.Iic j.castSucc).image (fun i : Fin (m + 1) ↦ (f i).1) := by
        intro j
        ext x
        simp only [Finset.mem_image, Finset.mem_Iic]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i.castSucc, Fin.castSucc_le_castSucc_iff.mpr hi, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          have hine : i ≠ Fin.last m := ne_of_lt (hi.trans_lt (Fin.castSucc_lt_last j))
          refine ⟨i.castPred hine, ?_, ?_⟩
          · rw [← Fin.castSucc_le_castSucc_iff, Fin.castSucc_castPred]; exact hi
          · change (f (i.castPred hine).castSucc).1 = (f i).1
            rw [Fin.castSucc_castPred]
      constructor
      · intro hsurv
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have hlast := hsurv (Fin.last m) (by simp; omega)
          simpa [equivSplitLast, himg_last, b] using hlast
        · have hj' := hsurv j.castSucc (by simpa using hj)
          change (f j.castSucc).1 ≠ _
          simpa only [himg_cast j] using hj'
      · rintro ⟨hne_b, hsub⟩ j
        refine Fin.lastCases ?_ ?_ j
        · intro _
          simpa [equivSplitLast, himg_last, b] using hne_b
        · intro j₀ hj₀
          have hj₀' : k ≤ j₀.val := by simpa using hj₀
          have hstep := hsub j₀ hj₀'
          change (f j₀.castSucc).1 ≠ _ at hstep
          simpa only [himg_cast j₀] using hstep
    have hcard_eq :
        (Finset.univ.filter fun f : Fin (m + 1) ≃ S ↦ Survives k best S f).card =
        (Finset.univ.filter fun p : (Σ a : S, (Fin m ≃ S.erase a.1)) ↦
          p.1.1 ≠ b ∧ Survives k best (S.erase p.1.1) p.2).card := by
      refine Finset.card_bij (fun f _ ↦ equivSplitLast S f) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨Finset.mem_univ _, (hsurv_iff f).mp hf.2⟩
      · intro f₁ _ f₂ _ h; exact (equivSplitLast S).injective h
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨(equivSplitLast S).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (equivSplitLast S).apply_symm_apply p⟩
        rw [hsurv_iff, (equivSplitLast S).apply_symm_apply]
        exact hp.2
    rw [hcard_eq]
    have hsigma :
        (Finset.univ.filter fun p : (Σ a : S, (Fin m ≃ S.erase a.1)) ↦
          p.1.1 ≠ b ∧ Survives k best (S.erase p.1.1) p.2).card =
        ∑ a ∈ (Finset.univ : Finset S).filter (fun a : S ↦ a.1 ≠ b),
          (Finset.univ.filter fun g : Fin m ≃ S.erase a.1 ↦
            Survives k best (S.erase a.1) g).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ p) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩⟩
      · intro _ _ _ _ h; exact h
      · intro p hp
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.2, hp.2.2⟩, rfl⟩
    rw [hsigma]
    have hterm : ∀ a : S, a ∈ (Finset.univ : Finset S).filter (fun a : S ↦ a.1 ≠ b) →
        (Finset.univ.filter fun g : Fin m ≃ S.erase a.1 ↦ Survives k best (S.erase a.1) g).card =
          k * Nat.factorial (m - 1) := by
      intro a _
      exact ih (S.erase a.1) (by rw [Finset.card_erase_of_mem a.2, hS]; omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hcard_filter : ((Finset.univ : Finset S).filter (fun a : S ↦ a.1 ≠ b)).card = m := by
      have hbij : ((Finset.univ : Finset S).filter (fun a : S ↦ a.1 ≠ b)).card =
          (S.erase b).card := by
        refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter] at ha
          exact Finset.mem_erase.mpr ⟨ha.2, a.2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro x hx
          rw [Finset.mem_erase] at hx
          exact ⟨⟨x, hx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, rfl⟩
      rw [hbij, Finset.card_erase_of_mem hbS, hS]
      omega
    rw [hcard_filter, Nat.add_sub_cancel]
    have hm1 : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hm1, Nat.factorial_succ]
    rw [← hm1]
    ring

/-- Splitting bijections `Fin n ≃ α` with `arrivedSet σ t = S` into prefix and suffix bijections. -/
private def equivSplitPrefix {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (t : Fin n)
    (S : Finset α) :
    {σ : Fin n ≃ α // arrivedSet σ t = S} ≃
      (Fin (t.val + 1) ≃ S) × (Fin (n - (t.val + 1)) ≃ (Sᶜ : Finset α)) where
  toFun σ :=
    ( { toFun := fun i ↦
          ⟨σ.1 ⟨i.val, by omega⟩, by
            have hmem : σ.1 ⟨i.val, by omega⟩ ∈ arrivedSet σ.1 t :=
              Finset.mem_image.mpr ⟨⟨i.val, by omega⟩,
                Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp; omega)), rfl⟩
            exact Eq.mp (congrArg (fun T ↦ σ.1 ⟨i.val, by omega⟩ ∈ T) σ.2) hmem⟩
        invFun := fun x ↦
          let j := σ.1.symm x.1
          have hj : j.val < t.val + 1 := by
            have hx : x.1 ∈ arrivedSet σ.1 t := σ.2.symm ▸ x.2
            rcases Finset.mem_image.mp hx with ⟨j', hj', hjeq⟩
            have : j = j' := σ.1.injective (by simp [j, hjeq])
            rw [this]
            have hle : j'.val ≤ t.val := Fin.le_def.mp (Finset.mem_Iic.mp hj')
            omega
          ⟨j.val, hj⟩
        left_inv := fun i ↦ by
          apply Fin.ext
          change (σ.1.symm (σ.1 ⟨i.val, _⟩)).val = i.val
          simp
        right_inv := fun x ↦ by
          apply Subtype.ext
          change σ.1 ⟨(σ.1.symm x.1).val, _⟩ = x.1
          simp },
      { toFun := fun i ↦
          ⟨σ.1 ⟨t.val + 1 + i.val, by omega⟩, Finset.mem_compl.mpr fun h ↦ by
            have h' : σ.1 ⟨t.val + 1 + i.val, by omega⟩ ∈ arrivedSet σ.1 t := σ.2.symm ▸ h
            rcases Finset.mem_image.mp h' with ⟨j, hj, hjeq⟩
            have hje : j = ⟨t.val + 1 + i.val, by omega⟩ := σ.1.injective hjeq
            have hle : j.val ≤ t.val := Fin.le_def.mp (Finset.mem_Iic.mp hj)
            rw [hje] at hle
            dsimp at hle
            omega⟩
        invFun := fun y ↦
          let j := σ.1.symm y.1
          have hj : t.val + 1 ≤ j.val := by
            by_contra hlt
            push Not at hlt
            have hy : y.1 ∈ arrivedSet σ.1 t :=
              Finset.mem_image.mpr ⟨j, Finset.mem_Iic.mpr (Fin.le_def.mpr (by omega)),
                σ.1.apply_symm_apply y.1⟩
            rw [σ.2] at hy
            exact (Finset.mem_compl.mp y.2) hy
          ⟨j.val - (t.val + 1), by omega⟩
        left_inv := fun i ↦ by
          apply Fin.ext
          change (σ.1.symm (σ.1 ⟨t.val + 1 + i.val, _⟩)).val - (t.val + 1) = i.val
          simp
        right_inv := fun y ↦ by
          apply Subtype.ext
          have hj : t.val + 1 ≤ (σ.1.symm y.1).val := by
            by_contra hlt
            push Not at hlt
            have hy : y.1 ∈ arrivedSet σ.1 t :=
              Finset.mem_image.mpr ⟨σ.1.symm y.1, Finset.mem_Iic.mpr (Fin.le_def.mpr (by omega)),
                σ.1.apply_symm_apply y.1⟩
            rw [σ.2] at hy
            exact (Finset.mem_compl.mp y.2) hy
          have hfin : (⟨t.val + 1 + ((σ.1.symm y.1).val - (t.val + 1)), by omega⟩ : Fin n) =
              σ.1.symm y.1 := Fin.ext (by dsimp; omega)
          change σ.1 ⟨t.val + 1 + ((σ.1.symm y.1).val - (t.val + 1)), _⟩ = y.1
          rw [hfin]
          exact σ.1.apply_symm_apply y.1 } )
  invFun p :=
    ⟨ { toFun := fun j ↦
          if h : j.val < t.val + 1 then (p.1 ⟨j.val, h⟩).1
          else (p.2 ⟨j.val - (t.val + 1), by omega⟩).1
        invFun := fun a ↦
          if h : a ∈ S then ⟨(p.1.symm ⟨a, h⟩).val, by omega⟩
          else ⟨t.val + 1 + (p.2.symm ⟨a, Finset.mem_compl.mpr h⟩).val, by omega⟩
        left_inv := fun j ↦ by
          by_cases h : j.val < t.val + 1
          · simp only [h, ↓reduceDIte]
            have hmem : (p.1 ⟨j.val, h⟩).1 ∈ S := (p.1 ⟨j.val, h⟩).2
            simp [hmem]
          · simp only [h, ↓reduceDIte]
            have hnot : (p.2 ⟨j.val - (t.val + 1), by omega⟩).1 ∉ S :=
              Finset.mem_compl.mp (p.2 ⟨j.val - (t.val + 1), by omega⟩).2
            simp only [hnot, ↓reduceDIte]
            apply Fin.ext
            simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
            omega
        right_inv := fun a ↦ by
          by_cases h : a ∈ S
          · simp only [h, ↓reduceDIte]
            have hlt : (p.1.symm ⟨a, h⟩).val < t.val + 1 := (p.1.symm ⟨a, h⟩).isLt
            simp [hlt]
          · simp only [h, ↓reduceDIte]
            have hge : ¬ t.val + 1 + (p.2.symm ⟨a, Finset.mem_compl.mpr h⟩).val < t.val + 1 := by
              omega
            simp only [hge, ↓reduceDIte]
            have hsub : t.val + 1 + (p.2.symm ⟨a, Finset.mem_compl.mpr h⟩).val - (t.val + 1) =
                (p.2.symm ⟨a, Finset.mem_compl.mpr h⟩).val := by omega
            simp [hsub] },
      by
        ext a
        simp only [arrivedSet, Finset.mem_image, Finset.mem_Iic, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hlt : j.val < t.val + 1 := by have : j.val ≤ t.val := hj; omega
          simp only [hlt, ↓reduceDIte]
          exact (p.1 ⟨j.val, hlt⟩).2
        · intro ha
          let i := p.1.symm ⟨a, ha⟩
          refine ⟨⟨i.val, by omega⟩, Fin.le_def.mpr (by dsimp; omega), ?_⟩
          have hlt : i.val < t.val + 1 := i.isLt
          simp [hlt, i] ⟩
  left_inv := fun σ ↦ by
    apply Subtype.ext
    ext j
    dsimp only [Equiv.coe_fn_mk]
    by_cases h : j.val < t.val + 1
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv := fun ⟨f, g⟩ ↦ by
    ext i
    · dsimp only [Equiv.coe_fn_mk]
      simp only [i.isLt, ↓reduceDIte]
    · dsimp only [Equiv.coe_fn_mk]
      have hge : ¬ t.val + 1 + i.val < t.val + 1 := by omega
      simp only [hge, ↓reduceDIte]
      exact congrArg (fun x ↦ (g x).1) (Fin.ext (by dsimp; omega))

/-- Number of bijections `σ : Fin n ≃ α` with `arrivedSet σ t = S` equals
`(t.val + 1)! * (n - (t.val + 1))!` for `|S| = t.val + 1`. -/
public theorem card_equivs_with_arrivedSet {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = n) (t : Fin n) {S : Finset α} (hS : S.card = t.val + 1) :
    (Finset.univ.filter fun σ : Fin n ≃ α ↦ arrivedSet σ t = S).card =
      Nat.factorial (t.val + 1) * Nat.factorial (n - (t.val + 1)) := by
  classical
  have h1 : (Finset.univ.filter fun σ : Fin n ≃ α ↦ arrivedSet σ t = S).card =
      Fintype.card {σ : Fin n ≃ α // arrivedSet σ t = S} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr (equivSplitPrefix t S), Fintype.card_prod]
  have hcS : Fintype.card S = t.val + 1 := by rw [Fintype.card_coe, hS]
  have hcSc : Fintype.card (Sᶜ : Finset α) = n - (t.val + 1) := by
    rw [Fintype.card_coe, Finset.card_compl, hcard, hS]
  rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hcS).symm,
    Fintype.card_equiv (Fintype.equivFinOfCardEq hcSc).symm,
    Fintype.card_fin, Fintype.card_fin]

/-- Number of bijections `σ : Fin n ≃ α` with `arrivedSet σ t = S` that stop at `t` equals
`k * (t.val - 1)! * (n - (t.val + 1))!` for `1 ≤ k ≤ t.val` and `|S| = t.val + 1`
(`main.tex:510-517`). -/
public theorem card_equivs_stopping_at_with_arrivedSet {n : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (hcard : Fintype.card α = n) {k : ℕ} (hk : 1 ≤ k)
    (best : (S : Finset α) → S.Nonempty → α) (hbest : ∀ S hS, best S hS ∈ S)
    {t : Fin n} (hkt : k ≤ t.val) {S : Finset α} (hS : S.card = t.val + 1) :
    (Finset.univ.filter fun σ : Fin n ≃ α ↦
        arrivedSet σ t = S ∧ bestStoppingTime k best σ = some t).card =
      k * Nat.factorial (t.val - 1) * Nat.factorial (n - (t.val + 1)) := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let b := best S hSne
  have hbS : b ∈ S := hbest S hSne
  -- Helper showing how `arrivedSet` agrees with a prefix bijection on `Fin t.val`.
  have hbij :
      (Finset.univ.filter fun σ : Fin n ≃ α ↦
        arrivedSet σ t = S ∧ bestStoppingTime k best σ = some t).card =
      ((Finset.univ.filter fun g : Fin t.val ≃ S.erase b ↦ Survives k best (S.erase b) g) ×ˢ
        (Finset.univ : Finset (Fin (n - (t.val + 1)) ≃ (Sᶜ : Finset α)))).card := by
    refine Finset.card_bij
      (fun σ hσ ↦
        let hmem := (Finset.mem_filter.mp hσ).2
        let hA : arrivedSet σ t = S := hmem.1
        let hstop := (bestStoppingTime_eq_some_iff k best σ t).mp hmem.2
        let hσt : σ t = b := by
          have := hstop.1.2
          simpa [b, hA] using this
        let p := equivSplitPrefix t S ⟨σ, hA⟩
        ( { toFun := fun j ↦
              ⟨σ ⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun heq ↦ by
                have hinj := σ.injective (heq.trans hσt.symm)
                have hval := congrArg Fin.val hinj
                dsimp at hval
                omega, by
                  have hmem : σ ⟨j.val, by omega⟩ ∈ arrivedSet σ t :=
                    Finset.mem_image.mpr ⟨⟨j.val, by omega⟩,
                      Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp; omega)), rfl⟩
                  exact Eq.mp (congrArg (fun T ↦ σ ⟨j.val, by omega⟩ ∈ T) hA) hmem⟩⟩
            invFun := fun x ↦
              let i := σ.symm x.1
              have hi_lt : i.val < t.val := by
                have hxS : x.1 ∈ arrivedSet σ t := hA.symm ▸ Finset.mem_of_mem_erase x.2
                rcases Finset.mem_image.mp hxS with ⟨j', hj', hjeq⟩
                have hij : i = j' := σ.injective (by simp [i, hjeq])
                have hle : i.val ≤ t.val := by rw [hij]; exact Fin.le_def.mp (Finset.mem_Iic.mp hj')
                have hne : i ≠ t := fun h ↦ by
                  have h1 : σ i = σ t := congrArg σ h
                  simp only [i, Equiv.apply_symm_apply, hσt] at h1
                  exact (Finset.mem_erase.mp x.2).1 h1
                have hvalne : i.val ≠ t.val := fun hv ↦ hne (Fin.ext hv)
                omega
              ⟨i.val, hi_lt⟩
            left_inv := fun j ↦ by
              apply Fin.ext
              change (σ.symm (σ ⟨j.val, _⟩)).val = j.val
              simp
            right_inv := fun x ↦ by
              apply Subtype.ext
              change σ ⟨(σ.symm x.1).val, _⟩ = x.1
              simp },
          p.2 ))
      ?_ ?_ ?_
    · intro σ hσ
      have hmem := (Finset.mem_filter.mp hσ).2
      have hA : arrivedSet σ t = S := hmem.1
      have hstop := (bestStoppingTime_eq_some_iff k best σ t).mp hmem.2
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      intro j hj
      let j' : Fin n := ⟨j.val, by omega⟩
      have hj'lt : j' < t := j.isLt
      have hnot := hstop.2 j' hj'lt
      have himg : (Finset.Iic j).image (fun i : Fin t.val ↦ σ ⟨i.val, by omega⟩) =
          arrivedSet σ j' := by
        ext x
        simp only [arrivedSet, Finset.mem_image, Finset.mem_Iic, Fin.le_def, j']
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i.val, by omega⟩, hi, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i.val, by omega⟩, hi, rfl⟩
      intro heq
      apply hnot
      refine ⟨hj, ?_⟩
      simpa [j', himg] using heq
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have h1 := (Finset.mem_filter.mp hσ₁).2
      have h2 := (Finset.mem_filter.mp hσ₂).2
      have hσ₁t : σ₁ t = b := by
        have := ((bestStoppingTime_eq_some_iff k best σ₁ t).mp h1.2).1.2
        simpa [b, h1.1] using this
      have hσ₂t : σ₂ t = b := by
        have := ((bestStoppingTime_eq_some_iff k best σ₂ t).mp h2.2).1.2
        simpa [b, h2.1] using this
      have hp1 := congrArg Prod.fst heq
      have hp2 := congrArg Prod.snd heq
      ext i
      rcases lt_trichotomy i.val t.val with hlt | heqt | hgt
      · have := congrArg (fun f : Fin t.val ≃ S.erase b ↦ (f ⟨i.val, hlt⟩).1) hp1
        simpa using this
      · have hit : i = t := Fin.ext heqt
        rw [hit, hσ₁t, hσ₂t]
      · have hidx : i.val - (t.val + 1) < n - (t.val + 1) := by omega
        have := congrArg
          (fun f : Fin (n - (t.val + 1)) ≃ (Sᶜ : Finset α) ↦ (f ⟨i.val - (t.val + 1), hidx⟩).1) hp2
        have hfin : (⟨t.val + 1 + (i.val - (t.val + 1)), by omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        simpa [equivSplitPrefix, hfin] using this
    · intro ⟨g, h⟩ hgh
      rw [Finset.mem_product, Finset.mem_filter] at hgh
      have hsurv : Survives k best (S.erase b) g := hgh.1.2
      -- Construct `σ : Fin n ≃ α` placing `g` on `0..t-1`, `b` at `t`, and `h` on `t+1..n-1`.
      let σ : Fin n ≃ α :=
        { toFun := fun i ↦
            if hi : i.val < t.val then (g ⟨i.val, hi⟩).1
            else if heq : i.val = t.val then b
            else (h ⟨i.val - (t.val + 1), by omega⟩).1
          invFun := fun a ↦
            if ha : a = b then t
            else if haS : a ∈ S then ⟨(g.symm ⟨a, Finset.mem_erase.mpr ⟨ha, haS⟩⟩).val, by omega⟩
            else ⟨t.val + 1 + (h.symm ⟨a, Finset.mem_compl.mpr haS⟩).val, by omega⟩
          left_inv := fun i ↦ by
            by_cases hi : i.val < t.val
            · simp only [hi, ↓reduceDIte]
              have hne : (g ⟨i.val, hi⟩).1 ≠ b := (Finset.mem_erase.mp (g ⟨i.val, hi⟩).2).1
              have hmem : (g ⟨i.val, hi⟩).1 ∈ S :=
                Finset.mem_of_mem_erase (g ⟨i.val, hi⟩).2
              simp only [hne, ↓reduceDIte, hmem]
              apply Fin.ext
              simp
            · by_cases heqt : i.val = t.val
              · simp only [heqt, lt_self_iff_false, ↓reduceDIte]
                exact (Fin.ext heqt).symm
              · simp only [hi, ↓reduceDIte, heqt]
                have hnotS : (h ⟨i.val - (t.val + 1), by omega⟩).1 ∉ S :=
                  Finset.mem_compl.mp (h ⟨i.val - (t.val + 1), by omega⟩).2
                have hneb : (h ⟨i.val - (t.val + 1), by omega⟩).1 ≠ b := fun hEq ↦
                  hnotS (hEq ▸ hbS)
                simp only [hneb, ↓reduceDIte, hnotS]
                apply Fin.ext
                simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
                omega
          right_inv := fun a ↦ by
            by_cases ha : a = b
            · subst ha
              simp
            · by_cases haS : a ∈ S
              · simp only [ha, ↓reduceDIte, haS]
                have hlt : (g.symm ⟨a, Finset.mem_erase.mpr ⟨ha, haS⟩⟩).val < t.val :=
                  (g.symm ⟨a, Finset.mem_erase.mpr ⟨ha, haS⟩⟩).isLt
                simp [hlt]
              · simp only [ha, ↓reduceDIte, haS]
                have hnotlt : ¬ t.val + 1 + (h.symm ⟨a, Finset.mem_compl.mpr haS⟩).val < t.val := by
                  omega
                have hnotEq : ¬ t.val + 1 + (h.symm ⟨a, Finset.mem_compl.mpr haS⟩).val = t.val := by
                  omega
                simp only [hnotlt, ↓reduceDIte, hnotEq]
                have hsub : t.val + 1 + (h.symm ⟨a, Finset.mem_compl.mpr haS⟩).val - (t.val + 1) =
                    (h.symm ⟨a, Finset.mem_compl.mpr haS⟩).val := by omega
                simp [hsub] }
      have hσ_lt : ∀ (i : Fin n) (hi : i.val < t.val), σ i = (g ⟨i.val, hi⟩).1 := fun i hi ↦ by
        dsimp only [σ, Equiv.coe_fn_mk]
        simp only [hi, ↓reduceDIte]
      have hσ_eq : σ t = b := by
        dsimp only [σ, Equiv.coe_fn_mk]
        simp
      have hσ_gt : ∀ (i : Fin n) (hi : t.val < i.val),
          σ i = (h ⟨i.val - (t.val + 1), by omega⟩).1 := fun i hi ↦ by
        dsimp only [σ, Equiv.coe_fn_mk]
        have h1 : ¬ i.val < t.val := by omega
        have h2 : ¬ i.val = t.val := by omega
        simp only [h1, ↓reduceDIte, h2]
      have hAσ : arrivedSet σ t = S := by
        ext a
        simp only [arrivedSet, Finset.mem_image, Finset.mem_Iic]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hle : i.val ≤ t.val := hi
          by_cases hlt : i.val < t.val
          · rw [hσ_lt i hlt]
            exact Finset.mem_of_mem_erase (g ⟨i.val, hlt⟩).2
          · have heq : i = t := Fin.ext (by omega)
            rw [heq, hσ_eq]
            exact hbS
        · intro haS
          by_cases hab : a = b
          · subst hab
            exact ⟨t, le_rfl, hσ_eq⟩
          · let i := g.symm ⟨a, Finset.mem_erase.mpr ⟨hab, haS⟩⟩
            refine ⟨⟨i.val, by omega⟩, Fin.le_def.mpr (by dsimp; omega), ?_⟩
            rw [hσ_lt ⟨i.val, by omega⟩ i.isLt]
            simp [i]
      have hstopσ : bestStoppingTime k best σ = some t := by
        rw [bestStoppingTime_eq_some_iff]
        refine ⟨⟨hkt, ?_⟩, fun j hj ↦ ?_⟩
        · simp [hσ_eq, hAσ, b]
        · rintro ⟨hkj, heq⟩
          have hjlt : j.val < t.val := hj
          have hstep := hsurv ⟨j.val, hjlt⟩ hkj
          have himg : (Finset.Iic (⟨j.val, hjlt⟩ : Fin t.val)).image (fun i ↦ (g i).1) =
              arrivedSet σ j := by
            ext x
            simp only [arrivedSet, Finset.mem_image, Finset.mem_Iic, Fin.le_def]
            constructor
            · rintro ⟨i, hi, rfl⟩
              exact ⟨⟨i.val, by omega⟩, hi, hσ_lt ⟨i.val, by omega⟩ i.isLt⟩
            · rintro ⟨i, hi, rfl⟩
              have hilt : i.val < t.val := lt_of_le_of_lt hi hjlt
              exact ⟨⟨i.val, hilt⟩, hi, (hσ_lt i hilt).symm⟩
          apply hstep
          have hσj : σ j = (g ⟨j.val, hjlt⟩).1 := hσ_lt j hjlt
          simpa [hσj, himg] using heq
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAσ, hstopσ⟩, ?_⟩
      ext i
      · exact hσ_lt ⟨i.val, by omega⟩ i.isLt
      · change (σ ⟨t.val + 1 + i.val, _⟩) = (h i).1
        rw [hσ_gt ⟨t.val + 1 + i.val, _⟩ (by dsimp; omega)]
        exact congrArg (fun x ↦ (h x).1) (Fin.ext (by dsimp; omega))
  rw [hbij, Finset.card_product]
  have hsurv_card := card_surviving_equivs hk best hbest t.val hkt (S.erase b)
    (by rw [Finset.card_erase_of_mem hbS, hS]; omega)
  have hcSc : Fintype.card (Sᶜ : Finset α) = n - (t.val + 1) := by
    rw [Fintype.card_coe, Finset.card_compl, hcard, hS]
  have hright_card : (Finset.univ : Finset (Fin (n - (t.val + 1)) ≃ (Sᶜ : Finset α))).card =
      Nat.factorial (n - (t.val + 1)) := by
    rw [Finset.card_univ, Fintype.card_equiv (Fintype.equivFinOfCardEq hcSc).symm, Fintype.card_fin]
  rw [hsurv_card, hright_card]

/-- **Lemma 3 (`lem:secretary_stopping`, `main.tex:477-518`)**: for `1 ≤ k ≤ t.val` (corresponding
to 1-indexed time `t₁ = t + 1 > k ≥ 1`) and any subset `S` of size `t₁`, the conditional
probability of stopping at time `t` given `A_{t₁} = S` is `k / (t₁ (t₁ - 1))`. -/
public theorem secretaryStopping_condProb {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = n) {k : ℕ} (hk : 1 ≤ k)
    (best : (S : Finset α) → S.Nonempty → α) (hbest : ∀ S hS, best S hS ∈ S)
    {t : Fin n} (hkt : k ≤ t.val) {S : Finset α} (hS : S.card = t.val + 1) :
    ((Finset.univ.filter fun σ : Fin n ≃ α ↦
        arrivedSet σ t = S ∧ bestStoppingTime k best σ = some t).card : ℝ) /
      ((Finset.univ.filter fun σ : Fin n ≃ α ↦ arrivedSet σ t = S).card : ℝ) =
      (k : ℝ) / (((t.val + 1 : ℕ) : ℝ) * (t.val : ℝ)) := by
  rw [card_equivs_stopping_at_with_arrivedSet hcard hk best hbest hkt hS,
    card_equivs_with_arrivedSet hcard t hS]
  have htpos : 1 ≤ t.val := hk.trans hkt
  have hfac_t : Nat.factorial (t.val + 1) = (t.val + 1) * t.val * Nat.factorial (t.val - 1) := by
    have h1 : t.val = (t.val - 1) + 1 := by omega
    rw [Nat.factorial_succ]
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [← h1]
    ring
  rw [hfac_t]
  push_cast
  have h1 : (0 : ℝ) < ((t.val + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < (t.val : ℝ) := by exact_mod_cast htpos
  have h3 : (0 : ℝ) < (Nat.factorial (t.val - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h4 : (0 : ℝ) < (Nat.factorial (n - (t.val + 1)) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp

/-- Counterexample to the literal `k = 0, t = 1` boundary case of Lemma 3 (`lem:secretary_stopping`,
`main.tex:480,487`): when `k = 0` and 1-indexed `t₁ = 1` (0-indexed `t = 0`), the algorithm stops
with probability `1`, whereas `k / (t₁ * (t₁ - 1)) = 0 / 0 = 0 ≠ 1`. -/
public theorem secretaryStopping_k_zero_t_one_counterexample :
    let best : (S : Finset (Fin 1)) → S.Nonempty → Fin 1 := fun S hS ↦ S.min' hS
    (∀ S hS, best S hS ∈ S) ∧
    ((Finset.univ.filter fun σ : Fin 1 ≃ Fin 1 ↦
        arrivedSet σ 0 = {0} ∧ bestStoppingTime 0 best σ = some 0).card : ℝ) /
      ((Finset.univ.filter fun σ : Fin 1 ≃ Fin 1 ↦ arrivedSet σ 0 = {0}).card : ℝ) = 1 ∧
    ((Finset.univ.filter fun σ : Fin 1 ≃ Fin 1 ↦
        arrivedSet σ 0 = {0} ∧ bestStoppingTime 0 best σ = some 0).card : ℝ) /
      ((Finset.univ.filter fun σ : Fin 1 ≃ Fin 1 ↦ arrivedSet σ 0 = {0}).card : ℝ) ≠
      (0 : ℝ) / ((1 : ℝ) * (1 - 1)) := by
  intro best
  have hmem : ∀ S hS, best S hS ∈ S := fun S hS ↦ Finset.min'_mem S hS
  have hcond : ∀ σ : Fin 1 ≃ Fin 1, arrivedSet σ 0 = {0} ∧ bestStoppingTime 0 best σ = some 0 := by
    intro σ
    have hσ0 : σ 0 = 0 := Subsingleton.elim _ _
    have hA : arrivedSet σ 0 = {0} := by
      ext x
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      simp [arrivedSet, hσ0]
    refine ⟨hA, ?_⟩
    rw [bestStoppingTime_eq_some_iff]
    refine ⟨⟨Nat.zero_le _, ?_⟩, fun j hj ↦ absurd hj (not_lt.mpr (Nat.zero_le _))⟩
    exact Subsingleton.elim _ _
  have h1 : (Finset.univ.filter fun σ : Fin 1 ≃ Fin 1 ↦
      arrivedSet σ 0 = {0} ∧ bestStoppingTime 0 best σ = some 0) = Finset.univ := by
    ext σ; simp [hcond σ]
  have h2 : (Finset.univ.filter fun σ : Fin 1 ≃ Fin 1 ↦ arrivedSet σ 0 = {0}) = Finset.univ := by
    ext σ; simp [(hcond σ).1]
  refine ⟨hmem, ?_, ?_⟩
  · rw [h1, h2]; norm_num
  · rw [h1, h2]; norm_num

/-- Expectation factorization from Lemma 3 (`main.tex:567,668,789`): for `1 ≤ k ≤ t.val` and any
function `g` of the arrived set `A_{t+1}`,
`E[1[T = t] * g(A_{t+1})] = (k / ((t+1) * t)) * E[g(A_{t+1})]`. -/
public theorem secretaryStopping_expect_mul {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = n) {k : ℕ} (hk : 1 ≤ k)
    (best : (S : Finset α) → S.Nonempty → α) (hbest : ∀ S hS, best S hS ∈ S)
    {t : Fin n} (hkt : k ≤ t.val) (g : Finset α → ℝ) :
    uniformEquivExpect (fun σ : Fin n ≃ α ↦
        if bestStoppingTime k best σ = some t then g (arrivedSet σ t) else 0) =
      ((k : ℝ) / (((t.val + 1 : ℕ) : ℝ) * (t.val : ℝ))) *
        uniformEquivExpect (fun σ : Fin n ≃ α ↦ g (arrivedSet σ t)) := by
  classical
  unfold uniformEquivExpect
  have hpart1 :
      ∑ σ : Fin n ≃ α, (if bestStoppingTime k best σ = some t then g (arrivedSet σ t) else 0) =
      ∑ S ∈ (Finset.univ : Finset α).powersetCard (t.val + 1),
        ((Finset.univ.filter fun σ : Fin n ≃ α ↦
          arrivedSet σ t = S ∧ bestStoppingTime k best σ = some t).card : ℝ) * g S := by
    have hfib : ∑ σ : Fin n ≃ α,
          (if bestStoppingTime k best σ = some t then g (arrivedSet σ t) else 0) =
        ∑ S ∈ (Finset.univ : Finset α).powersetCard (t.val + 1),
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n ≃ α ↦ arrivedSet σ t = S),
            if bestStoppingTime k best σ = some t then g (arrivedSet σ t) else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin n ≃ α ↦ arrivedSet σ t)]
      intro σ _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_arrivedSet σ t⟩
    rw [hfib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hinner : ∑ σ ∈ Finset.univ.filter (fun σ : Fin n ≃ α ↦ arrivedSet σ t = S),
          (if bestStoppingTime k best σ = some t then g (arrivedSet σ t) else 0) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Fin n ≃ α ↦
          arrivedSet σ t = S ∧ bestStoppingTime k best σ = some t), g S := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [(Finset.mem_filter.mp hσ).2.1]
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
  have hpart2 :
      ∑ σ : Fin n ≃ α, g (arrivedSet σ t) =
      ∑ S ∈ (Finset.univ : Finset α).powersetCard (t.val + 1),
        ((Finset.univ.filter fun σ : Fin n ≃ α ↦ arrivedSet σ t = S).card : ℝ) * g S := by
    have hfib : ∑ σ : Fin n ≃ α, g (arrivedSet σ t) =
        ∑ S ∈ (Finset.univ : Finset α).powersetCard (t.val + 1),
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n ≃ α ↦ arrivedSet σ t = S),
            g (arrivedSet σ t) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin n ≃ α ↦ arrivedSet σ t)]
      intro σ _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_arrivedSet σ t⟩
    rw [hfib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hinner : ∑ σ ∈ Finset.univ.filter (fun σ : Fin n ≃ α ↦ arrivedSet σ t = S),
          g (arrivedSet σ t) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Fin n ≃ α ↦ arrivedSet σ t = S), g S :=
      Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
  rw [hpart1, hpart2, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hScard : S.card = t.val + 1 := (Finset.mem_powersetCard.mp hS).2
  have hratio := secretaryStopping_condProb hcard hk best hbest hkt hScard
  have hden_pos : (0 : ℝ) <
      ((Finset.univ.filter fun σ : Fin n ≃ α ↦ arrivedSet σ t = S).card : ℝ) := by
    rw [card_equivs_with_arrivedSet hcard t hScard]
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hnum : ((Finset.univ.filter fun σ : Fin n ≃ α ↦
        arrivedSet σ t = S ∧ bestStoppingTime k best σ = some t).card : ℝ) =
      ((k : ℝ) / (((t.val + 1 : ℕ) : ℝ) * (t.val : ℝ))) *
        ((Finset.univ.filter fun σ : Fin n ≃ α ↦ arrivedSet σ t = S).card : ℝ) := by
    rw [← hratio, div_mul_cancel₀ _ hden_pos.ne']
  rw [hnum, mul_assoc]

/-- Under a uniformly random arrival bijection `σ : Fin n ≃ α`, `arrivedSet σ t` is uniformly
distributed over `(t.val + 1)`-element subsets of `α`. -/
public theorem uniformEquivExpect_arrivedSet {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = n) (t : Fin n) (g : Finset α → ℝ) :
    uniformEquivExpect (fun σ : Fin n ≃ α ↦ g (arrivedSet σ t)) =
      uniformSubsetExpect (Finset.univ : Finset α) (t.val + 1) g := by
  classical
  unfold uniformEquivExpect uniformSubsetExpect
  have hpart :
      ∑ σ : Fin n ≃ α, g (arrivedSet σ t) =
      ∑ S ∈ (Finset.univ : Finset α).powersetCard (t.val + 1),
        ((Nat.factorial (t.val + 1) * Nat.factorial (n - (t.val + 1)) : ℕ) : ℝ) * g S := by
    have hfib : ∑ σ : Fin n ≃ α, g (arrivedSet σ t) =
        ∑ S ∈ (Finset.univ : Finset α).powersetCard (t.val + 1),
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n ≃ α ↦ arrivedSet σ t = S),
            g (arrivedSet σ t) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin n ≃ α ↦ arrivedSet σ t)]
      intro σ _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_arrivedSet σ t⟩
    rw [hfib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = t.val + 1 := (Finset.mem_powersetCard.mp hS).2
    have hinner : ∑ σ ∈ Finset.univ.filter (fun σ : Fin n ≃ α ↦ arrivedSet σ t = S),
          g (arrivedSet σ t) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Fin n ≃ α ↦ arrivedSet σ t = S), g S :=
      Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    rw [hinner, Finset.sum_const, nsmul_eq_mul, card_equivs_with_arrivedSet hcard t hScard]
  rw [hpart, ← Finset.mul_sum, Finset.card_univ, hcard]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (show t.val + 1 ≤ n by omega)
  have hchooseR : (Nat.choose n (t.val + 1) : ℝ) *
      ((Nat.factorial (t.val + 1) * Nat.factorial (n - (t.val + 1)) : ℕ) : ℝ) =
      (Nat.factorial n : ℝ) := by
    have : Nat.choose n (t.val + 1) *
        (Nat.factorial (t.val + 1) * Nat.factorial (n - (t.val + 1))) =
        Nat.factorial n := by rw [← mul_assoc]; exact hchoose
    exact_mod_cast this
  have hpos1 : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hpos2 : (0 : ℝ) < (Nat.choose n (t.val + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show t.val + 1 ≤ n by omega)
  rw [div_eq_div_iff hpos1.ne' hpos2.ne', ← hchooseR]
  ring

/-! ### Harmonic-logarithm lower bound -/

/-- Elementary harmonic-sum lower bound: for `1 ≤ a ≤ b`,
`ln (b / a) ≤ ∑ j ∈ Finset.Ico a b, 1 / j` (`main.tex:596-598,680`). -/
public theorem log_div_le_sum_Ico_inv {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ j ∈ Finset.Ico a b, (1 : ℝ) / (j : ℝ) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (ha.trans hab)
  rw [Real.log_div hbR.ne' haR.ne']
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (ha.trans hab)
    have hstep : Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ) ≤ (1 : ℝ) / (b : ℝ) := by
      rw [← Real.log_div (by positivity) hbpos.ne']
      have hlog := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((b + 1 : ℕ) : ℝ) / (b : ℝ) by positivity)
      calc Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ))
          ≤ ((b + 1 : ℕ) : ℝ) / (b : ℝ) - 1 := hlog
        _ = 1 / (b : ℝ) := by push_cast; field_simp; ring
    have hih := ih hbpos
    linarith

end Papers.arxiv_2404_06293
