module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2410_11470.Defs
public import Papers.arxiv_2410_11470.DynamicMIS
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Approximation Analysis of `Dynk` (Section 2, Part 1)

This module formalizes the product-space uniform permutation expectation (`avgPermTuple`) and a
finite-horizon Doob optional stopping theorem, together with the geometric threshold hierarchy
(`levelLambda`, `tauOfBounds`, `dynMISLevel`), selection index (`starIndex`), lexicographic prefix
output (`dynKCenterOutput`), and the deterministic `8`-approximation guarantee (`lem_apx_1`,
`lem_apx_2`, `dynKCenterOutput_eight_approx`) of `Dynk` from Section 2 of `arXiv:2410.11470`.

## Main definitions

* `Papers.arxiv_2410_11470.avgPermTuple`, `IsPermTuple`, `tuplePrefix`: expectation over
  `m` independent uniform permutations and coordinate prefix projections.
* `Papers.arxiv_2410_11470.levelLambda`, `tauOfBounds`: geometric scales `λ_i = 2^{i-2} d_min`
  and level count `τ = ⌈log₂ ⌈Δ⌉⌉ + 2`.
* `Papers.arxiv_2410_11470.dynMISLevel`, `starIndex`, `dynKCenterOutput`: nested MIS layers
  `I_i`, smallest valid index `i⋆`, and output center set `S`.

## Main results

* `avgPermTuple_prefix`, `avgPermTuple_optional_stopping`: marginalization and Doob optional
  stopping on independent permutation tuples.
* `lem_apx_1`, `lem_apx_2_strict`, `lem_apx_2`, `dynKCenterOutput_eight_approx`: deterministic
  `8`-approximation for `Dynk`.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped BigOperators ENNReal NNReal symmDiff

/-! ### Section 2.0: Tuple Prefixes, Product Expectation, and Optional Stopping -/

section TuplePrefix

variable {V : Type*}

/-- Prefix projection of a tuple `π : Fin m → List V` onto its first `i ≤ m` coordinates. -/
def tuplePrefix {m i : ℕ} (hi : i ≤ m) (π : Fin m → List V) : Fin i → List V :=
  fun j => π (Fin.castLE hi j)

theorem tuplePrefix_apply {m i : ℕ} (hi : i ≤ m) (π : Fin m → List V) (j : Fin i) :
    tuplePrefix hi π j = π (Fin.castLE hi j) := by
  rfl

theorem tuplePrefix_snoc_of_le {m i : ℕ} (hi : i ≤ m) (head : Fin m → List V) (last : List V) :
    tuplePrefix (Nat.le_succ_of_le hi) (Fin.snoc head last) = tuplePrefix hi head := by
  funext j
  simp only [tuplePrefix]
  rw [show Fin.castLE (Nat.le_succ_of_le hi) j = (Fin.castLE hi j).castSucc from rfl]
  exact Fin.snoc_castSucc (α := fun _ => List V) last head (Fin.castLE hi j)

theorem tuplePrefix_snoc_self {m : ℕ} (head : Fin m → List V) (last : List V) :
    tuplePrefix (Nat.le_succ m) (Fin.snoc head last) = head := by
  funext j
  simp only [tuplePrefix]
  rw [show Fin.castLE (Nat.le_succ m) j = j.castSucc from rfl]
  exact Fin.snoc_castSucc (α := fun _ => List V) last head j

theorem tuplePrefix_refl {m : ℕ} (π : Fin m → List V) :
    tuplePrefix (le_refl m) π = π := by
  funext j
  rfl

theorem tuplePrefix_comp {m i j : ℕ} (hji : j ≤ i) (him : i ≤ m) (π : Fin m → List V) :
    tuplePrefix hji (tuplePrefix him π) = tuplePrefix (hji.trans him) π := by
  funext r
  rfl

private theorem eval_eq_of_idx_eq (X : ∀ i : ℕ, (Fin i → List V) → ℝ)
    {m a b : ℕ} (hab : a = b) (ha : a ≤ m) (hb : b ≤ m) (π : Fin m → List V) :
    X a (tuplePrefix ha π) = X b (tuplePrefix hb π) := by
  subst hab
  rfl

end TuplePrefix

section ProductExpectation

variable {V : Type*} [DecidableEq V]

/-- Expectation of `f` over `m` independent uniform random permutations of `U`, defined
recursively by peeling off the final coordinate via `Fin.snoc`. -/
noncomputable def avgPermTuple (U : Finset V) :
    ∀ (m : ℕ), ((Fin m → List V) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | m + 1, f => avgPermTuple U m fun head => avgPerm U fun last => f (Fin.snoc head last)

theorem avgPermTuple_zero (U : Finset V) (f : (Fin 0 → List V) → ℝ) :
    avgPermTuple U 0 f = f Fin.elim0 := by
  rfl

theorem avgPermTuple_succ (U : Finset V) (m : ℕ) (f : (Fin (m + 1) → List V) → ℝ) :
    avgPermTuple U (m + 1) f =
      avgPermTuple U m fun head => avgPerm U fun last => f (Fin.snoc head last) := by
  rfl

/-- Membership of a tuple of permutations in `(permsFinset U)^m`. -/
def IsPermTuple (U : Finset V) {m : ℕ} (π : Fin m → List V) : Prop :=
  ∀ j : Fin m, π j ∈ permsFinset U

theorem IsPermTuple.mem {U : Finset V} {m : ℕ} {π : Fin m → List V}
    (h : IsPermTuple U π) (j : Fin m) : π j ∈ permsFinset U :=
  h j

theorem isPermTuple_elim0 (U : Finset V) : IsPermTuple U (Fin.elim0 : Fin 0 → List V) :=
  fun j => j.elim0

theorem isPermTuple_snoc {U : Finset V} {m : ℕ} {head : Fin m → List V} {last : List V}
    (hh : IsPermTuple U head) (hl : last ∈ permsFinset U) :
    IsPermTuple U (Fin.snoc head last) := by
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simpa using hl
  · intro i; simpa using hh i

theorem isPermTuple_tuplePrefix {U : Finset V} {m i : ℕ} (hi : i ≤ m) {π : Fin m → List V}
    (hπ : IsPermTuple U π) : IsPermTuple U (tuplePrefix hi π) :=
  fun j => hπ (Fin.castLE hi j)

/-- Linearity: `avgPermTuple` of a constant function. -/
theorem avgPermTuple_const (U : Finset V) (m : ℕ) (c : ℝ) :
    avgPermTuple U m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [avgPermTuple, avgPerm_const]
    exact ih

/-- Congruence of `avgPermTuple` on valid permutation tuples. -/
theorem avgPermTuple_congr {U : Finset V} {m : ℕ} {f g : (Fin m → List V) → ℝ}
    (h : ∀ π, IsPermTuple U π → f π = g π) :
    avgPermTuple U m f = avgPermTuple U m g := by
  induction m with
  | zero => exact h Fin.elim0 (isPermTuple_elim0 U)
  | succ m ih =>
    simp only [avgPermTuple]
    refine ih fun head hh => avgPerm_congr fun last hl => ?_
    exact h (Fin.snoc head last) (isPermTuple_snoc hh hl)

/-- Monotonicity of `avgPermTuple` on valid permutation tuples. -/
theorem avgPermTuple_mono {U : Finset V} {m : ℕ} {f g : (Fin m → List V) → ℝ}
    (h : ∀ π, IsPermTuple U π → f π ≤ g π) :
    avgPermTuple U m f ≤ avgPermTuple U m g := by
  induction m with
  | zero => exact h Fin.elim0 (isPermTuple_elim0 U)
  | succ m ih =>
    simp only [avgPermTuple]
    refine ih fun head hh => avgPerm_mono fun last hl => ?_
    exact h (Fin.snoc head last) (isPermTuple_snoc hh hl)

/-- Additivity of `avgPermTuple`. -/
theorem avgPermTuple_add (U : Finset V) (m : ℕ) (f g : (Fin m → List V) → ℝ) :
    avgPermTuple U m (fun π => f π + g π) = avgPermTuple U m f + avgPermTuple U m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [avgPermTuple, avgPerm_add]
    exact ih _ _

/-- Scalar homogeneity of `avgPermTuple`. -/
theorem avgPermTuple_const_mul (U : Finset V) (m : ℕ) (c : ℝ) (f : (Fin m → List V) → ℝ) :
    avgPermTuple U m (fun π => c * f π) = c * avgPermTuple U m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [avgPermTuple, avgPerm_const_mul]
    exact ih _

/-- Finite-sum linearity of `avgPermTuple`. -/
theorem avgPermTuple_sum {ι : Type*} (U : Finset V) (m : ℕ) (s : Finset ι)
    (f : ι → (Fin m → List V) → ℝ) :
    avgPermTuple U m (fun π => ∑ i ∈ s, f i π) = ∑ i ∈ s, avgPermTuple U m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avgPermTuple_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [avgPermTuple_add, ih]

/-- Marginalization: if a function on `Fin m → List V` depends only on the first `i ≤ m`
coordinates, its `avgPermTuple U m` expectation equals its `avgPermTuple U i` expectation. -/
theorem avgPermTuple_prefix (U : Finset V) {m i : ℕ} (hi : i ≤ m) (g : (Fin i → List V) → ℝ) :
    avgPermTuple U m (fun π => g (tuplePrefix hi π)) = avgPermTuple U i g := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    rfl
  | succ m ih =>
    by_cases him : i ≤ m
    · simp only [avgPermTuple]
      have hconst : ∀ head : Fin m → List V,
          avgPerm U (fun last => g (tuplePrefix hi (Fin.snoc head last))) =
            g (tuplePrefix him head) := fun head => by
        rw [show (fun last => g (tuplePrefix hi (Fin.snoc head last))) =
              fun _ => g (tuplePrefix him head) from by
            funext last; rw [tuplePrefix_snoc_of_le him]]
        exact avgPerm_const U _
      simp_rw [hconst]
      exact ih him
    · obtain rfl : i = m + 1 := by omega
      rfl

/-- Finite-horizon Doob optional stopping theorem for `avgPermTuple`: if `X i` is a
supermartingale adapted to the first `i` coordinates and `T ≤ m` is a stopping time (each event
`T π = i` depends only on the first `i` coordinates), then `𝔼[X_{T}] ≤ X 0 Fin.elim0`. -/
theorem avgPermTuple_optional_stopping (U : Finset V) (m : ℕ)
    (X : ∀ (i : ℕ), (Fin i → List V) → ℝ)
    (hsuper : ∀ (i : ℕ), i < m → ∀ (h : Fin i → List V), IsPermTuple U h →
      avgPerm U (fun last => X (i + 1) (Fin.snoc h last)) ≤ X i h)
    (T : (Fin m → List V) → ℕ)
    (hTle : ∀ π, IsPermTuple U π → T π ≤ m)
    (hstop : ∀ (i : ℕ) (hi : i ≤ m) (π₁ π₂ : Fin m → List V),
      IsPermTuple U π₁ → IsPermTuple U π₂ →
      tuplePrefix hi π₁ = tuplePrefix hi π₂ →
      (T π₁ = i ↔ T π₂ = i)) :
    avgPermTuple U m (fun π =>
      if h : T π ≤ m then X (T π) (tuplePrefix h π) else 0) ≤
      X 0 Fin.elim0 := by
  induction m with
  | zero =>
    have h0 : T Fin.elim0 = 0 := Nat.eq_zero_of_le_zero (hTle Fin.elim0 (isPermTuple_elim0 U))
    simp only [avgPermTuple]
    split_ifs with h
    · rw [eval_eq_of_idx_eq X h0 h (le_refl 0) Fin.elim0, tuplePrefix_refl]
    · exact absurd (Nat.le_of_eq h0) h
  | succ k ih =>
    obtain ⟨π₀, hπ₀⟩ := permsFinset_nonempty U
    let T' : (Fin k → List V) → ℕ := fun head => min (T (Fin.snoc head π₀)) k
    have hT'le : ∀ head, IsPermTuple U head → T' head ≤ k := fun _ _ => Nat.min_le_right _ _
    have hT_eq_of_le : ∀ (head : Fin k → List V) (last₁ last₂ : List V),
        IsPermTuple U head → last₁ ∈ permsFinset U → last₂ ∈ permsFinset U →
        T (Fin.snoc head last₁) ≤ k →
        T (Fin.snoc head last₁) = T (Fin.snoc head last₂) := by
      intro head last₁ last₂ hh hl₁ hl₂ hle
      set t := T (Fin.snoc head last₁)
      have hpref : tuplePrefix (Nat.le_succ_of_le hle) (Fin.snoc head last₁) =
          tuplePrefix (Nat.le_succ_of_le hle) (Fin.snoc head last₂) := by
        rw [tuplePrefix_snoc_of_le hle, tuplePrefix_snoc_of_le hle]
      have hiff := hstop t (Nat.le_succ_of_le hle) (Fin.snoc head last₁) (Fin.snoc head last₂)
        (isPermTuple_snoc hh hl₁) (isPermTuple_snoc hh hl₂) hpref
      exact (hiff.1 rfl).symm
    have hstop' : ∀ (i : ℕ) (hi : i ≤ k) (h₁ h₂ : Fin k → List V),
        IsPermTuple U h₁ → IsPermTuple U h₂ →
        tuplePrefix hi h₁ = tuplePrefix hi h₂ →
        (T' h₁ = i ↔ T' h₂ = i) := by
      intro i hi h₁ h₂ hh₁ hh₂ hpref
      by_cases hik : i < k
      · have hiff1 : T' h₁ = i ↔ T (Fin.snoc h₁ π₀) = i := by simp only [T']; omega
        have hiff2 : T' h₂ = i ↔ T (Fin.snoc h₂ π₀) = i := by simp only [T']; omega
        rw [hiff1, hiff2]
        have hpref' : tuplePrefix (Nat.le_succ_of_le hi) (Fin.snoc h₁ π₀) =
            tuplePrefix (Nat.le_succ_of_le hi) (Fin.snoc h₂ π₀) := by
          rw [tuplePrefix_snoc_of_le hi, tuplePrefix_snoc_of_le hi, hpref]
        exact hstop i (Nat.le_succ_of_le hi) _ _
          (isPermTuple_snoc hh₁ hπ₀) (isPermTuple_snoc hh₂ hπ₀) hpref'
      · have hik_eq : i = k := by omega
        subst hik_eq
        have hiff1 : T' h₁ = i ↔ ∀ j < i, T (Fin.snoc h₁ π₀) ≠ j := by
          constructor
          · intro h j hj heq; simp only [T'] at h; omega
          · intro hall; simp only [T']; by_contra hne
            exact hall (T (Fin.snoc h₁ π₀)) (by omega) rfl
        have hiff2 : T' h₂ = i ↔ ∀ j < i, T (Fin.snoc h₂ π₀) ≠ j := by
          constructor
          · intro h j hj heq; simp only [T'] at h; omega
          · intro hall; simp only [T']; by_contra hne
            exact hall (T (Fin.snoc h₂ π₀)) (by omega) rfl
        rw [hiff1, hiff2]
        constructor <;> intro hall j hj heq
        · have hjle : j ≤ i := hj.le
          have hprefj : tuplePrefix (Nat.le_succ_of_le hjle) (Fin.snoc h₁ π₀) =
              tuplePrefix (Nat.le_succ_of_le hjle) (Fin.snoc h₂ π₀) := by
            rw [tuplePrefix_snoc_of_le hjle, tuplePrefix_snoc_of_le hjle]
            funext r
            exact congrFun hpref (Fin.castLE hjle r)
          exact hall j hj ((hstop j (Nat.le_succ_of_le hjle) _ _
            (isPermTuple_snoc hh₁ hπ₀) (isPermTuple_snoc hh₂ hπ₀) hprefj).2 heq)
        · have hjle : j ≤ i := hj.le
          have hprefj : tuplePrefix (Nat.le_succ_of_le hjle) (Fin.snoc h₁ π₀) =
              tuplePrefix (Nat.le_succ_of_le hjle) (Fin.snoc h₂ π₀) := by
            rw [tuplePrefix_snoc_of_le hjle, tuplePrefix_snoc_of_le hjle]
            funext r
            exact congrFun hpref (Fin.castLE hjle r)
          exact hall j hj ((hstop j (Nat.le_succ_of_le hjle) _ _
            (isPermTuple_snoc hh₁ hπ₀) (isPermTuple_snoc hh₂ hπ₀) hprefj).1 heq)
    simp only [avgPermTuple]
    have hstep : avgPermTuple U k (fun head =>
        avgPerm U fun last =>
          if h : T (Fin.snoc head last) ≤ k + 1 then
            X (T (Fin.snoc head last)) (tuplePrefix h (Fin.snoc head last))
          else 0) ≤
        avgPermTuple U k (fun head =>
          if h : T' head ≤ k then X (T' head) (tuplePrefix h head) else 0) := by
      refine avgPermTuple_mono fun head hh => ?_
      by_cases hle0 : T (Fin.snoc head π₀) ≤ k
      · have hT'_eq : T' head = T (Fin.snoc head π₀) := Nat.min_eq_left hle0
        have hcongr : avgPerm U (fun last =>
            if h : T (Fin.snoc head last) ≤ k + 1 then
              X (T (Fin.snoc head last)) (tuplePrefix h (Fin.snoc head last))
            else 0) =
            avgPerm U (fun _ => X (T' head) (tuplePrefix (hT'le head hh) head)) := by
          refine avgPerm_congr fun last hl => ?_
          have hTeq : T (Fin.snoc head last) = T' head :=
            (hT_eq_of_le head π₀ last hh hπ₀ hl hle0).symm.trans hT'_eq.symm
          have hle_last : T (Fin.snoc head last) ≤ k + 1 :=
            Nat.le_succ_of_le (hTeq ▸ hT'le head hh)
          simp only [hle_last, ↓reduceDIte]
          rw [eval_eq_of_idx_eq X hTeq hle_last (Nat.le_succ_of_le (hT'le head hh))
            (Fin.snoc head last), tuplePrefix_snoc_of_le (hT'le head hh)]
        rw [hcongr, avgPerm_const]
        simp only [hT'le head hh, ↓reduceDIte, le_refl]
      · have hT'_eq : T' head = k := Nat.min_eq_right (by omega)
        have hcongr : avgPerm U (fun last =>
            if h : T (Fin.snoc head last) ≤ k + 1 then
              X (T (Fin.snoc head last)) (tuplePrefix h (Fin.snoc head last))
            else 0) =
            avgPerm U (fun last => X (k + 1) (Fin.snoc head last)) := by
          refine avgPerm_congr fun last hl => ?_
          have hnot_le : ¬ T (Fin.snoc head last) ≤ k := fun hle =>
            hle0 ((hT_eq_of_le head last π₀ hh hl hπ₀ hle) ▸ hle)
          have hle_last : T (Fin.snoc head last) ≤ k + 1 := hTle _ (isPermTuple_snoc hh hl)
          have hTeq : T (Fin.snoc head last) = k + 1 := by omega
          simp only [hle_last, ↓reduceDIte]
          rw [eval_eq_of_idx_eq X hTeq hle_last (le_refl (k + 1)) (Fin.snoc head last),
            tuplePrefix_refl]
        rw [hcongr]
        have hsup := hsuper k (Nat.lt_succ_self k) head hh
        simp only [hT'le head hh, ↓reduceDIte]
        rw [eval_eq_of_idx_eq X hT'_eq (hT'le head hh) (le_refl k) head, tuplePrefix_refl]
        exact hsup
    exact hstep.trans (ih (fun i hi => hsuper i (Nat.lt_succ_of_lt hi)) T' hT'le hstop')

end ProductExpectation

/-! ### Section 2.1–2.2: Threshold Scales, Hierarchy `I_i`, Index `i⋆`, and Output `S` -/

section DynKCenterCore

variable {V : Type*} [PseudoMetricSpace V]

/-- Geometric distance threshold `λ_i = 2^{i - 2} · d_min` in `ℝ≥0` (Section 2.2). -/
noncomputable def levelLambda (dMin : ℝ≥0) (i : ℕ) : ℝ≥0 :=
  (2 : ℝ≥0) ^ i * dMin / 4

theorem levelLambda_zero (dMin : ℝ≥0) : levelLambda dMin 0 = dMin / 4 := by
  simp [levelLambda]

theorem levelLambda_succ (dMin : ℝ≥0) (i : ℕ) :
    levelLambda dMin (i + 1) = 2 * levelLambda dMin i := by
  simp only [levelLambda, pow_succ]
  ring

theorem levelLambda_two (dMin : ℝ≥0) : levelLambda dMin 2 = dMin := by
  simp only [levelLambda]
  ring

theorem levelLambda_strictMono {dMin : ℝ≥0} (hd : 0 < dMin) :
    StrictMono (levelLambda dMin) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rw [levelLambda_succ]
  have hpos : 0 < levelLambda dMin i := by
    unfold levelLambda
    positivity
  calc levelLambda dMin i = 1 * levelLambda dMin i := (one_mul _).symm
    _ < 2 * levelLambda dMin i := mul_lt_mul_of_pos_right (by norm_num) hpos

/-- Number of threshold levels `τ = ⌈log₂ ⌈d_max / d_min⌉⌉ + 2 = O(log Δ)` (Section 2.2). -/
noncomputable def tauOfBounds (dMin dMax : ℝ≥0) : ℕ :=
  Nat.clog 2 (Nat.ceil ((dMax / dMin : ℝ≥0) : ℝ)) + 2

theorem two_le_tauOfBounds (dMin dMax : ℝ≥0) : 2 ≤ tauOfBounds dMin dMax := by
  unfold tauOfBounds
  omega

theorem dMax_le_levelLambda_tauOfBounds {dMin dMax : ℝ≥0} (hd : 0 < dMin) :
    dMax ≤ levelLambda dMin (tauOfBounds dMin dMax) := by
  set m := Nat.clog 2 (Nat.ceil ((dMax / dMin : ℝ≥0) : ℝ))
  have hpow : (Nat.ceil ((dMax / dMin : ℝ≥0) : ℝ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _
  have hceil : ((dMax / dMin : ℝ≥0) : ℝ) ≤ (Nat.ceil ((dMax / dMin : ℝ≥0) : ℝ) : ℝ) :=
    Nat.le_ceil _
  have hratio : ((dMax / dMin : ℝ≥0) : ℝ) ≤ (2 : ℝ) ^ m := by
    calc ((dMax / dMin : ℝ≥0) : ℝ) ≤ (Nat.ceil ((dMax / dMin : ℝ≥0) : ℝ) : ℝ) := hceil
      _ ≤ ((2 ^ m : ℕ) : ℝ) := hpow
      _ = (2 : ℝ) ^ m := by push_cast; rfl
  have hreal : (dMax : ℝ) ≤ (levelLambda dMin (m + 2) : ℝ) := by
    have hd_pos : (0 : ℝ) < (dMin : ℝ) := NNReal.coe_pos.2 hd
    have hmul : (dMax : ℝ) ≤ (2 : ℝ) ^ m * (dMin : ℝ) := by
      have h1 : (dMax : ℝ) / (dMin : ℝ) ≤ (2 : ℝ) ^ m := by simpa using hratio
      exact (div_le_iff₀ hd_pos).1 h1
    have hlam : (levelLambda dMin (m + 2) : ℝ) = (2 : ℝ) ^ m * (dMin : ℝ) := by
      simp only [levelLambda, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow,
        NNReal.coe_ofNat, pow_add]
      ring
    rw [hlam]
    exact hmul
  exact_mod_cast hreal

/-- Hierarchical MIS sequence `I_i` maintained by `Dynk` (Section 2.2): `I_0 = W`, and for
`1 ≤ i ≤ τ`, `I_i = lexMIS (thresholdGraph V λ_i) (π_{i-1}|_{I_{i-1}})`. -/
noncomputable def dynMISLevel [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ}
    (π : Fin τ → List V) (W : Finset V) : ℕ → Finset V
  | 0 => W
  | i + 1 =>
    if h : i < τ then by
      classical
      exact lexMIS (thresholdGraph V (levelLambda dMin (i + 1)))
        ((π ⟨i, h⟩).filter fun z => decide (z ∈ dynMISLevel dMin π W i))
    else dynMISLevel dMin π W i

@[simp]
theorem dynMISLevel_zero [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ}
    (π : Fin τ → List V) (W : Finset V) :
    dynMISLevel dMin π W 0 = W := by
  simp [dynMISLevel]

theorem dynMISLevel_succ_of_lt [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ}
    (π : Fin τ → List V) (W : Finset V) {i : ℕ} (hi : i < τ)
    [DecidableRel (thresholdGraph V (levelLambda dMin (i + 1))).Adj] :
    dynMISLevel dMin π W (i + 1) =
      lexMIS (thresholdGraph V (levelLambda dMin (i + 1)))
        ((π ⟨i, hi⟩).filter fun z => decide (z ∈ dynMISLevel dMin π W i)) := by
  rw [dynMISLevel]
  simp only [hi, ↓reduceDIte]
  convert rfl

theorem dynMISLevel_subset_prev [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ}
    (π : Fin τ → List V) (W : Finset V) (i : ℕ) :
    dynMISLevel dMin π W (i + 1) ⊆ dynMISLevel dMin π W i := by
  by_cases h : i < τ
  · classical
    rw [dynMISLevel_succ_of_lt dMin π W h]
    intro x hx
    have hmem := List.mem_toFinset.1 (lexMIS_subset _ _ hx)
    exact of_decide_eq_true (List.mem_filter.1 hmem).2
  · simp only [dynMISLevel, h, ↓reduceDIte]
    exact Finset.Subset.refl _

theorem dynMISLevel_antitone [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ}
    (π : Fin τ → List V) (W : Finset V) {i j : ℕ} (hij : i ≤ j) :
    dynMISLevel dMin π W j ⊆ dynMISLevel dMin π W i := by
  induction hij with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact (dynMISLevel_subset_prev dMin π W _).trans ih

theorem dynMISLevel_subset [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ}
    (π : Fin τ → List V) (W : Finset V) (i : ℕ) :
    dynMISLevel dMin π W i ⊆ W :=
  dynMISLevel_antitone dMin π W (Nat.zero_le i)

/-- `dynMISLevel` at level `r ≤ m` equals `dynMISLevel` evaluated on the prefix `tuplePrefix hrm π`.
In particular, `dynMISLevel` at level `r` depends only on the first `r` coordinates of `π`. -/
theorem dynMISLevel_tuplePrefix [DecidableEq V] (dMin : ℝ≥0) {m r : ℕ} (hrm : r ≤ m)
    (π : Fin m → List V) (W : Finset V) :
    dynMISLevel dMin π W r = dynMISLevel dMin (tuplePrefix hrm π) W r := by
  induction r with
  | zero => simp
  | succ r ih =>
    classical
    have hrm' : r ≤ m := Nat.le_of_succ_le hrm
    have hr_lt_m : r < m := hrm
    have hr_lt_s : r < r + 1 := Nat.lt_succ_self r
    rw [dynMISLevel_succ_of_lt dMin π W hr_lt_m,
      dynMISLevel_succ_of_lt dMin (tuplePrefix hrm π) W hr_lt_s]
    have hprev_eq : dynMISLevel dMin π W r = dynMISLevel dMin (tuplePrefix hrm π) W r := by
      have h1 := ih hrm'
      have h2 : ∀ (k : ℕ) (hk : k ≤ r) (p₁ : Fin r → List V) (p₂ : Fin (r + 1) → List V),
          (∀ j : Fin k, p₁ (Fin.castLE hk j) = p₂ (Fin.castLE (hk.trans (Nat.le_succ r)) j)) →
          dynMISLevel dMin p₁ W k = dynMISLevel dMin p₂ W k := by
        intro k
        induction k with
        | zero => intro _ _ _ _; simp
        | succ s ihs =>
          intro hsr p₁ p₂ hp
          have hs1 : s < r := hsr
          have hs2 : s < r + 1 := Nat.lt_succ_of_lt hsr
          rw [dynMISLevel_succ_of_lt dMin p₁ W hs1, dynMISLevel_succ_of_lt dMin p₂ W hs2]
          have hsub := ihs (Nat.le_of_succ_le hsr) p₁ p₂ fun j => hp (Fin.castSucc j)
          have hcur : p₁ ⟨s, hs1⟩ = p₂ ⟨s, hs2⟩ := hp ⟨s, Nat.lt_succ_self s⟩
          rw [hsub, hcur]
      exact h1.trans (h2 r (le_refl r) (tuplePrefix hrm' π) (tuplePrefix hrm π) (fun _ => rfl))
    have hcoord : tuplePrefix hrm π ⟨r, hr_lt_s⟩ = π ⟨r, hr_lt_m⟩ := rfl
    rw [hprev_eq, hcoord]

/-- `dynMISLevel` at level `i ≤ τ` agrees on any two tuples sharing the same `i`-prefix. -/
theorem dynMISLevel_eq_of_prefix [DecidableEq V] (dMin : ℝ≥0) {τ i : ℕ} (hi : i ≤ τ)
    {π₁ π₂ : Fin τ → List V} (hpref : tuplePrefix hi π₁ = tuplePrefix hi π₂) (W : Finset V) :
    dynMISLevel dMin π₁ W i = dynMISLevel dMin π₂ W i := by
  rw [dynMISLevel_tuplePrefix dMin hi π₁ W, dynMISLevel_tuplePrefix dMin hi π₂ W, hpref]

/-- `dynMISLevel` at level `i` is independent of the final coordinate `last` of `Fin.snoc`. -/
theorem dynMISLevel_snoc [DecidableEq V] (dMin : ℝ≥0) {i : ℕ}
    (head : Fin i → List V) (last : List V) (W : Finset V) :
    dynMISLevel dMin (Fin.snoc head last) W i = dynMISLevel dMin head W i := by
  rw [dynMISLevel_tuplePrefix dMin (Nat.le_succ i) (Fin.snoc head last) W, tuplePrefix_snoc_self]

/-- `dynMISLevel dMin π W i` is an independent set in `thresholdGraph V (levelLambda dMin i)` for
every `1 ≤ i ≤ τ`. -/
theorem dynMISLevel_isIndepSet [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ}
    (π : Fin τ → List V) (W : Finset V) {i : ℕ} (hi1 : 1 ≤ i) (hiτ : i ≤ τ) :
    ∀ x ∈ dynMISLevel dMin π W i, ∀ y ∈ dynMISLevel dMin π W i,
      ¬ (thresholdGraph V (levelLambda dMin i)).Adj x y := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [dynMISLevel_succ_of_lt dMin π W hiτ]
  intro x hx y hy hadj
  exact lexMIS_isIndepSet (thresholdGraph V (levelLambda dMin (j + 1))) _ hx hy hadj.ne hadj

/-- `dynMISLevel dMin π W (i + 1)` is a maximal independent set of `thresholdGraph V λ_{i+1}`
induced on `dynMISLevel dMin π W i` whenever `π ⟨i, _⟩` covers `W`. -/
theorem dynMISLevel_maximal [DecidableEq V] (dMin : ℝ≥0) {U W : Finset V} (hWU : W ⊆ U) {τ : ℕ}
    {π : Fin τ → List V} (hπ : IsPermTuple U π) {i : ℕ} (hi : i < τ)
    {y : V} (hy : y ∈ dynMISLevel dMin π W i) (hynot : y ∉ dynMISLevel dMin π W (i + 1)) :
    ∃ z ∈ dynMISLevel dMin π W (i + 1),
      (thresholdGraph V (levelLambda dMin (i + 1))).Adj y z := by
  classical
  have hfin := ((mem_permsFinset_iff U (π ⟨i, hi⟩)).1 (hπ ⟨i, hi⟩)).2
  have hy_in_list : y ∈ (π ⟨i, hi⟩).filter fun z => decide (z ∈ dynMISLevel dMin π W i) := by
    rw [List.mem_filter]
    exact ⟨List.mem_toFinset.1 (hfin.symm ▸ hWU (dynMISLevel_subset dMin π W i hy)),
      decide_eq_true hy⟩
  rw [dynMISLevel_succ_of_lt dMin π W hi] at hynot ⊢
  obtain ⟨z, hz, hadj⟩ :=
    lexMIS_maximal (thresholdGraph V (levelLambda dMin (i + 1))) _ y hy_in_list hynot
  exact ⟨z, hz, (thresholdGraph V (levelLambda dMin (i + 1))).adj_symm hadj⟩

/-- At the top level `τ` (where `dMax ≤ λ_τ`), `dynMISLevel` has size at most `1`. -/
theorem card_dynMISLevel_top_le_one [DecidableEq V] {dMin dMax : ℝ≥0} {W : Finset V}
    (hb : HasBoundedDistances W dMin dMax) {τ : ℕ} (hτ : 1 ≤ τ)
    (htop : dMax ≤ levelLambda dMin τ) (π : Fin τ → List V) :
    (dynMISLevel dMin π W τ).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  have hsub := dynMISLevel_subset dMin π W τ
  have hadj : (thresholdGraph V (levelLambda dMin τ)).Adj x y :=
    thresholdGraph_adj_iff.2 ⟨hne, (hb.le_dMax x (hsub hx) y (hsub hy)).trans htop⟩
  exact dynMISLevel_isIndepSet dMin π W hτ (le_refl τ) x hx y hy hadj

/-- Smallest index `i⋆ ∈ {0, ..., τ}` such that `|I_{i⋆}| ≤ k` (Section 2.2). -/
noncomputable def starIndex [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) : ℕ :=
  ((List.range (τ + 1)).find? fun i => decide ((dynMISLevel dMin π W i).card ≤ k)).getD τ

theorem starIndex_le [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) :
    starIndex dMin k π W ≤ τ := by
  unfold starIndex
  cases h : (List.range (τ + 1)).find? (fun i => decide ((dynMISLevel dMin π W i).card ≤ k)) with
  | none => exact le_refl τ
  | some j =>
    have hj : j < τ + 1 := List.mem_range.1 (List.mem_of_find?_eq_some h)
    dsimp only [Option.getD]
    omega

theorem card_dynMISLevel_starIndex_le [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) (htop : (dynMISLevel dMin π W τ).card ≤ k) :
    (dynMISLevel dMin π W (starIndex dMin k π W)).card ≤ k := by
  unfold starIndex
  cases h : (List.range (τ + 1)).find? (fun i => decide ((dynMISLevel dMin π W i).card ≤ k)) with
  | none => simpa using htop
  | some j =>
    dsimp only [Option.getD]
    have hp := List.find?_some h
    exact of_decide_eq_true hp

theorem lt_card_dynMISLevel_of_lt_starIndex [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) {i : ℕ} (hi : i < starIndex dMin k π W) :
    k < (dynMISLevel dMin π W i).card := by
  have hiτ : i < τ + 1 := Nat.lt_of_lt_of_le hi (Nat.le_succ_of_le (starIndex_le dMin k π W))
  unfold starIndex at hi
  cases h : (List.range (τ + 1)).find? (fun j => decide ((dynMISLevel dMin π W j).card ≤ k)) with
  | none =>
    have hfa := List.find?_eq_none.1 h i (List.mem_range.2 hiτ)
    have hnot : ¬ (dynMISLevel dMin π W i).card ≤ k := fun hle => by simp [hle] at hfa
    omega
  | some j =>
    rw [h] at hi
    dsimp only [Option.getD] at hi
    by_contra hle
    push Not at hle
    obtain ⟨_, idx, hidx_lt, hidx_eq, hbefore⟩ := List.find?_eq_some_iff_getElem.1 h
    have hidx_val : idx = j := by simpa [List.getElem_range] using hidx_eq
    have hib : i < idx := by omega
    have hf := hbefore i hib
    rw [List.getElem_range] at hf
    simp [hle] at hf

theorem starIndex_le_of_card_le [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) {i : ℕ} (hi : i ≤ τ)
    (hcard : (dynMISLevel dMin π W i).card ≤ k) :
    starIndex dMin k π W ≤ i := by
  have _ := hi
  by_contra hlt
  push Not at hlt
  exact (not_le_of_gt (lt_card_dynMISLevel_of_lt_starIndex dMin k π W hlt)) hcard

theorem starIndex_eq_zero_iff [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) (htop : (dynMISLevel dMin π W τ).card ≤ k) :
    starIndex dMin k π W = 0 ↔ W.card ≤ k := by
  constructor
  · intro h0
    have hcard := card_dynMISLevel_starIndex_le dMin k π W htop
    rwa [h0, dynMISLevel_zero] at hcard
  · intro hle
    exact Nat.eq_zero_of_le_zero (starIndex_le_of_card_le dMin k π W (Nat.zero_le τ) hle)

/-- `starIndex` is a stopping time with respect to the coordinate filtration: whether
`starIndex = i` depends only on the first `i` permutations. -/
theorem starIndex_is_stopping_time [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (W : Finset V) (htop : ∀ π : Fin τ → List V, (dynMISLevel dMin π W τ).card ≤ k)
    (i : ℕ) (hi : i ≤ τ) (π₁ π₂ : Fin τ → List V)
    (hpref : tuplePrefix hi π₁ = tuplePrefix hi π₂) :
    starIndex dMin k π₁ W = i ↔ starIndex dMin k π₂ W = i := by
  have heq_le : ∀ r ≤ i, dynMISLevel dMin π₁ W r = dynMISLevel dMin π₂ W r := by
    intro r hr
    refine dynMISLevel_eq_of_prefix dMin (hr.trans hi) ?_ W
    funext j
    exact congrFun hpref (Fin.castLE hr j)
  have hchar : ∀ (π : Fin τ → List V),
      starIndex dMin k π W = i ↔
        (dynMISLevel dMin π W i).card ≤ k ∧ ∀ r < i, k < (dynMISLevel dMin π W r).card := by
    intro π
    constructor
    · intro hEq
      refine ⟨hEq ▸ card_dynMISLevel_starIndex_le dMin k π W (htop π),
        fun r hr => lt_card_dynMISLevel_of_lt_starIndex dMin k π W (hEq.symm ▸ hr)⟩
    · rintro ⟨hle, hgt⟩
      have h1 := starIndex_le_of_card_le dMin k π W hi hle
      by_contra hne
      have hlt : starIndex dMin k π W < i := lt_of_le_of_ne h1 hne
      exact (not_le_of_gt (hgt _ hlt)) (card_dynMISLevel_starIndex_le dMin k π W (htop π))
  rw [hchar π₁, hchar π₂]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨heq_le i (le_refl i) ▸ h1, fun r hr => heq_le r hr.le ▸ h2 r hr⟩
  · exact ⟨(heq_le i (le_refl i)).symm ▸ h1, fun r hr => (heq_le r hr.le).symm ▸ h2 r hr⟩

/-- Lexicographic prefix output `S` of `Dynk` (Section 2.2): if `i⋆ = 0`, output `W`; otherwise
output `I_{i⋆}` union the first `k - |I_{i⋆}|` elements of `I_{i⋆ - 1} \ I_{i⋆}` under `≤`. -/
noncomputable def dynKCenterOutput [LinearOrder V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) : Finset V :=
  let j := starIndex dMin k π W
  if j = 0 then W
  else
    let Ij := dynMISLevel dMin π W j
    let Ijm1 := dynMISLevel dMin π W (j - 1)
    Ij ∪ (((Ijm1 \ Ij).sort (· ≤ ·)).take (k - Ij.card)).toFinset

theorem dynKCenterOutput_of_starIndex_eq_zero [LinearOrder V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) (h0 : starIndex dMin k π W = 0) :
    dynKCenterOutput dMin k π W = W := by
  unfold dynKCenterOutput
  simp [h0]

theorem dynKCenterOutput_of_starIndex_ne_zero [LinearOrder V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) (hne : starIndex dMin k π W ≠ 0) :
    let j := starIndex dMin k π W
    let Ij := dynMISLevel dMin π W j
    let Ijm1 := dynMISLevel dMin π W (j - 1)
    dynKCenterOutput dMin k π W =
      Ij ∪ (((Ijm1 \ Ij).sort (· ≤ ·)).take (k - Ij.card)).toFinset := by
  unfold dynKCenterOutput
  simp [hne]

theorem dynMISLevel_starIndex_subset_output [LinearOrder V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) :
    dynMISLevel dMin π W (starIndex dMin k π W) ⊆ dynKCenterOutput dMin k π W := by
  unfold dynKCenterOutput
  dsimp only
  split_ifs with h0
  · rw [h0, dynMISLevel_zero]
  · exact Finset.subset_union_left

theorem dynKCenterOutput_subset [LinearOrder V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) :
    dynKCenterOutput dMin k π W ⊆ W := by
  unfold dynKCenterOutput
  dsimp only
  split_ifs with h0
  · exact Finset.Subset.refl W
  · refine Finset.union_subset (dynMISLevel_subset dMin π W _) ?_
    intro x hx
    have hmem := List.mem_of_mem_take (List.mem_toFinset.1 hx)
    rw [Finset.mem_sort] at hmem
    exact dynMISLevel_subset dMin π W _ (Finset.mem_sdiff.1 hmem).1

theorem dynKCenterOutput_card_eq_min [LinearOrder V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) (htop : (dynMISLevel dMin π W τ).card ≤ k) :
    (dynKCenterOutput dMin k π W).card = min k W.card := by
  unfold dynKCenterOutput
  dsimp only
  set j := starIndex dMin k π W
  by_cases h0 : j = 0
  · simp only [h0, ↓reduceIte]
    have hWk : W.card ≤ k := (starIndex_eq_zero_iff dMin k π W htop).1 h0
    omega
  · simp only [h0, ↓reduceIte]
    set Ij := dynMISLevel dMin π W j
    set Ijm1 := dynMISLevel dMin π W (j - 1)
    have hIj_le : Ij.card ≤ k := card_dynMISLevel_starIndex_le dMin k π W htop
    have hk_lt_Ijm1 : k < Ijm1.card :=
      lt_card_dynMISLevel_of_lt_starIndex dMin k π W (by omega)
    have hk_lt_W : k < W.card :=
      lt_of_lt_of_le hk_lt_Ijm1 (Finset.card_le_card (dynMISLevel_subset dMin π W (j - 1)))
    have hsub : Ij ⊆ Ijm1 := dynMISLevel_antitone dMin π W (Nat.sub_le j 1)
    have hdiff_card : (Ijm1 \ Ij).card = Ijm1.card - Ij.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub]
    set l := (Ijm1 \ Ij).sort (· ≤ ·)
    have hnd : l.Nodup := Finset.sort_nodup _ _
    have hlen : l.length = (Ijm1 \ Ij).card := Finset.length_sort _
    have htake_nd : (l.take (k - Ij.card)).Nodup := hnd.sublist (List.take_sublist _ _)
    have hdisj : Disjoint Ij (l.take (k - Ij.card)).toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hm := List.mem_of_mem_take (List.mem_toFinset.1 hx2)
      rw [Finset.mem_sort] at hm
      exact (Finset.mem_sdiff.1 hm).2 hx1
    rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup htake_nd,
      List.length_take, hlen, hdiff_card]
    omega

theorem dynKCenterOutput_card_le [LinearOrder V] (dMin : ℝ≥0) {τ : ℕ} (k : ℕ)
    (π : Fin τ → List V) (W : Finset V) (htop : (dynMISLevel dMin π W τ).card ≤ k) :
    (dynKCenterOutput dMin k π W).card ≤ k := by
  rw [dynKCenterOutput_card_eq_min dMin k π W htop]
  exact Nat.min_le_left k W.card

/-! ### Section 2.3: Approximation Guarantee (`lem:apx:1`, `lem:apx:2`, 8-approx) -/

/-- **Lemma `lem:apx:1`** (Section 2.3): For every level `i ≤ τ`, `cl(I_i, W) ≤ 2 λ_i`. -/
theorem lem_apx_1 [DecidableEq V] (dMin : ℝ≥0) {U W : Finset V} (hWU : W ⊆ U) {τ : ℕ}
    {π : Fin τ → List V} (hπ : IsPermTuple U π) {i : ℕ} (hi : i ≤ τ) :
    clusterCost (dynMISLevel dMin π W i) W ≤ (2 * levelLambda dMin i : ℝ≥0∞) := by
  induction i with
  | zero =>
    rw [dynMISLevel_zero, clusterCost_self]
    exact bot_le
  | succ i ih =>
    have hih := ih (Nat.le_of_succ_le hi)
    have hcoe : (2 * levelLambda dMin (i + 1) : ℝ≥0∞) =
        ((2 * levelLambda dMin (i + 1) : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rfl
    rw [hcoe, clusterCost_le_coe_iff]
    intro x hx
    have hcoe_prev : (2 * levelLambda dMin i : ℝ≥0∞) =
        ((2 * levelLambda dMin i : ℝ≥0) : ℝ≥0∞) := by
      push_cast; rfl
    rw [hcoe_prev, clusterCost_le_coe_iff] at hih
    obtain ⟨y, hy, hxy⟩ := hih x hx
    by_cases hy' : y ∈ dynMISLevel dMin π W (i + 1)
    · refine ⟨y, hy', hxy.trans ?_⟩
      rw [levelLambda_succ]
      calc 2 * levelLambda dMin i = 1 * (2 * levelLambda dMin i) := (one_mul _).symm
        _ ≤ 2 * (2 * levelLambda dMin i) := mul_le_mul_of_nonneg_right (by norm_num) bot_le
    · obtain ⟨z, hz, hadj⟩ := dynMISLevel_maximal dMin hWU hπ hi hy hy'
      refine ⟨z, hz, (nndist_triangle x y z).trans ?_⟩
      have hyz : nndist y z ≤ levelLambda dMin (i + 1) := (thresholdGraph_adj_iff.1 hadj).2
      rw [levelLambda_succ] at hyz ⊢
      have hsum : 2 * levelLambda dMin i + 2 * levelLambda dMin i = 2 * (2 * levelLambda dMin i) :=
        by ring
      calc nndist x y + nndist y z
          ≤ 2 * levelLambda dMin i + 2 * levelLambda dMin i := add_le_add hxy hyz
        _ = 2 * (2 * levelLambda dMin i) := hsum

/-- Strict form of **Lemma `lem:apx:2`** (Section 2.3): if `I ⊆ W` is an independent set of
`thresholdGraph V lam` with `|I| > k`, then `lam < 2 · Opt_k(W)`. -/
theorem lem_apx_2_strict {W I : Finset V} (hIW : I ⊆ W) {lam : ℝ≥0}
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ (thresholdGraph V lam).Adj x y)
    {k : ℕ} (hk : k < I.card) :
    (lam : ℝ≥0∞) < 2 * optKCenter k W := by
  obtain ⟨S, _, hScard, hSopt⟩ := exists_optKCenter k W
  rw [← hSopt]
  by_cases htop : clusterCost S W = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    exact ENNReal.coe_lt_top
  · set r : ℝ≥0 := (clusterCost S W).toNNReal
    have hr : (r : ℝ≥0∞) = clusterCost S W := ENNReal.coe_toNNReal htop
    rw [← hr]
    have h2r : 2 * (r : ℝ≥0∞) = ((2 * r : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    rw [h2r, ENNReal.coe_lt_coe]
    by_contra hle
    push Not at hle
    have hcov : ∀ x ∈ I, ∃ c ∈ S, nndist x c ≤ r := fun x hx =>
      clusterCost_le_coe_iff.1 hr.ge x (hIW hx)
    classical
    choose c hcS hcdist using hcov
    have hcard_lt : S.card < I.card := lt_of_le_of_lt hScard hk
    have hmaps : ∀ x ∈ I, (if hx : x ∈ I then c x hx else x) ∈ S := fun x hx => by
      simp only [hx, ↓reduceDIte]; exact hcS x hx
    obtain ⟨x, hx, y, hy, hxy, hceq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
    simp only [hx, hy, ↓reduceDIte] at hceq
    have hdist : nndist x y ≤ lam := by
      calc nndist x y
          ≤ nndist x (c x hx) + nndist (c x hx) y := nndist_triangle _ _ _
        _ = nndist x (c x hx) + nndist y (c y hy) := by rw [nndist_comm (c x hx) y, hceq]
        _ ≤ r + r := add_le_add (hcdist x hx) (hcdist y hy)
        _ = 2 * r := (two_mul r).symm
        _ ≤ lam := hle
    exact hind x hx y hy (thresholdGraph_adj_iff.2 ⟨hxy, hdist⟩)

/-- **Lemma `lem:apx:2`** (Section 2.3): For each `1 ≤ i ≤ τ` with `|I_i| > k`,
`λ_i ≤ 2 · Opt_k(W)`. -/
theorem lem_apx_2 [DecidableEq V] (dMin : ℝ≥0) {τ : ℕ} (π : Fin τ → List V) (W : Finset V)
    {i k : ℕ} (hi1 : 1 ≤ i) (hiτ : i ≤ τ) (hcard : k < (dynMISLevel dMin π W i).card) :
    (levelLambda dMin i : ℝ≥0∞) ≤ 2 * optKCenter k W :=
  (lem_apx_2_strict (dynMISLevel_subset dMin π W i)
    (dynMISLevel_isIndepSet dMin π W hi1 hiτ) hcard).le

/-- Deterministic `8`-approximation guarantee of `Dynk` (Section 2.3): for every valid permutation
tuple `π`, `cl(S, W) ≤ 8 · Opt_k(W)`. -/
theorem dynKCenterOutput_eight_approx [LinearOrder V] {dMin dMax : ℝ≥0} {U W : Finset V}
    (hWU : W ⊆ U) (hb : HasBoundedDistances W dMin dMax) {τ k : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k)
    (htop : dMax ≤ levelLambda dMin τ) {π : Fin τ → List V} (hπ : IsPermTuple U π) :
    clusterCost (dynKCenterOutput dMin k π W) W ≤ 8 * optKCenter k W := by
  have htop_card : (dynMISLevel dMin π W τ).card ≤ k :=
    (card_dynMISLevel_top_le_one hb hτ htop π).trans hk
  set j := starIndex dMin k π W
  by_cases h0 : j = 0
  · have hEq : dynKCenterOutput dMin k π W = W := by
      unfold dynKCenterOutput; simp [j, h0]
    rw [hEq, clusterCost_self]
    exact bot_le
  · have hj_le : j ≤ τ := starIndex_le dMin k π W
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero h0
    have hgt : k < (dynMISLevel dMin π W (j - 1)).card :=
      lt_card_dynMISLevel_of_lt_starIndex dMin k π W (by omega)
    have hcl_S : clusterCost (dynKCenterOutput dMin k π W) W ≤
        clusterCost (dynMISLevel dMin π W j) W :=
      clusterCost_anti_left (dynMISLevel_starIndex_subset_output dMin k π W)
    have hcl_Ij : clusterCost (dynMISLevel dMin π W j) W ≤ (2 * levelLambda dMin j : ℝ≥0∞) :=
      lem_apx_1 dMin hWU hπ hj_le
    by_cases hj_eq1 : j = 1
    · -- Since `j = 1`, `k < |W|`, so `λ_1 = dMin / 2 ≤ 2 Opt_k(W)`, giving `2 λ_1 ≤ 4 Opt_k(W)`.
      have hkW : k < W.card := by simpa [hj_eq1, dynMISLevel_zero] using hgt
      have hlam1_ind : ∀ x ∈ W, ∀ y ∈ W, ¬ (thresholdGraph V (levelLambda dMin 1)).Adj x y := by
        intro x hx y hy hadj
        obtain ⟨hne, hdist⟩ := thresholdGraph_adj_iff.1 hadj
        have hdmin := hb.dMin_le x hx y hy hne
        have hlt : levelLambda dMin 1 < dMin := by
          have hpos : (0 : ℝ≥0) < dMin := hb.dMin_pos
          have heq : levelLambda dMin 1 = dMin / 2 := by simp [levelLambda]; ring
          rw [heq]; exact NNReal.half_lt_self hpos.ne'
        exact (not_le_of_gt (hdist.trans_lt hlt)) hdmin
      have hopt : (levelLambda dMin 1 : ℝ≥0∞) ≤ 2 * optKCenter k W :=
        (lem_apx_2_strict (Finset.Subset.refl W) hlam1_ind hkW).le
      calc clusterCost (dynKCenterOutput dMin k π W) W
          ≤ (2 * levelLambda dMin 1 : ℝ≥0∞) := hcl_S.trans (by simpa [hj_eq1] using hcl_Ij)
        _ ≤ 2 * (2 * optKCenter k W) := by gcongr
        _ = 4 * optKCenter k W := by rw [← mul_assoc]; norm_num
        _ ≤ 8 * optKCenter k W := by gcongr; norm_num
    · have hjm1_ge1 : 1 ≤ j - 1 := by omega
      have hjm1_le : j - 1 ≤ τ := by omega
      have hopt := lem_apx_2 dMin π W hjm1_ge1 hjm1_le hgt
      have hlam_eq : (levelLambda dMin j : ℝ≥0∞) = 2 * (levelLambda dMin (j - 1) : ℝ≥0∞) := by
        have hjeq : j = (j - 1) + 1 := by omega
        conv_lhs => rw [hjeq, levelLambda_succ]
        push_cast; rfl
      calc clusterCost (dynKCenterOutput dMin k π W) W
          ≤ (2 * levelLambda dMin j : ℝ≥0∞) := hcl_S.trans hcl_Ij
        _ = 4 * (levelLambda dMin (j - 1) : ℝ≥0∞) := by
            rw [hlam_eq, ← mul_assoc]; norm_num
        _ ≤ 4 * (2 * optKCenter k W) := by gcongr
        _ = 8 * optKCenter k W := by rw [← mul_assoc]; norm_num

end DynKCenterCore

end Papers.arxiv_2410_11470
