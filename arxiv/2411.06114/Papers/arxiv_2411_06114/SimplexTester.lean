module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06114.Defs
public import Papers.arxiv_2411_06114.RealRAM
public import Papers.arxiv_2411_06114.RealRAMLinAlg
public import Papers.arxiv_2411_06114.ExactMedian

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact `O(d^2)` Real-RAM Simplex Membership Testers

Constructs a precomputed `O(d^2)`-query barycentric-coordinate membership oracle `SimplexTester d`
for any `m`-simplex (`0 ≤ m ≤ d`) given by an affinely independent vertex list `W` in `ℝ^d`.

## Main definitions

- `SimplexTester`: precomputed inverse basis matrix `B = A⁻¹` and base vertex `v₀` for a simplex.
- `rBuildSimplexTester`: exact real-RAM builder completing the `m` edge vectors of `W` with
  standard basis vectors and inverting the resulting `d × d` matrix via `rSolveSquare`.
- `rMemSimplex`: `O(d^2)` real-RAM exact membership test `q ∈ convexHull ℝ {w | w ∈ W}`.

## Main results

- `ramSteps_rMemSimplex_le`: `ramSteps (rMemSimplex t q) ≤ 2 * d * d + 5 * d + 2`.
- `ramSteps_rBuildSimplexTester_le`: explicit `O_d(1)` preprocessing step bound.
- `ramEval_rBuildSimplexTester_of_affineIndep`: every nonempty affinely independent vertex list `W`
  yields an exact membership tester satisfying `ramEval (rMemSimplex t q) = true ↔ q ∈
  convexHull ℝ {w | w ∈ W}`.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Square-Matrix Linear-Algebra Helpers -/

/-- If a `d × d` matrix `M` has linearly independent rows, then `M x = 0 → x = 0`. -/
public theorem eq_zero_of_rowsLinearIndependent {d : ℕ} {M : Fin d → Fin d → ℝ}
    (hind : RowsLinearIndependent M) {x : Fin d → ℝ}
    (hsol : ∀ r : Fin d, ∑ j : Fin d, M r j * x j = 0) : x = 0 := by
  have hli : LinearIndependent ℝ M := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∀ j : Fin d, ∑ r : Fin d, c r * M r j = 0 := by
      intro j
      have := congrFun hc j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    exact fun r => congrFun ((rowsLinearIndependent_iff.mp hind) c hc') r
  have hspan : Submodule.span ℝ (Set.range M) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
  funext j
  have hmem : (Pi.single j (1 : ℝ) : Fin d → ℝ) ∈ Submodule.span ℝ (Set.range M) := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h1 : x j = ∑ k : Fin d, (Pi.single j (1 : ℝ) : Fin d → ℝ) k * x k := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1, ← hc]
  calc
    ∑ k : Fin d, (∑ r : Fin d, c r • M r) k * x k
        = ∑ k : Fin d, ∑ r : Fin d, c r * (M r k * x k) := by
          apply Finset.sum_congr rfl; intro k _
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro r _; ring
    _ = ∑ r : Fin d, c r * ∑ k : Fin d, M r k * x k := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum]
    _ = 0 := by
          apply Finset.sum_eq_zero; intro r _
          rw [hsol r, mul_zero]

/-- For a square `d × d` matrix, linearly independent columns imply linearly independent rows. -/
public theorem rowsLinearIndependent_of_cols {d : ℕ} {M : Fin d → Fin d → ℝ}
    (hcols : LinearIndependent ℝ (fun j : Fin d => (fun i : Fin d => M i j))) :
    RowsLinearIndependent M := by
  have hspan : Submodule.span ℝ (Set.range (fun j : Fin d => (fun i : Fin d => M i j))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hcols, Fintype.card_fin, Module.finrank_fin_fun]
  rw [rowsLinearIndependent_iff]
  intro c hc
  funext r
  have hmem : (Pi.single r (1 : ℝ) : Fin d → ℝ) ∈
      Submodule.span ℝ (Set.range (fun j : Fin d => (fun i : Fin d => M i j))) := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨a, ha⟩ := hmem
  have h1 : c r = ∑ i : Fin d, c i * (Pi.single r (1 : ℝ) : Fin d → ℝ) i := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [h1, ← ha]
  calc
    ∑ i : Fin d, c i * (∑ j : Fin d, a j • (fun k => M k j)) i
        = ∑ i : Fin d, ∑ j : Fin d, a j * (c i * M i j) := by
          apply Finset.sum_congr rfl; intro i _
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
    _ = ∑ j : Fin d, a j * ∑ i : Fin d, c i * M i j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
    _ = 0 := by
          apply Finset.sum_eq_zero; intro j _
          rw [hc j, mul_zero]

/-! ### `SimplexTester d` Structure and `O(d^2)` Query `rMemSimplex` -/

/-- Precomputed barycentric membership tester for a `dim`-simplex with base vertex `base` and
inverse completion matrix `invMat` (`0 ≤ dim ≤ d`). -/
@[ext]
public structure SimplexTester (d : ℕ) : Type where
  /-- Base vertex `v₀` of the simplex. -/
  base : Point d
  /-- Affine dimension `m` of the simplex (`0 ≤ m ≤ d`, so it has `m + 1` vertices). -/
  dim : ℕ
  /-- Inverse of the `d × d` basis completion matrix `[v₁ - v₀ | ... | v_m - v₀ | e_{i₁} | ...]`. -/
  invMat : Fin d → Fin d → ℝ

/-- Check `∀ i < k, P i` for a `RealRAM Bool` predicate in `≤ k * c` steps. -/
private def rAllFin {d : ℕ} (P : Fin d → RealRAM Bool) : (k : ℕ) → k ≤ d → RealRAM Bool
  | 0, _ => pure true
  | k + 1, hk => do
    let prev ← rAllFin P k (Nat.le_of_succ_le hk)
    let cur ← P ⟨k, hk⟩
    pure (prev && cur)

private lemma ramSteps_rAllFin_le {d c : ℕ} {P : Fin d → RealRAM Bool}
    (hP : ∀ i, ramSteps (P i) ≤ c) :
    ∀ (k : ℕ) (hk : k ≤ d), ramSteps (rAllFin P k hk) ≤ k * c
  | 0, _ => by simp [rAllFin]
  | k + 1, hk => by
      simp only [rAllFin, ramSteps_bind, ramSteps_pure, add_zero]
      have h1 := ramSteps_rAllFin_le hP k (Nat.le_of_succ_le hk)
      have h2 := hP ⟨k, hk⟩
      have : (k + 1) * c = k * c + c := by ring
      omega

private lemma ramEval_rAllFin_eq_true {d : ℕ} (P : Fin d → RealRAM Bool) :
    ∀ (k : ℕ) (hk : k ≤ d),
      ramEval (rAllFin P k hk) = true ↔ ∀ i : Fin d, i.1 < k → ramEval (P i) = true
  | 0, _ => by simp [rAllFin]
  | k + 1, hk => by
      simp only [rAllFin, ramEval_bind, ramEval_pure, Bool.and_eq_true]
      rw [ramEval_rAllFin_eq_true P k (Nat.le_of_succ_le hk)]
      constructor
      · rintro ⟨hprev, hcur⟩ i hi
        by_cases hlt : i.1 < k
        · exact hprev i hlt
        · have heq : i = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          rwa [heq]
      · intro hall
        exact ⟨fun i hi => hall i (by omega), hall ⟨k, hk⟩ (by dsimp; omega)⟩

/-- Exact `O(d^2)` real-RAM simplex membership query `rMemSimplex t q`. -/
public def rMemSimplex {d : ℕ} (t : SimplexTester d) (q : Point d) : RealRAM Bool := do
  let diff ← rTabulate d (fun j => rSub (q j) (t.base j))
  let coords ← rTabulate d (fun i => rDot (t.invMat i) diff)
  let okNonneg ← rAllFin (fun i => if i.1 < t.dim then rLe 0 (coords i) else pure true) d le_rfl
  let okZero ← rAllFin (fun i => if t.dim ≤ i.1 then rEq (coords i) 0 else pure true) d le_rfl
  let s ← rFinSum d (fun i => if i.1 < t.dim then coords i else 0)
  let okSum ← rLe s 1
  pure (okNonneg && okZero && okSum)

public theorem ramSteps_rMemSimplex_le {d : ℕ} (t : SimplexTester d) (q : Point d) :
    ramSteps (rMemSimplex t q) ≤ 2 * d * d + 5 * d + 2 := by
  simp only [rMemSimplex, ramSteps_bind, ramSteps_pure, add_zero, ramSteps_rFinSum, ramSteps_rLe]
  have h1 : ramSteps (rTabulate d (fun j => rSub (q j) (t.base j))) ≤ d * 1 :=
    ramSteps_rTabulate_le (fun _ => by simp [ramSteps_rSub])
  have h2 : ramSteps (rTabulate d (fun i =>
      rDot (t.invMat i) (ramEval (rTabulate d (fun j => rSub (q j) (t.base j)))))) ≤
      d * (2 * d) :=
    ramSteps_rTabulate_le (fun _ => by simp [ramSteps_rDot])
  have h3 : ramSteps (rAllFin (fun i =>
      if i.1 < t.dim then
        rLe 0 (ramEval (rTabulate d (fun i =>
          rDot (t.invMat i) (ramEval (rTabulate d (fun j => rSub (q j) (t.base j)))))) i)
      else pure true) d le_rfl) ≤ d * 1 :=
    ramSteps_rAllFin_le (fun _ => by split_ifs <;> simp [ramSteps_rLe]) d le_rfl
  have h4 : ramSteps (rAllFin (fun i =>
      if t.dim ≤ i.1 then
        rEq (ramEval (rTabulate d (fun i =>
          rDot (t.invMat i) (ramEval (rTabulate d (fun j => rSub (q j) (t.base j)))))) i) 0
      else pure true) d le_rfl) ≤ d * 2 :=
    ramSteps_rAllFin_le (fun _ => by split_ifs <;> simp [ramSteps_rEq]) d le_rfl
  have hd2 : d * (2 * d) = 2 * d * d := by ring
  omega

public theorem ramEval_rMemSimplex_iff {d : ℕ} (t : SimplexTester d) (q : Point d) :
    ramEval (rMemSimplex t q) = true ↔
      let c : Fin d → ℝ := fun i => ∑ j : Fin d, t.invMat i j * (q j - t.base j)
      (∀ i : Fin d, i.1 < t.dim → 0 ≤ c i) ∧
      (∀ i : Fin d, t.dim ≤ i.1 → c i = 0) ∧
      (∑ i : Fin d, if i.1 < t.dim then c i else 0) ≤ 1 := by
  simp only [rMemSimplex, ramEval_bind, ramEval_pure, ramEval_rTabulate, ramEval_rSub,
    ramEval_rDot, ramEval_rFinSum, Bool.and_eq_true, ramEval_rAllFin_eq_true, ramEval_rLe_eq_true]
  constructor
  · rintro ⟨⟨hnn, hz⟩, hsum⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, hsum⟩
    · have := hnn i i.2
      simp only [hi, ↓reduceIte, ramEval_rLe_eq_true] at this
      exact this
    · have := hz i i.2
      simp only [hi, ↓reduceIte, ramEval_rEq_eq_true] at this
      exact this
  · rintro ⟨hnn, hz, hsum⟩
    refine ⟨⟨fun i _ => ?_, fun i _ => ?_⟩, hsum⟩
    · split_ifs with hi
      · exact (ramEval_rLe_eq_true _ _).mpr (hnn i hi)
      · simp
    · split_ifs with hi
      · exact (ramEval_rEq_eq_true _ _).mpr (hz i hi)
      · simp

/-! ### Exact Matrix-Inversion Builder `rBuildSimplexTester` -/

/-- Build the candidate `d × d` matrix `A` whose first `rest.length` columns are `rest[j] - v₀`
and remaining columns are the standard basis vectors indexed by `sub`. -/
private def buildCompletionMat {d : ℕ} (v₀ : Point d) (rest : List (Point d))
    (sub : List (Fin d)) : Fin d → Fin d → ℝ :=
  fun i j =>
    if hj : j.1 < rest.length then
      (rest[j.1]'hj) i - v₀ i
    else if hk : j.1 - rest.length < sub.length then
      if i = sub[j.1 - rest.length]'hk then 1 else 0
    else
      0

/-- Check in `RealRAM` whether `A * B = I_d`. -/
private def rCheckMatMulId {d : ℕ} (A B : Fin d → Fin d → ℝ) : RealRAM Bool :=
  rAllFin (fun i =>
    rAllFin (fun k => do
      let dot ← rDot (A i) (fun j => B j k)
      rEq dot (if i = k then 1 else 0)) d le_rfl) d le_rfl

private lemma ramSteps_rCheckMatMulId_le {d : ℕ} (A B : Fin d → Fin d → ℝ) :
    ramSteps (rCheckMatMulId A B) ≤ d * (d * (2 * d + 2)) := by
  unfold rCheckMatMulId
  apply ramSteps_rAllFin_le
  intro i
  apply ramSteps_rAllFin_le
  intro k
  simp only [ramSteps_bind, ramSteps_rDot, ramSteps_rEq]
  omega

private lemma ramEval_rCheckMatMulId_eq_true {d : ℕ} (A B : Fin d → Fin d → ℝ) :
    ramEval (rCheckMatMulId A B) = true ↔
      ∀ i k : Fin d, ∑ j : Fin d, A i j * B j k = if i = k then 1 else 0 := by
  unfold rCheckMatMulId
  simp only [ramEval_rAllFin_eq_true, ramEval_bind, ramEval_rDot, ramEval_rEq_eq_true]
  constructor
  · intro h i k; exact h i i.2 k k.2
  · intro h i _ k _; exact h i k

/-- Attempt to invert a `d × d` matrix `A` via `d` calls to `rSolveSquare`, certifying
`A * B = I`. -/
private def rInvertSquare {d : ℕ} (A : Fin d → Fin d → ℝ) :
    RealRAM (Option (Fin d → Fin d → ℝ)) := do
  let cols ← rTabulate d (fun k => rSolveSquare A (fun i => if i = k then 1 else 0))
  let B : Fin d → Fin d → ℝ := fun r k =>
    match cols k with
    | some v => v r
    | none => 0
  let ok ← rCheckMatMulId A B
  if ok then pure (some B) else pure none

private lemma ramSteps_rInvertSquare_le {d : ℕ} (A : Fin d → Fin d → ℝ) :
    ramSteps (rInvertSquare A) ≤ d * (d * (2 * d * d + 6 * d + 2) + 1) + d * (d * (2 * d + 2)) := by
  simp only [rInvertSquare, ramSteps_bind]
  have h1 : ramSteps (rTabulate d (fun k => rSolveSquare A (fun i => if i = k then 1 else 0))) ≤
      d * (d * (2 * d * d + 6 * d + 2) + 1) :=
    ramSteps_rTabulate_le (fun k => ramSteps_rSolveSquare_le A _)
  have h2 := ramSteps_rCheckMatMulId_le A (fun r k =>
    match ramEval (rTabulate d (fun k => rSolveSquare A (fun i => if i = k then 1 else 0))) k with
    | some v => v r
    | none => 0)
  split_ifs <;> simp only [ramSteps_pure, add_zero] <;> omega

private lemma ramEval_rInvertSquare_some_iff {d : ℕ} (A B : Fin d → Fin d → ℝ)
    (h : ramEval (rInvertSquare A) = some B) :
    ∀ i k : Fin d, ∑ j : Fin d, A i j * B j k = if i = k then 1 else 0 := by
  simp only [rInvertSquare, ramEval_bind] at h
  split_ifs at h with hok
  · simp only [ramEval_pure, Option.some.injEq] at h
    subst h
    exact (ramEval_rCheckMatMulId_eq_true A _).mp hok
  · simp at h

private lemma ramEval_rInvertSquare_of_rowsIndep {d : ℕ} {A : Fin d → Fin d → ℝ}
    (hind : RowsLinearIndependent A) :
    ∃ B : Fin d → Fin d → ℝ,
      ramEval (rInvertSquare A) = some B ∧
      ∀ i k : Fin d, ∑ j : Fin d, A i j * B j k = if i = k then 1 else 0 := by
  have hcol : ∀ k : Fin d, ∃ v : Point d,
      ramEval (rSolveSquare A (fun i => if i = k then 1 else 0)) = some v ∧
      ∀ i : Fin d, ∑ j : Fin d, A i j * v j = if i = k then 1 else 0 :=
    fun k => ramEval_rSolveSquare_of_rowsIndep hind
  let B : Fin d → Fin d → ℝ := fun r k =>
    match ramEval (rSolveSquare A (fun i => if i = k then 1 else 0)) with
    | some v => v r
    | none => 0
  have hmul : ∀ i k : Fin d, ∑ j : Fin d, A i j * B j k = if i = k then 1 else 0 := by
    intro i k
    obtain ⟨v, hv_eq, hv_sol⟩ := hcol k
    simpa [B, hv_eq] using hv_sol i
  refine ⟨B, ?_, hmul⟩
  simp only [rInvertSquare, ramEval_bind, ramEval_ite, ramEval_pure, ramEval_rTabulate]
  have hok : ramEval (rCheckMatMulId A B) = true :=
    (ramEval_rCheckMatMulId_eq_true A B).mpr hmul
  change (if ramEval (rCheckMatMulId A B) = true then some B else none) = some B
  simp [hok]

/-- Try candidate standard-basis completions in order until one yields an invertible `d × d`
matrix. -/
private def rTryCompletions {d : ℕ} (v₀ : Point d) (rest : List (Point d)) :
    List (List (Fin d)) → RealRAM (Option (SimplexTester d))
  | [] => pure none
  | sub :: subs => do
    let A := buildCompletionMat v₀ rest sub
    let invOpt ← rInvertSquare A
    match invOpt with
    | some B => pure (some ⟨v₀, rest.length, B⟩)
    | none => rTryCompletions v₀ rest subs

/-- Build an exact `SimplexTester d` for a vertex list `W` in `O_d(1)` real-RAM steps. -/
public def rBuildSimplexTester {d : ℕ} (W : List (Point d)) :
    RealRAM (Option (SimplexTester d)) :=
  match W with
  | [] => pure none
  | v₀ :: rest =>
    if rest.length ≤ d then
      rTryCompletions v₀ rest (kSublists (d - rest.length) (List.finRange d))
    else
      pure none

/-- Explicit `O_d(1)` step-count constant for `rBuildSimplexTester`. -/
public def buildTesterStepBound (d : ℕ) : ℕ :=
  2 ^ d * (d * (d * (2 * d * d + 6 * d + 2) + 1) + d * (d * (2 * d + 2)))

public theorem ramSteps_rBuildSimplexTester_le {d : ℕ} (W : List (Point d)) :
    ramSteps (rBuildSimplexTester W) ≤ buildTesterStepBound d := by
  have htry : ∀ (v₀ : Point d) (rest : List (Point d)) (subs : List (List (Fin d))),
      ramSteps (rTryCompletions v₀ rest subs) ≤
        subs.length * (d * (d * (2 * d * d + 6 * d + 2) + 1) + d * (d * (2 * d + 2))) := by
    intro v₀ rest subs
    induction subs with
    | nil => simp [rTryCompletions]
    | cons sub tail ih =>
      simp only [rTryCompletions, ramSteps_bind, List.length_cons]
      have h1 := ramSteps_rInvertSquare_le (buildCompletionMat v₀ rest sub)
      set c := d * (d * (2 * d * d + 6 * d + 2) + 1) + d * (d * (2 * d + 2))
      have heq : (tail.length + 1) * c = c + tail.length * c := by ring
      cases ramEval (rInvertSquare (buildCompletionMat v₀ rest sub)) with
      | some _ => simp only [ramSteps_pure, add_zero]; omega
      | none => dsimp only; omega
  cases W with
  | nil => simp [rBuildSimplexTester]
  | cons v₀ rest =>
    simp only [rBuildSimplexTester]
    split_ifs
    · have h1 := htry v₀ rest (kSublists (d - rest.length) (List.finRange d))
      rw [length_kSublists, List.length_finRange] at h1
      have hch : d.choose (d - rest.length) ≤ 2 ^ d := by
        calc
          d.choose (d - rest.length) ≤ ∑ k ∈ Finset.range (d + 1), d.choose k := by
            apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            rw [Finset.mem_range]; omega
          _ = 2 ^ d := Nat.sum_range_choose d
      exact le_trans h1 (Nat.mul_le_mul_right _ hch)
    · simp

/-- Exact convex-hull characterization of `rMemSimplex` whenever `A * B = I_d` and
`rest.length ≤ d`. -/
private lemma mem_simplex_iff_of_inv {d : ℕ} {v₀ : Point d} {rest : List (Point d)}
    (hlen : rest.length ≤ d) {sub : List (Fin d)} {B : Fin d → Fin d → ℝ}
    (hmul : ∀ i k : Fin d, ∑ j : Fin d, buildCompletionMat v₀ rest sub i j * B j k =
      if i = k then 1 else 0) (q : Point d) :
    ramEval (rMemSimplex ⟨v₀, rest.length, B⟩ q) = true ↔
      q ∈ convexHull ℝ {w : Point d | w ∈ v₀ :: rest} := by
  set A := buildCompletionMat v₀ rest sub
  -- By `Matrix.mul_eq_one_comm_of_equiv`, `A * B = 1` implies `B * A = 1` too!
  have hAB : Matrix.of A * Matrix.of B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    exact hmul i k
  have hBA : Matrix.of B * Matrix.of A = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin d))).mp hAB
  have hBA_entry : ∀ i k : Fin d, ∑ j : Fin d, B i j * A j k = if i = k then 1 else 0 := by
    intro i k
    have := congrFun (congrFun hBA i) k
    simpa [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] using this
  -- Let `c = B (q - v₀)`. Then `A c = q - v₀`, and `c` is unique with this property.
  let c : Fin d → ℝ := fun i => ∑ j : Fin d, B i j * (q j - v₀ j)
  have hAc : ∀ i : Fin d, ∑ j : Fin d, A i j * c j = q i - v₀ i := by
    intro i
    calc
      ∑ j : Fin d, A i j * c j
          = ∑ j : Fin d, ∑ k : Fin d, (A i j * B j k) * (q k - v₀ k) := by
            apply Finset.sum_congr rfl; intro j _
            simp only [c, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ k : Fin d, (∑ j : Fin d, A i j * B j k) * (q k - v₀ k) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_mul]
      _ = ∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (q k - v₀ k) := by
            apply Finset.sum_congr rfl; intro k _; rw [hmul i k]
      _ = q i - v₀ i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ i) h
  have huniq : ∀ y : Fin d → ℝ, (∀ i : Fin d, ∑ j : Fin d, A i j * y j = q i - v₀ i) → y = c := by
    intro y hy
    funext i
    calc
      y i = ∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * y k := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ i) h
      _ = ∑ k : Fin d, (∑ j : Fin d, B i j * A j k) * y k := by
            apply Finset.sum_congr rfl; intro k _; rw [hBA_entry i k]
      _ = ∑ j : Fin d, B i j * (∑ k : Fin d, A j k * y k) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = c i := by
            apply Finset.sum_congr rfl; intro j _; rw [hy j]
  rw [ramEval_rMemSimplex_iff]
  constructor
  · rintro ⟨hnn, hz, hsum⟩
    -- Express `q` as a convex combination of `v₀ :: rest` using barycentric weights.
    let m := rest.length
    let pts : Fin (m + 1) → Point d := fun k =>
      if hk : k.1 = 0 then v₀ else rest[k.1 - 1]'(by omega)
    let w : Fin (m + 1) → ℝ := fun k =>
      if hk : k.1 = 0 then 1 - ∑ j : Fin d, if j.1 < m then c j else 0
      else c ⟨k.1 - 1, by omega⟩
    have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), 0 ≤ w k := by
      intro k _
      dsimp only [w]
      split_ifs with hk
      · linarith
      · exact hnn ⟨k.1 - 1, by omega⟩ (by dsimp; omega)
    have hsum_tail : ∑ k : Fin m, c ⟨k.1, by omega⟩ =
        ∑ j : Fin d, if j.1 < m then c j else 0 := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun (j : Fin d) hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro j₁ _ j₂ _ hEq
        exact Fin.ext (by simpa using congrArg Fin.val hEq)
      · intro k _
        exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩,
          by apply Fin.ext; rfl⟩
    have hw_sum : ∑ k : Fin (m + 1), w k = 1 := by
      rw [Fin.sum_univ_succ]
      have h0 : w 0 = 1 - ∑ j : Fin d, if j.1 < m then c j else 0 := by simp [w]
      have hsucc : ∑ k : Fin m, w k.succ = ∑ k : Fin m, c ⟨k.1, by omega⟩ := by
        apply Finset.sum_congr rfl; intro k _; simp [w]
      rw [h0, hsucc, hsum_tail]
      ring
    have hpts_mem : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
        pts k ∈ {w : Point d | w ∈ v₀ :: rest} := by
      intro k _
      dsimp only [pts, Set.mem_ofPred_eq]
      split_ifs with hk
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.getElem_mem _)
    have hcm := Finset.centerMass_mem_convexHull Finset.univ hw_nn (by linarith) hpts_mem
    have hq_eq : q = Finset.univ.centerMass w pts := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_succ]
      have h0 : (w 0 • pts 0) i = (1 - ∑ j : Fin d, if j.1 < m then c j else 0) * v₀ i := by
        simp [w, pts]
      have hsucc : ∑ k : Fin m, (w k.succ • pts k.succ) i =
          ∑ k : Fin m, c ⟨k.1, by omega⟩ * (rest[k.1]'k.2) i := by
        apply Finset.sum_congr rfl; intro k _; simp [w, pts]
      have hdiff_sum :
          ∑ k : Fin m, c ⟨k.1, by omega⟩ * ((rest[k.1]'k.2) i - v₀ i) = q i - v₀ i := by
        have hAc' := hAc i
        rw [← hAc']
        have hfil : ∑ j : Fin d, A i j * c j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < m), A i j * c j := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j _ hnot
          have hge : m ≤ j.1 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
          have hcj : c j = 0 := hz j hge
          rw [hcj, mul_zero]
        rw [hfil]
        symm
        refine Finset.sum_bij (fun (j : Fin d) hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro j₁ _ j₂ _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
        · intro k _
          exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩,
            by apply Fin.ext; rfl⟩
        · intro j hj
          have hlt : j.1 < rest.length := (Finset.mem_filter.mp hj).2
          simp only [A, buildCompletionMat, hlt, ↓reduceDIte]
          ring
      have hlin : ∑ k : Fin m, c ⟨k.1, by omega⟩ * ((rest[k.1]'k.2) i - v₀ i) =
          (∑ k : Fin m, c ⟨k.1, by omega⟩ * (rest[k.1]'k.2) i) -
            (∑ k : Fin m, c ⟨k.1, by omega⟩) * v₀ i := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [h0, hsucc, ← hsum_tail]
      linarith
    rwa [hq_eq]
  · intro hmem
    -- Show `convexHull ℝ {w | w ∈ v₀ :: rest} ⊆ S` where `S` enforces the 3 inequalities.
    let S : Set (Point d) := {x : Point d |
      ∃ y : Fin d → ℝ,
        (∀ i : Fin d, i.1 < rest.length → 0 ≤ y i) ∧
        (∀ i : Fin d, rest.length ≤ i.1 → y i = 0) ∧
        (∑ i : Fin d, if i.1 < rest.length then y i else 0) ≤ 1 ∧
        ∀ i : Fin d, ∑ j : Fin d, A i j * y j = x i - v₀ i}
    have hconv : Convex ℝ S := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      obtain ⟨y₁, hnn₁, hz₁, hsum₁, hsol₁⟩ := hx₁
      obtain ⟨y₂, hnn₂, hz₂, hsum₂, hsol₂⟩ := hx₂
      refine ⟨fun j => a * y₁ j + b * y₂ j, ?_, ?_, ?_, ?_⟩
      · intro i hi; exact add_nonneg (mul_nonneg ha (hnn₁ i hi)) (mul_nonneg hb (hnn₂ i hi))
      · intro i hi; dsimp only; rw [hz₁ i hi, hz₂ i hi]; ring
      · have heq : (∑ i : Fin d, if i.1 < rest.length then a * y₁ i + b * y₂ i else 0) =
            a * (∑ i : Fin d, if i.1 < rest.length then y₁ i else 0) +
            b * (∑ i : Fin d, if i.1 < rest.length then y₂ i else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
        rw [heq]; nlinarith
      · intro i
        have hlin : ∑ j : Fin d, A i j * (a * y₁ j + b * y₂ j) =
            a * (∑ j : Fin d, A i j * y₁ j) + b * (∑ j : Fin d, A i j * y₂ j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hlin, hsol₁ i, hsol₂ i]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hrew : a * (x₁ i - v₀ i) + b * (x₂ i - v₀ i) =
            a * x₁ i + b * x₂ i - (a + b) * v₀ i := by ring
        rw [hrew, hab, one_mul]
    have hsub : {w : Point d | w ∈ v₀ :: rest} ⊆ S := by
      intro w hw
      simp only [Set.mem_ofPred_eq, List.mem_cons] at hw
      rcases hw with rfl | hrest
      · refine ⟨0, fun _ _ => le_rfl, fun _ _ => rfl, by simp, fun i => by simp⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hrest
        let kFin : Fin d := ⟨k, by omega⟩
        refine ⟨fun j => if j = kFin then 1 else 0, ?_, ?_, ?_, ?_⟩
        · intro i _; dsimp only; split_ifs <;> norm_num
        · intro i hi
          have hne : i ≠ kFin := fun h => by have := congrArg Fin.val h; dsimp [kFin] at this; omega
          simp [hne]
        · rw [Finset.sum_eq_single kFin]
          · simp [kFin, hk]
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ kFin) h
        · intro i
          rw [Finset.sum_eq_single kFin]
          · simp [A, buildCompletionMat, kFin, hk]
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ kFin) h
    have hqS : q ∈ S := convexHull_min hsub hconv hmem
    obtain ⟨y, hnn, hz, hsum, hsol⟩ := hqS
    have hyc : y = c := huniq y hsol
    subst hyc
    exact ⟨hnn, hz, hsum⟩

/-- Main theorem: every nonempty affinely independent vertex list `W` in `ℝ^d` yields an exact
`SimplexTester d` via `rBuildSimplexTester W`. -/
public theorem ramEval_rBuildSimplexTester_of_affineIndep {d : ℕ} {W : List (Point d)}
    (hne : W ≠ [])
    (hind : AffineIndependent ℝ (fun i : Fin W.length => W[i.1]'i.2)) :
    ∃ t : SimplexTester d,
      ramEval (rBuildSimplexTester W) = some t ∧
      ∀ q : Point d,
        ramEval (rMemSimplex t q) = true ↔ q ∈ convexHull ℝ {w : Point d | w ∈ W} := by
  classical
  cases W with
  | nil => exact absurd rfl hne
  | cons v₀ rest =>
    set m := rest.length
    -- Extract linear independence of the `m` difference vectors `rest[k] - v₀`.
    have hvsub := (affineIndependent_iff_linearIndependent_vsub ℝ
      (fun i : Fin (v₀ :: rest).length => (v₀ :: rest)[i.1]'i.2) ⟨0, by simp⟩).mp hind
    let w : Fin m → Point d := fun k => rest[k.1]'k.2 - v₀
    have hw_li : LinearIndependent ℝ w := by
      let emb : Fin m ↪ {i : Fin (v₀ :: rest).length // i ≠ ⟨0, by simp⟩} :=
        ⟨fun k => ⟨⟨k.1 + 1, by simp; omega⟩, fun h => by
          have := congrArg Fin.val h; dsimp at this; omega⟩,
         fun k₁ k₂ h => by
          have := congrArg (fun x => x.1.1) h; dsimp at this; exact Fin.ext (by omega)⟩
      have hcomp : w = (fun i : {i : Fin (v₀ :: rest).length // i ≠ ⟨0, by simp⟩} =>
          (v₀ :: rest)[i.1.1]'i.1.2 -ᵥ (v₀ :: rest)[0]'(by simp)) ∘ emb := by
        funext k; rfl
      rw [hcomp]
      exact hvsub.comp emb emb.injective
    have hm_le : m ≤ d := by
      have := hw_li.fintype_card_le_finrank
      rw [Fintype.card_fin, finrank_euclideanSpace_fin] at this
      exact this
    -- Complete `w` with `d - m` standard basis vectors via `exists_linearIndepOn_extension`.
    let eStd : Fin d → Point d := fun j => WithLp.toLp 2 (fun i => if i = j then 1 else 0)
    let vAll : Fin m ⊕ Fin d → Point d := Sum.elim w eStd
    have hs_li : LinearIndepOn ℝ vAll (Set.range Sum.inl) := by
      rw [linearIndepOn_iff]
      intro l hl hsum
      have h0 : ∀ k : Fin m, l (Sum.inl k) = 0 := by
        have hw0 : ∑ k : Fin m, l (Sum.inl k) • w k = 0 := by
          rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
          · rw [Fintype.sum_sum_type]
            have hright : ∑ j : Fin d, l (Sum.inr j) • vAll (Sum.inr j) = 0 := by
              apply Finset.sum_eq_zero; intro j _
              have hnot : Sum.inr j ∉ Set.range (Sum.inl : Fin m → Fin m ⊕ Fin d) := by simp
              have : l (Sum.inr j) = 0 := by
                by_contra hne0
                exact hnot (hl (Finsupp.mem_support_iff.mpr hne0))
              rw [this, zero_smul]
            rw [hright, add_zero]
            rfl
          · intro _; exact zero_smul _ _
        exact fun k => (Fintype.linearIndependent_iff.mp hw_li) (fun k => l (Sum.inl k)) hw0 k
      ext x
      cases x with
      | inl k => exact h0 k
      | inr j =>
        by_contra hne0
        have : Sum.inr j ∈ Set.range (Sum.inl : Fin m → Fin m ⊕ Fin d) :=
          hl (Finsupp.mem_support_iff.mpr hne0)
        simp at this
    obtain ⟨b, _, hs_sub, hspan_b, hb_li⟩ :=
      exists_linearIndepOn_extension hs_li (Set.subset_univ _)
    have hspan_top : Submodule.span ℝ (vAll '' b) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx_comb : x = ∑ j : Fin d, x j • eStd j := by
        ext i
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single i]
        · simp [eStd]
        · intro j _ hj; simp [eStd, Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hx_comb]
      apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      exact hspan_b ⟨Sum.inr j, trivial, rfl⟩
    have hb_card : b.toFinset.card = d := by
      have hli_sub : LinearIndependent ℝ (fun x : b => vAll x.1) := hb_li
      have hrange : Set.range (fun x : b => vAll x.1) = vAll '' b := by
        ext y; simp [Set.mem_image]
      have hfr := finrank_span_eq_card hli_sub
      rw [hrange, hspan_top, finrank_top, finrank_euclideanSpace_fin] at hfr
      have hcard_eq : Fintype.card b = b.toFinset.card := by
        rw [← Set.toFinset_card]
      omega
    let S_e : Finset (Fin d) := Finset.univ.filter (fun j => Sum.inr j ∈ b)
    have hSe_card : S_e.card = d - m := by
      have hpart : b.toFinset = (Finset.univ.image (Sum.inl : Fin m → Fin m ⊕ Fin d)) ∪
          (S_e.image Sum.inr) := by
        ext x
        simp only [Set.mem_toFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_filter, S_e]
        cases x with
        | inl k => exact ⟨fun _ => Or.inl ⟨k, rfl⟩, fun _ => hs_sub ⟨k, rfl⟩⟩
        | inr j => simp
      have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin m → Fin m ⊕ Fin d))
          (S_e.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
        cases h
      have hcard := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin,
        hb_card] at hcard
      omega
    obtain ⟨subGood, hsubGood_mem, hsubGood_fin⟩ :=
      exists_kSublists_of_subset (List.nodup_finRange d) (fun a _ => List.mem_finRange a) hSe_card
    have hsubGood_len : subGood.length = d - m := mem_kSublists_length hsubGood_mem
    have hsubGood_nd : subGood.Nodup :=
      (List.nodup_finRange d).sublist (mem_kSublists_sublist hsubGood_mem)
    -- Show `buildCompletionMat v₀ rest subGood` has linearly independent rows!
    have hgood_rows : RowsLinearIndependent (buildCompletionMat v₀ rest subGood) := by
      apply rowsLinearIndependent_of_cols
      -- Map each column `j : Fin d` injectively into `b`!
      let f : Fin d → b := fun j =>
        if hj : j.1 < m then
          ⟨Sum.inl ⟨j.1, hj⟩, hs_sub ⟨⟨j.1, hj⟩, rfl⟩⟩
        else
          ⟨Sum.inr (subGood[j.1 - m]'(by omega)), by
            have hmem : subGood[j.1 - m]'(by omega) ∈ S_e := by
              rw [← hsubGood_fin, List.mem_toFinset]; exact List.getElem_mem _
            exact (Finset.mem_filter.mp hmem).2⟩
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ hEq
        dsimp only [f] at hEq
        split_ifs at hEq with h1 h2 h2
        · have := congrArg (fun x : b => x.1) hEq
          simp only [Sum.inl.injEq] at this
          exact Fin.ext (by simpa using congrArg Fin.val this)
        · have := congrArg (fun x : b => x.1) hEq; simp at this
        · have := congrArg (fun x : b => x.1) hEq; simp at this
        · have := congrArg (fun x : b => x.1) hEq
          simp only [Sum.inr.injEq] at this
          have hidx := (List.Nodup.getElem_inj_iff hsubGood_nd).mp this
          exact Fin.ext (by omega)
      have hcol_eq : (fun j : Fin d => (fun i : Fin d => buildCompletionMat v₀ rest subGood i j)) =
          (fun x : b => (vAll x.1 : Fin d → ℝ)) ∘ f := by
        funext j i
        by_cases hj : j.1 < rest.length
        · simp [buildCompletionMat, f, vAll, w, m, hj]
        · have hlt : j.1 - rest.length < subGood.length := by omega
          simp [buildCompletionMat, f, vAll, eStd, m, hj, hlt]
      rw [hcol_eq]
      have hli_fun : LinearIndependent ℝ (fun x : b => (vAll x.1 : Fin d → ℝ)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : ∑ x : b, c x • vAll x.1 = 0 := by
          ext i
          have := congrFun hc i
          simpa [WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, PiLp.smul_apply] using this
        exact (Fintype.linearIndependent_iff.mp hb_li) c hc'
      exact hli_fun.comp f hf_inj
    -- Now `rTryCompletions` succeeds on `kSublists (d - m) (List.finRange d)`!
    have htry_ex : ∀ subs : List (List (Fin d)),
        (∃ s ∈ subs, RowsLinearIndependent (buildCompletionMat v₀ rest s)) →
        ∃ (t : SimplexTester d) (s : List (Fin d)) (B : Fin d → Fin d → ℝ),
          ramEval (rTryCompletions v₀ rest subs) = some t ∧
          t = ⟨v₀, rest.length, B⟩ ∧
          ∀ i k : Fin d, ∑ j : Fin d, buildCompletionMat v₀ rest s i j * B j k =
            if i = k then 1 else 0 := by
      intro subs
      induction subs with
      | nil => rintro ⟨_, h, _⟩; simp at h
      | cons s tail ih =>
        intro hex
        simp only [rTryCompletions, ramEval_bind]
        cases hinv : ramEval (rInvertSquare (buildCompletionMat v₀ rest s)) with
        | some B =>
          simp only [ramEval_pure]
          exact ⟨⟨v₀, rest.length, B⟩, s, B, rfl, rfl, ramEval_rInvertSquare_some_iff _ B hinv⟩
        | none =>
          have htail : ∃ s' ∈ tail, RowsLinearIndependent (buildCompletionMat v₀ rest s') := by
            obtain ⟨s', hs', hind'⟩ := hex
            rw [List.mem_cons] at hs'
            rcases hs' with rfl | hmem
            · obtain ⟨B, hB, _⟩ := ramEval_rInvertSquare_of_rowsIndep hind'
              rw [hB] at hinv; simp at hinv
            · exact ⟨s', hmem, hind'⟩
          exact ih htail
    obtain ⟨t, s, B, ht_eval, ht_eq, hmul⟩ :=
      htry_ex (kSublists (d - m) (List.finRange d)) ⟨subGood, hsubGood_mem, hgood_rows⟩
    refine ⟨t, ?_, fun q => ?_⟩
    · unfold rBuildSimplexTester
      dsimp only
      have hm_le' : rest.length ≤ d := hm_le
      simp only [hm_le', ↓reduceIte]
      exact ht_eval
    · rw [ht_eq]
      exact mem_simplex_iff_of_inv hm_le hmul q

end Papers.arxiv_2411_06114
