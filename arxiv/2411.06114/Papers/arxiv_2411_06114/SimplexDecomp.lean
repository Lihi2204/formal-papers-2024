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
public import Papers.arxiv_2411_06114.DiscrepancyHalving
public import Papers.arxiv_2411_06114.CellSampling
public import Papers.arxiv_2411_06114.SimplexTester
public import Papers.arxiv_2411_06114.PolytopeTriangulation

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Real-RAM Arrangement Decomposition of the Standard `d`-Simplex

Combines `rCellSamples` (`CellSampling.lean`), `rAllVertices` and `rTriangulatePolytope`
(`PolytopeTriangulation.lean`), and `rBuildSimplexTester` (`SimplexTester.lean`) into a full
arrangement decomposition `rDecomposeSimplex d R` of `Δ_d` into at most `(2 |R| + 2 d + 3)^{2 d}`
affinely independent `SimplexCell d` records covering `Δ_d` with no edge crossed by `R`.

## Main definitions

- `SimplexCell`: simplex vertex list paired with its exact `O(d^2)`-query `SimplexTester d`.
- `simplexDecompCountBound`, `simplexDecompStepBound`: explicit cell-count and step bounds.
- `rDecomposeSimplex`: deterministic real-RAM arrangement decomposition of `Δ_d` relative to `R`.

## Main results

- `ramEval_rDecomposeSimplex_length_le`: at most `(2 |R| + 2 d + 3)^{2 d}` cells emitted.
- `ramSteps_rDecomposeSimplex_le`: explicit `O_d(poly(|R|))` preprocessing step bound.
- `ramEval_rDecomposeSimplex_cell_spec`: every cell has `1 ≤ |verts| ≤ d + 1`, vertices in `Δ_d`,
  an exact membership oracle, and no edge strictly crossed by `R`.
- `ramEval_rDecomposeSimplex_covers`: every `q ∈ Δ_d` is accepted by at least one cell tester.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Off-Hyperplane Filtering and Orientation Helpers -/

/-- A simplex cell of the arrangement decomposition, pairing its vertices with its exact `O(d^2)`
membership tester. -/
@[ext]
public structure SimplexCell (d : ℕ) : Type where
  /-- Affinely independent vertex list of the simplex cell. -/
  verts : List (Point d)
  /-- Precomputed `O(d^2)` barycentric membership tester for `convexHull ℝ {w | w ∈ verts}`. -/
  tester : SimplexTester d

/-- Check `u = 0` in `RealRAM` in `≤ 2 d` steps. -/
private def rIsZeroVecAux {d : ℕ} (u : Point d) : (k : ℕ) → k ≤ d → RealRAM Bool
  | 0, _ => pure true
  | k + 1, hk => do
    let prev ← rIsZeroVecAux u k (Nat.le_of_succ_le hk)
    if !prev then pure false
    else rEq (u ⟨k, hk⟩) 0

private lemma ramSteps_rIsZeroVecAux_le {d : ℕ} (u : Point d) :
    ∀ (k : ℕ) (hk : k ≤ d), ramSteps (rIsZeroVecAux u k hk) ≤ 2 * k
  | 0, _ => by simp [rIsZeroVecAux]
  | k + 1, hk => by
      simp only [rIsZeroVecAux, ramSteps_bind]
      have h1 := ramSteps_rIsZeroVecAux_le u k (Nat.le_of_succ_le hk)
      split_ifs <;> simp only [ramSteps_pure, ramSteps_rEq, add_zero] <;> omega

private lemma ramEval_rIsZeroVecAux_iff {d : ℕ} (u : Point d) :
    ∀ (k : ℕ) (hk : k ≤ d),
      ramEval (rIsZeroVecAux u k hk) = true ↔ ∀ i : Fin d, i.1 < k → u i = 0
  | 0, _ => by simp [rIsZeroVecAux]
  | k + 1, hk => by
      simp only [rIsZeroVecAux, ramEval_bind]
      have ih := ramEval_rIsZeroVecAux_iff u k (Nat.le_of_succ_le hk)
      cases hprev : ramEval (rIsZeroVecAux u k (Nat.le_of_succ_le hk)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, ramEval_pure, Bool.false_eq_true, false_iff]
        intro hall
        have : ramEval (rIsZeroVecAux u k (Nat.le_of_succ_le hk)) = true :=
          ih.mpr (fun i hi => hall i (by omega))
        rw [hprev] at this; simp at this
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ramEval_rEq_eq_true]
        have hprev' := ih.mp hprev
        constructor
        · intro hk0 i hi
          by_cases hlt : i.1 < k
          · exact hprev' i hlt
          · have heq : i = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
            rwa [heq]
        · intro hall; exact hall ⟨k, hk⟩ (by dsimp; omega)

private def rIsOffOne {d : ℕ} (p : Point d) (h : AffineFunc d) : RealRAM Bool := do
  let val ← rEvalAffine h p
  let isZ ← rEq val 0
  if !isZ then pure true
  else rIsZeroVecAux h.normal d le_rfl

private lemma ramSteps_rIsOffOne_le {d : ℕ} (p : Point d) (h : AffineFunc d) :
    ramSteps (rIsOffOne p h) ≤ 4 * d + 3 := by
  unfold rIsOffOne
  simp only [ramSteps_bind, ramSteps_rEvalAffine, ramSteps_rEq]
  split_ifs
  · simp only [ramSteps_pure, add_zero]; omega
  · have := ramSteps_rIsZeroVecAux_le h.normal d le_rfl; omega

private lemma ramEval_rIsOffOne_iff {d : ℕ} (p : Point d) (h : AffineFunc d) :
    ramEval (rIsOffOne p h) = true ↔ (h.normal ≠ 0 → h.eval p ≠ 0) := by
  unfold rIsOffOne
  simp only [ramEval_bind, ramEval_rEvalAffine]
  cases hz : ramEval (rEq (h.eval p) 0) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, ramEval_pure, true_iff]
    intro _; exact (ramEval_rEq_eq_false _ _).mp hz
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ramEval_rIsZeroVecAux_iff]
    have h0 : h.eval p = 0 := (ramEval_rEq_eq_true _ _).mp hz
    constructor
    · intro hall hne; exact absurd (by ext i; exact hall i i.2) hne
    · intro himp i _
      by_contra hni
      have hne : h.normal ≠ 0 := fun h0' => hni (by rw [h0']; rfl)
      exact himp hne h0

/-- Check `∀ h ∈ R, h.normal ≠ 0 → h.eval p ≠ 0` in `RealRAM`. -/
private def rIsOffHyperplanes {d : ℕ} (R : List (AffineFunc d)) (p : Point d) : RealRAM Bool :=
  rFoldl (fun ok h => if !ok then pure false else rIsOffOne p h) true R

private lemma ramSteps_rIsOffHyperplanes_le {d : ℕ} (R : List (AffineFunc d)) (p : Point d) :
    ramSteps (rIsOffHyperplanes R p) ≤ R.length * (4 * d + 3) := by
  unfold rIsOffHyperplanes
  apply ramSteps_rFoldl_le
  intro ok h
  split_ifs
  · simp
  · exact ramSteps_rIsOffOne_le p h

private lemma ramEval_rIsOffHyperplanes_iff {d : ℕ} (R : List (AffineFunc d)) (p : Point d) :
    ramEval (rIsOffHyperplanes R p) = true ↔ ∀ h ∈ R, h.normal ≠ 0 → h.eval p ≠ 0 := by
  have hfold : ∀ (ls : List (AffineFunc d)) (init : Bool),
      ramEval (rFoldl (fun ok h => if !ok then pure false else rIsOffOne p h) init ls) = true ↔
        init = true ∧ ∀ h ∈ ls, h.normal ≠ 0 → h.eval p ≠ 0 := by
    intro ls
    induction ls with
    | nil => intro init; rw [ramEval_rFoldl]; simp
    | cons h rest ih =>
      intro init
      rw [ramEval_rFoldl, List.foldl_cons, ← ramEval_rFoldl, ih]
      cases init with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ramEval_rIsOffOne_iff, true_and]
        constructor
        · rintro ⟨hh, hr⟩ g hg
          rw [List.mem_cons] at hg
          rcases hg with rfl | hm
          · exact hh
          · exact hr g hm
        · intro hall
          exact ⟨hall h (List.mem_cons_self ..), fun g hg => hall g (List.mem_cons_of_mem _ hg)⟩
  unfold rIsOffHyperplanes
  simpa using hfold R true

/-- Orient each `h ∈ R` so `0 ≤ h'.eval p` (`h` if `0 ≤ h.eval p`, else `-h`). -/
private def rOrientAt {d : ℕ} (p : Point d) (R : List (AffineFunc d)) :
    RealRAM (List (AffineFunc d)) :=
  rMap (fun h => do
    let val ← rEvalAffine h p
    let nn ← rLe 0 val
    if nn then
      pure h
    else do
      let negNorm ← rTabulate d (fun j => rNeg (h.normal j))
      let negOff ← rNeg h.offset
      pure ⟨WithLp.toLp 2 negNorm, negOff⟩) R

private lemma ramSteps_rOrientAt_le {d : ℕ} (p : Point d) (R : List (AffineFunc d)) :
    ramSteps (rOrientAt p R) ≤ R.length * (3 * d + 3) := by
  unfold rOrientAt
  apply ramSteps_rMap_le
  intro h
  simp only [ramSteps_bind, ramSteps_rEvalAffine, ramSteps_rLe]
  split_ifs
  · simp only [ramSteps_pure, add_zero]; omega
  · simp only [ramSteps_bind, ramSteps_pure, add_zero, ramSteps_rNeg]
    have ht : ramSteps (rTabulate d (fun j => rNeg (h.normal j))) ≤ d * 1 :=
      ramSteps_rTabulate_le (fun _ => by simp [ramSteps_rNeg])
    omega

private lemma ramEval_rOrientAt_length {d : ℕ} (p : Point d) (R : List (AffineFunc d)) :
    (ramEval (rOrientAt p R)).length = R.length := by
  simp [rOrientAt, ramEval_rMap]

private lemma eval_neg_affine {d : ℕ} (h : AffineFunc d) (x : Point d) :
    (AffineFunc.mk (WithLp.toLp 2 (fun j => -h.normal j)) (-h.offset)).eval x = -h.eval x := by
  simp only [AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : Fin d, x i * -h.normal i = -(∑ i : Fin d, x i * h.normal i) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hsum]; ring

private lemma ramEval_rOrientAt_mem_iff {d : ℕ} (p : Point d) (R : List (AffineFunc d))
    (q : Point d) :
    (∀ g ∈ ramEval (rOrientAt p R), 0 ≤ g.eval q) ↔
      ∀ h ∈ R, (0 ≤ h.eval p → 0 ≤ h.eval q) ∧ (h.eval p < 0 → h.eval q ≤ 0) := by
  simp only [rOrientAt, ramEval_rMap, List.mem_map, ramEval_bind, ramEval_rEvalAffine]
  constructor
  · intro hall h hh
    have hg := hall _ ⟨h, hh, rfl⟩
    constructor
    · intro hnn
      have ht : ramEval (rLe 0 (h.eval p)) = true := (ramEval_rLe_eq_true _ _).mpr hnn
      simpa [ht] using hg
    · intro hneg
      have hf : ramEval (rLe 0 (h.eval p)) = false := (ramEval_rLe_eq_false _ _).mpr hneg
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ramEval_bind, ramEval_pure,
        ramEval_rTabulate, ramEval_rNeg] at hg
      rw [eval_neg_affine] at hg
      linarith
  · rintro hall _ ⟨h, hh, rfl⟩
    obtain ⟨h1, h2⟩ := hall h hh
    by_cases hnn : 0 ≤ h.eval p
    · have ht : ramEval (rLe 0 (h.eval p)) = true := (ramEval_rLe_eq_true _ _).mpr hnn
      simp only [ht, ↓reduceIte, ramEval_pure]
      exact h1 hnn
    · have hf : ramEval (rLe 0 (h.eval p)) = false :=
        (ramEval_rLe_eq_false _ _).mpr (lt_of_not_ge hnn)
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ramEval_bind, ramEval_pure,
        ramEval_rTabulate, ramEval_rNeg]
      rw [eval_neg_affine]
      linarith [h2 (lt_of_not_ge hnn)]

private lemma ramEval_rOrientAt_subset_pm {d : ℕ} (p : Point d) (R : List (AffineFunc d)) :
    ∀ g ∈ ramEval (rOrientAt p R),
      g ∈ R ++ R.map (fun h => ⟨WithLp.toLp 2 (fun j => -h.normal j), -h.offset⟩) := by
  intro g hg
  simp only [rOrientAt, ramEval_rMap, List.mem_map, ramEval_bind, ramEval_rEvalAffine] at hg
  obtain ⟨h, hh, rfl⟩ := hg
  rw [List.mem_append]
  split_ifs
  · exact Or.inl (by simpa using hh)
  · right
    simp only [ramEval_bind, ramEval_pure, ramEval_rTabulate, ramEval_rNeg, List.mem_map]
    exact ⟨h, hh, rfl⟩

/-- Existence of a direction `v` not orthogonal to any nonzero normal in `H`. -/
private lemma exists_dir_nonorth_decomp {d : ℕ} (H : List (AffineFunc d)) :
    ∃ v : Point d, ∀ h ∈ H, h.normal ≠ 0 → inner ℝ h.normal v ≠ 0 := by
  classical
  have hcoeff_sum : ∀ (s : Finset (Fin d)) (f : Fin d → Polynomial ℝ) (k : ℕ),
      (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
    intro s f k
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have heval_sum : ∀ (s : Finset (Fin d)) (f : Fin d → Polynomial ℝ) (x : ℝ),
      (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
    intro s f x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
  let poly : AffineFunc d → Polynomial ℝ := fun h =>
    ∑ j : Fin d, Polynomial.C (h.normal j) * Polynomial.X ^ j.1
  let bad : Finset ℝ := H.toFinset.biUnion (fun h => (poly h).roots.toFinset)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨WithLp.toLp 2 (fun j : Fin d => t ^ j.1), fun h hh hne => ?_⟩
  have hpoly_ne : poly h ≠ 0 := by
    intro h0
    apply hne
    ext j
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff j.1) h0
    dsimp only [poly] at hc
    rw [hcoeff_sum] at hc
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero, mul_ite,
      mul_one, mul_zero] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa using hc
    · intro i _ hij
      have : j.1 ≠ i.1 := fun hval => hij (Fin.ext hval.symm)
      simp [this]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hnot_root : t ∉ (poly h).roots.toFinset := fun hmem =>
    ht (Finset.mem_biUnion.mpr ⟨h, List.mem_toFinset.mpr hh, hmem⟩)
  have heval_ne : (poly h).eval t ≠ 0 := fun h0 =>
    hnot_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly_ne).mpr h0))
  have heq : inner ℝ h.normal (WithLp.toLp 2 (fun j : Fin d => t ^ j.1)) = (poly h).eval t := by
    dsimp only [poly]
    rw [heval_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl; intro j _; ring
  rwa [heq]

/-! ### Full Arrangement Decomposition `rDecomposeSimplex` of `Δ_d` -/

private def rBuildCell {d : ℕ} (W : List (Point d)) : RealRAM (List (SimplexCell d)) := do
  let tOpt ← rBuildSimplexTester W
  match tOpt with
  | some t => pure [SimplexCell.mk W t]
  | none => pure []

private lemma ramEval_rBuildCell_length_le {d : ℕ} (W : List (Point d)) :
    (ramEval (rBuildCell W)).length ≤ 1 := by
  unfold rBuildCell
  simp only [ramEval_bind]
  cases ramEval (rBuildSimplexTester W) <;> simp

private lemma ramSteps_rBuildCell_le {d : ℕ} (W : List (Point d)) :
    ramSteps (rBuildCell W) ≤ buildTesterStepBound d := by
  unfold rBuildCell
  simp only [ramSteps_bind]
  have h1 := ramSteps_rBuildSimplexTester_le W
  cases ramEval (rBuildSimplexTester W) <;> simp only [ramSteps_pure, add_zero] <;> omega

private def rDecomposeForPoint (d : ℕ) (R : List (AffineFunc d)) (V : List (Point d))
    (p : Point d) : RealRAM (List (SimplexCell d)) := do
  let off ← rIsOffHyperplanes R p
  if !off then
    pure []
  else do
    let oriented ← rOrientAt p R
    let L_ineq := simplexBounds d ++ oriented
    let simplices ← rTriangulatePolytope d [] L_ineq V
    let built ← rMap rBuildCell simplices
    pure built.flatten

/-- Decompose `Δ_d` relative to `R` into affinely independent `SimplexCell d` records. -/
public def rDecomposeSimplex (d : ℕ) (R : List (AffineFunc d)) :
    RealRAM (List (SimplexCell d)) := do
  let L_all : List (AffineFunc d) :=
    R ++ R.map (fun h => ⟨WithLp.toLp 2 (fun j => -h.normal j), -h.offset⟩) ++ simplexBounds d
  let pts ← rCellSamples d (R ++ simplexBounds d)
  let V ← rAllVertices d L_all
  let perPoint ← rMap (rDecomposeForPoint d R V) pts
  pure perPoint.flatten

/-- Explicit upper bound `(2 r + 2 d + 3)^{2 d}` on the number of cells returned by
`rDecomposeSimplex d R` for `|R| ≤ r`. -/
public def simplexDecompCountBound (d r : ℕ) : ℕ :=
  (2 * r + 2 * d + 3) ^ (2 * d)

@[gcongr]
public theorem simplexDecompCountBound_mono {d r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    simplexDecompCountBound d r₁ ≤ simplexDecompCountBound d r₂ :=
  Nat.pow_le_pow_left (by omega) _

public theorem simplexDecompCountBound_le_pow {d r M : ℕ} (h : 2 * r + 2 * d + 3 ≤ M) :
    simplexDecompCountBound d r ≤ M ^ (2 * d) :=
  Nat.pow_le_pow_left h _

/-- Explicit `O_d(poly(r))` preprocessing step bound for `rDecomposeSimplex d R` when `|R| ≤ r`. -/
public def simplexDecompStepBound (d r : ℕ) : ℕ :=
  let Llen := 2 * r + d + 1
  let Vmax := Llen.choose d
  let Pmax := (2 * r + 2 * d + 3) ^ d
  let Tmax := (r + d + 2) ^ d
  cellSamplesConst d * (2 * r + 2 * d + 3) ^ (d + 1) +
    Vmax * (d * (2 * d * d + 6 * d + 2) + 1) +
    Pmax * (r * (4 * d + 3) + r * (3 * d + 3) +
      Tmax * ((Vmax + (r + d + 1) + 1) * ((d + (r + d + 1) + 1) * (2 * d + 3))) +
      Tmax * buildTesterStepBound d)

@[gcongr]
public theorem simplexDecompStepBound_mono {d r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    simplexDecompStepBound d r₁ ≤ simplexDecompStepBound d r₂ := by
  unfold simplexDecompStepBound
  have hch : (2 * r₁ + d + 1).choose d ≤ (2 * r₂ + d + 1).choose d :=
    Nat.choose_le_choose d (by omega)
  have hp1 : (2 * r₁ + 2 * d + 3) ^ (d + 1) ≤ (2 * r₂ + 2 * d + 3) ^ (d + 1) :=
    Nat.pow_le_pow_left (by omega) _
  have hp2 : (2 * r₁ + 2 * d + 3) ^ d ≤ (2 * r₂ + 2 * d + 3) ^ d :=
    Nat.pow_le_pow_left (by omega) _
  have hp3 : (r₁ + d + 2) ^ d ≤ (r₂ + d + 2) ^ d :=
    Nat.pow_le_pow_left (by omega) _
  have hinner :
      r₁ * (4 * d + 3) + r₁ * (3 * d + 3) +
        (r₁ + d + 2) ^ d *
          (((2 * r₁ + d + 1).choose d + (r₁ + d + 1) + 1) *
            ((d + (r₁ + d + 1) + 1) * (2 * d + 3))) +
        (r₁ + d + 2) ^ d * buildTesterStepBound d ≤
      r₂ * (4 * d + 3) + r₂ * (3 * d + 3) +
        (r₂ + d + 2) ^ d *
          (((2 * r₂ + d + 1).choose d + (r₂ + d + 1) + 1) *
            ((d + (r₂ + d + 1) + 1) * (2 * d + 3))) +
        (r₂ + d + 2) ^ d * buildTesterStepBound d :=
    Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_right _ hr) (Nat.mul_le_mul_right _ hr))
        (Nat.mul_le_mul hp3 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega)))))
      (Nat.mul_le_mul_right _ hp3)
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ hp1) (Nat.mul_le_mul_right _ hch))
    (Nat.mul_le_mul hp2 hinner)

private lemma flatten_map_length_le {α β : Type} (xs : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.map f).flatten.length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h1 := hB x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
    have : (rest.length + 1) * B = B + rest.length * B := by ring
    omega

public theorem ramEval_rDecomposeSimplex_length_le (d : ℕ) (R : List (AffineFunc d)) :
    (ramEval (rDecomposeSimplex d R)).length ≤ simplexDecompCountBound d R.length := by
  unfold rDecomposeSimplex
  rw [ramEval_bind, ramEval_bind, ramEval_bind, ramEval_pure, ramEval_rMap]
  set pts := ramEval (rCellSamples d (R ++ simplexBounds d))
  set V := ramEval (rAllVertices d (R ++ R.map (fun h =>
    ⟨WithLp.toLp 2 (fun j => -h.normal j), -h.offset⟩) ++ simplexBounds d))
  have hpts_len : pts.length ≤ (2 * R.length + 2 * d + 3) ^ d := by
    have h1 := ramEval_rCellSamples_length_le d (R ++ simplexBounds d)
    rw [List.length_append, length_simplexBounds,
      show 2 * (R.length + (d + 1)) + 1 = 2 * R.length + 2 * d + 3 by omega] at h1
    exact h1
  have hper_pt : ∀ p ∈ pts,
      (ramEval (rDecomposeForPoint d R V p)).length ≤ (R.length + d + 2) ^ d := by
    intro p _
    unfold rDecomposeForPoint
    rw [ramEval_bind]
    split_ifs
    · simp
    · rw [ramEval_bind, ramEval_bind, ramEval_bind, ramEval_pure, ramEval_rMap]
      set simplices := ramEval (rTriangulatePolytope d []
        (simplexBounds d ++ ramEval (rOrientAt p R)) V)
      have hbuilt : (simplices.map (fun W => ramEval (rBuildCell W))).flatten.length ≤
          simplices.length * 1 :=
        flatten_map_length_le simplices (fun W => ramEval (rBuildCell W)) 1
          (fun W _ => ramEval_rBuildCell_length_le W)
      have hsimp_len : simplices.length ≤ (R.length + d + 2) ^ d := by
        have h1 := ramEval_rTriangulatePolytope_length_le d []
          (simplexBounds d ++ ramEval (rOrientAt p R)) V
        rw [List.length_append, length_simplexBounds, ramEval_rOrientAt_length,
          show d + 1 + R.length + 1 = R.length + d + 2 by omega] at h1
        exact h1
      omega
  have htot := flatten_map_length_le pts (fun p => ramEval (rDecomposeForPoint d R V p))
    ((R.length + d + 2) ^ d) hper_pt
  calc
    (pts.map (fun p => ramEval (rDecomposeForPoint d R V p))).flatten.length
        ≤ pts.length * (R.length + d + 2) ^ d := htot
    _ ≤ (2 * R.length + 2 * d + 3) ^ d * (2 * R.length + 2 * d + 3) ^ d :=
          Nat.mul_le_mul hpts_len (Nat.pow_le_pow_left (by omega) d)
    _ = simplexDecompCountBound d R.length := by
          unfold simplexDecompCountBound
          rw [← pow_add, show d + d = 2 * d by omega]

public theorem ramSteps_rDecomposeSimplex_le (d : ℕ) (R : List (AffineFunc d)) :
    ramSteps (rDecomposeSimplex d R) ≤ simplexDecompStepBound d R.length := by
  unfold rDecomposeSimplex
  simp only [ramSteps_bind, ramSteps_pure, add_zero]
  set L_all := R ++ R.map (fun h => ⟨WithLp.toLp 2 (fun j => -h.normal j), -h.offset⟩) ++
    simplexBounds d
  have hL_len : L_all.length = 2 * R.length + d + 1 := by
    simp only [L_all, List.length_append, List.length_map, length_simplexBounds]; omega
  have hcs : ramSteps (rCellSamples d (R ++ simplexBounds d)) ≤
      cellSamplesConst d * (2 * R.length + 2 * d + 3) ^ (d + 1) := by
    have h1 := ramSteps_rCellSamples_le d (R ++ simplexBounds d)
    rw [List.length_append, length_simplexBounds,
      show 2 * (R.length + (d + 1)) + 1 = 2 * R.length + 2 * d + 3 by omega] at h1
    exact h1
  set pts := ramEval (rCellSamples d (R ++ simplexBounds d))
  have hpts_len : pts.length ≤ (2 * R.length + 2 * d + 3) ^ d := by
    have h1 := ramEval_rCellSamples_length_le d (R ++ simplexBounds d)
    rw [List.length_append, length_simplexBounds,
      show 2 * (R.length + (d + 1)) + 1 = 2 * R.length + 2 * d + 3 by omega] at h1
    exact h1
  set Vmax := (2 * R.length + d + 1).choose d
  have hV_steps : ramSteps (rAllVertices d L_all) ≤ Vmax * (d * (2 * d * d + 6 * d + 2) + 1) := by
    have h1 := ramSteps_rAllVertices_le d L_all
    rwa [hL_len] at h1
  set V := ramEval (rAllVertices d L_all)
  have hV_len : V.length ≤ Vmax := by
    have h1 := ramEval_rAllVertices_length_le d L_all
    rwa [hL_len] at h1
  set Tmax := (R.length + d + 2) ^ d
  set perC := R.length * (4 * d + 3) + R.length * (3 * d + 3) +
    Tmax * ((Vmax + (R.length + d + 1) + 1) * ((d + (R.length + d + 1) + 1) * (2 * d + 3))) +
    Tmax * buildTesterStepBound d
  have hper : ∀ p : Point d, ramSteps (rDecomposeForPoint d R V p) ≤ perC := by
    intro p
    unfold rDecomposeForPoint
    simp only [ramSteps_bind]
    have hoff := ramSteps_rIsOffHyperplanes_le R p
    split_ifs
    · simp only [ramSteps_pure, add_zero]; dsimp [perC]; omega
    · simp only [ramSteps_bind, ramSteps_pure, add_zero]
      have hor := ramSteps_rOrientAt_le p R
      set L_ineq := simplexBounds d ++ ramEval (rOrientAt p R)
      have hLineq_len : L_ineq.length = R.length + d + 1 := by
        simp only [L_ineq, List.length_append, length_simplexBounds, ramEval_rOrientAt_length]
        omega
      have htri := ramSteps_rTriangulatePolytope_le d [] L_ineq V
      simp only [List.length_nil, zero_add, hLineq_len,
        show R.length + d + 1 + 1 = R.length + d + 2 by omega] at htri
      have htri' : ramSteps (rTriangulatePolytope d [] L_ineq V) ≤
          Tmax * ((Vmax + (R.length + d + 1) + 1) *
            ((d + (R.length + d + 1) + 1) * (2 * d + 3))) :=
        le_trans htri (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
      set simplices := ramEval (rTriangulatePolytope d [] L_ineq V)
      have hsimp_len : simplices.length ≤ Tmax := by
        have h1 := ramEval_rTriangulatePolytope_length_le d [] L_ineq V
        rw [hLineq_len, show R.length + d + 1 + 1 = R.length + d + 2 by omega] at h1
        exact h1
      have hbuild : ramSteps (rMap rBuildCell simplices) ≤
          simplices.length * buildTesterStepBound d :=
        ramSteps_rMap_le (fun W => ramSteps_rBuildCell_le W) simplices
      have hbuild' := le_trans hbuild (Nat.mul_le_mul_right _ hsimp_len)
      dsimp [perC]
      omega
  have hmap_pts : ramSteps (rMap (rDecomposeForPoint d R V) pts) ≤
      (2 * R.length + 2 * d + 3) ^ d * perC :=
    le_trans (ramSteps_rMap_le hper pts) (Nat.mul_le_mul_right perC hpts_len)
  have hgoal_eq : simplexDecompStepBound d R.length =
      cellSamplesConst d * (2 * R.length + 2 * d + 3) ^ (d + 1) +
        Vmax * (d * (2 * d * d + 6 * d + 2) + 1) +
        (2 * R.length + 2 * d + 3) ^ d * perC := rfl
  rw [hgoal_eq]
  omega

/-- Every emitted `SimplexCell d` has `1 ≤ |verts| ≤ d + 1`, vertices inside `Δ_d`, an exact
membership oracle, and no edge strictly crossed by any hyperplane in `R`. -/
public theorem ramEval_rDecomposeSimplex_cell_spec (d : ℕ) (R : List (AffineFunc d)) :
    ∀ cell ∈ ramEval (rDecomposeSimplex d R),
      cell.verts ≠ [] ∧
      cell.verts.length ≤ d + 1 ∧
      (∀ w ∈ cell.verts, inStdSimplex w) ∧
      (∀ q : Point d, ramEval (rMemSimplex cell.tester q) = true ↔
        q ∈ convexHull ℝ {w : Point d | w ∈ cell.verts}) ∧
      (∀ h ∈ R, ∀ w₁ ∈ cell.verts, ∀ w₂ ∈ cell.verts, ¬ strictlyCrosses h w₁ w₂) := by
  intro cell hcell
  unfold rDecomposeSimplex at hcell
  rw [ramEval_bind, ramEval_bind, ramEval_bind, ramEval_pure, ramEval_rMap,
    List.mem_flatten] at hcell
  obtain ⟨perP, hperP_mem, hcell_p⟩ := hcell
  rw [List.mem_map] at hperP_mem
  obtain ⟨p, _, rfl⟩ := hperP_mem
  unfold rDecomposeForPoint at hcell_p
  rw [ramEval_bind] at hcell_p
  split_ifs at hcell_p with hnotOff
  · simp only [ramEval_pure, List.not_mem_nil] at hcell_p
  · have hoff : ∀ h ∈ R, h.normal ≠ 0 → h.eval p ≠ 0 :=
      (ramEval_rIsOffHyperplanes_iff R p).mp (Bool.eq_true_of_not_eq_false (by
        intro hf; rw [hf] at hnotOff; simp at hnotOff))
    rw [ramEval_bind, ramEval_bind, ramEval_bind, ramEval_pure, ramEval_rMap,
      List.mem_flatten] at hcell_p
    obtain ⟨cs, hcs_mem, hcell_in⟩ := hcell_p
    rw [List.mem_map] at hcs_mem
    obtain ⟨W, hW_tri, rfl⟩ := hcs_mem
    set L_ineq := simplexBounds d ++ ramEval (rOrientAt p R)
    obtain ⟨hW_ne, hW_len, hW_in, hW_ind⟩ :=
      ramEval_rTriangulatePolytope_valid d [] L_ineq _ W hW_tri
    obtain ⟨t, ht_eq, ht_spec⟩ := ramEval_rBuildSimplexTester_of_affineIndep hW_ne hW_ind
    unfold rBuildCell at hcell_in
    rw [ramEval_bind, ht_eq, ramEval_pure, List.mem_singleton] at hcell_in
    subst hcell_in
    refine ⟨hW_ne, hW_len, ?_, ht_spec, ?_⟩
    · intro w hw
      rw [inStdSimplex_iff]
      exact fun g hg => ((inPolytope_iff [] L_ineq w).mp (hW_in w hw)).2 g
        (List.mem_append_left _ hg)
    · intro h hh w₁ hw₁ w₂ hw₂
      rw [strictlyCrosses_iff, not_lt]
      by_cases h0 : h.normal = 0
      · have hev : ∀ u : Point d, h.eval u = -h.offset := fun u => by simp [AffineFunc.eval_eq, h0]
        rw [hev w₁, hev w₂]
        exact mul_self_nonneg _
      · have hp_ne : h.eval p ≠ 0 := hoff h hh h0
        have hor₁ := (ramEval_rOrientAt_mem_iff p R w₁).mp
          (fun g hg => ((inPolytope_iff [] L_ineq w₁).mp (hW_in w₁ hw₁)).2 g
            (List.mem_append_right _ hg)) h hh
        have hor₂ := (ramEval_rOrientAt_mem_iff p R w₂).mp
          (fun g hg => ((inPolytope_iff [] L_ineq w₂).mp (hW_in w₂ hw₂)).2 g
            (List.mem_append_right _ hg)) h hh
        rcases lt_or_gt_of_ne hp_ne with hlt | hgt
        · exact mul_nonneg_of_nonpos_of_nonpos (hor₁.2 hlt) (hor₂.2 hlt)
        · exact mul_nonneg (hor₁.1 (le_of_lt hgt)) (hor₂.1 (le_of_lt hgt))

/-- Covering theorem: every point `q ∈ Δ_d` is accepted by at least one cell returned by
`rDecomposeSimplex d R`. -/
public theorem ramEval_rDecomposeSimplex_covers (d : ℕ) (R : List (AffineFunc d))
    (q : Point d) (hq : inStdSimplex q) :
    ∃ cell ∈ ramEval (rDecomposeSimplex d R), ramEval (rMemSimplex cell.tester q) = true := by
  classical
  let o : Point d := WithLp.toLp 2 (fun _ => 1 / ((d + 2 : ℕ) : ℝ))
  have ho_pos : ∀ g ∈ simplexBounds d, 0 < g.eval o := simplexBounds_eval_interior_pos d
  have hmin_pos : ∀ ls : List ℝ, (∀ r ∈ ls, 0 < r) → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ ls, δ < r := by
    intro ls
    induction ls with
    | nil => intro _; exact ⟨1, one_pos, fun _ h => absurd h List.not_mem_nil⟩
    | cons a rest ih =>
      intro hall
      obtain ⟨δ', hδ', hrest⟩ := ih (fun r hr => hall r (List.mem_cons_of_mem _ hr))
      refine ⟨min (a / 2) δ', lt_min (half_pos (hall a (List.mem_cons_self ..))) hδ', ?_⟩
      intro r hr; rw [List.mem_cons] at hr
      rcases hr with rfl | hm
      · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hall r (List.mem_cons_self ..)))
      · exact lt_of_le_of_lt (min_le_right _ _) (hrest r hm)
  let vals1 : List ℝ := (1 / 2 : ℝ) :: R.flatMap (fun h =>
    if h.eval q ≠ 0 then [|h.eval q| / (|h.eval o - h.eval q| + 1)] else [])
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hmin_pos vals1 (by
    intro r hr; rw [List.mem_cons] at hr
    rcases hr with rfl | hm
    · norm_num
    · rw [List.mem_flatMap] at hm
      obtain ⟨h, _, hh⟩ := hm
      split_ifs at hh with hne
      · simp only [List.mem_singleton] at hh; subst hh
        have : 0 < |h.eval q| := abs_pos.mpr hne; positivity
      · simp at hh)
  have hδ_half : δ < 1 / 2 := hδ_lt (1 / 2) (List.mem_cons_self ..)
  set q₁ : Point d := (1 - δ) • q + δ • o
  have hq₁_eval : ∀ g : AffineFunc d, g.eval q₁ = g.eval q + δ * (g.eval o - g.eval q) := by
    intro g; simp only [AffineFunc.eval_eq, q₁, inner_add_right, inner_smul_right]; ring
  have hq₁_std : ∀ g ∈ simplexBounds d, 0 < g.eval q₁ := by
    intro g hg
    have hgq : 0 ≤ g.eval q := (inStdSimplex_iff q).mp hq g hg
    have hgo : 0 < g.eval o := ho_pos g hg
    rw [hq₁_eval]
    have : g.eval q + δ * (g.eval o - g.eval q) = (1 - δ) * g.eval q + δ * g.eval o := by ring
    nlinarith
  obtain ⟨v, hv⟩ := exists_dir_nonorth_decomp (R ++ simplexBounds d)
  let vals2 : List ℝ := (R ++ simplexBounds d).flatMap (fun g =>
    if g.eval q₁ ≠ 0 then [|g.eval q₁| / (|inner ℝ g.normal v| + 1)] else [])
  obtain ⟨ε, hε_pos, hε_lt⟩ := hmin_pos vals2 (by
    intro r hr; rw [List.mem_flatMap] at hr
    obtain ⟨g, _, hg⟩ := hr
    split_ifs at hg with hne
    · simp only [List.mem_singleton] at hg; subst hg
      have : 0 < |g.eval q₁| := abs_pos.mpr hne; positivity
    · simp at hg)
  set q' : Point d := q₁ + ε • v
  have hq'_eval : ∀ g : AffineFunc d, g.eval q' = g.eval q₁ + ε * inner ℝ g.normal v := by
    intro g; simp only [AffineFunc.eval_eq, q', inner_add_right, inner_smul_right]; ring
  have hperturb : ∀ (a b : ℝ), a ≠ 0 → |b| < |a| → 0 < (a + b) * a := by
    intro a b ha hlt
    rcases lt_or_gt_of_ne ha with h1 | h1
    · rw [abs_of_neg h1] at hlt; have h2 := (abs_lt.mp hlt).2; nlinarith
    · rw [abs_of_pos h1] at hlt; have h2 := (abs_lt.mp hlt).1; nlinarith
  have hq'_nz : ∀ g ∈ R ++ simplexBounds d, g.normal ≠ 0 → g.eval q' ≠ 0 := by
    intro g hg hne
    rw [hq'_eval]
    by_cases h1 : g.eval q₁ = 0
    · rw [h1, zero_add]; exact mul_ne_zero (ne_of_gt hε_pos) (hv g hg hne)
    · have hmem : |g.eval q₁| / (|inner ℝ g.normal v| + 1) ∈ vals2 := by
        rw [List.mem_flatMap]; exact ⟨g, hg, by simp [h1]⟩
      have hlt := hε_lt _ hmem
      have hden : 0 < |inner ℝ g.normal v| + 1 := by positivity
      have hmul : ε * (|inner ℝ g.normal v| + 1) < |g.eval q₁| := (lt_div_iff₀ hden).mp hlt
      have habs : |ε * inner ℝ g.normal v| < |g.eval q₁| := by
        rw [abs_mul, abs_of_pos hε_pos]; nlinarith
      have hpos := hperturb _ _ h1 habs
      intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  obtain ⟨p, hp_mem, hp_signs⟩ := ramEval_rCellSamples_hits d (R ++ simplexBounds d) q' hq'_nz
  have hp_off : ramEval (rIsOffHyperplanes R p) = true := by
    rw [ramEval_rIsOffHyperplanes_iff]
    intro h hh hne h0
    have := hp_signs h (List.mem_append_left _ hh) hne
    rw [h0, zero_mul] at this
    exact lt_irrefl _ this
  have hq_orient : ∀ g ∈ ramEval (rOrientAt p R), 0 ≤ g.eval q := by
    rw [ramEval_rOrientAt_mem_iff]
    intro h hh
    by_cases h0 : h.normal = 0
    · have hev : ∀ u : Point d, h.eval u = -h.offset := fun u => by simp [AffineFunc.eval_eq, h0]
      rw [hev p, hev q]
      exact ⟨id, le_of_lt⟩
    · have hps : 0 < h.eval p * h.eval q' := hp_signs h (List.mem_append_left _ hh) h0
      have hsame_sign : h.eval q ≠ 0 → 0 < h.eval p * h.eval q := by
        intro hqne
        have hmem1 : |h.eval q| / (|h.eval o - h.eval q| + 1) ∈ vals1 := by
          apply List.mem_cons_of_mem
          rw [List.mem_flatMap]; exact ⟨h, hh, by simp [hqne]⟩
        have hlt1 := hδ_lt _ hmem1
        have hden1 : 0 < |h.eval o - h.eval q| + 1 := by positivity
        have hmul1 : δ * (|h.eval o - h.eval q| + 1) < |h.eval q| := (lt_div_iff₀ hden1).mp hlt1
        have habs1 : |δ * (h.eval o - h.eval q)| < |h.eval q| := by
          rw [abs_mul, abs_of_pos hδ_pos]; nlinarith
        have hq1_q : 0 < h.eval q₁ * h.eval q := by
          rw [hq₁_eval]; exact hperturb _ _ hqne habs1
        have hq1_ne : h.eval q₁ ≠ 0 := fun h' => by
          rw [h', zero_mul] at hq1_q; exact lt_irrefl _ hq1_q
        have hmem2 : |h.eval q₁| / (|inner ℝ h.normal v| + 1) ∈ vals2 := by
          rw [List.mem_flatMap]
          exact ⟨h, List.mem_append_left _ hh, by simp [hq1_ne]⟩
        have hlt2 := hε_lt _ hmem2
        have hden2 : 0 < |inner ℝ h.normal v| + 1 := by positivity
        have hmul2 : ε * (|inner ℝ h.normal v| + 1) < |h.eval q₁| := (lt_div_iff₀ hden2).mp hlt2
        have habs2 : |ε * inner ℝ h.normal v| < |h.eval q₁| := by
          rw [abs_mul, abs_of_pos hε_pos]; nlinarith
        have hq'_q1 : 0 < h.eval q' * h.eval q₁ := by
          rw [hq'_eval]; exact hperturb _ _ hq1_ne habs2
        have hq'_ne : h.eval q' ≠ 0 := hq'_nz h (List.mem_append_left _ hh) h0
        have hsq1 : 0 < h.eval q' * h.eval q' := mul_self_pos.mpr hq'_ne
        have hsq2 : 0 < h.eval q₁ * h.eval q₁ := mul_self_pos.mpr hq1_ne
        have hprod1 : 0 < (h.eval p * h.eval q₁) * (h.eval q' * h.eval q') := by
          have : (h.eval p * h.eval q₁) * (h.eval q' * h.eval q') =
              (h.eval p * h.eval q') * (h.eval q' * h.eval q₁) := by ring
          rw [this]; exact mul_pos hps hq'_q1
        have hp_q1 : 0 < h.eval p * h.eval q₁ := by nlinarith
        have hprod2 : 0 < (h.eval p * h.eval q) * (h.eval q₁ * h.eval q₁) := by
          have : (h.eval p * h.eval q) * (h.eval q₁ * h.eval q₁) =
              (h.eval p * h.eval q₁) * (h.eval q₁ * h.eval q) := by ring
          rw [this]; exact mul_pos hp_q1 hq1_q
        nlinarith
      constructor
      · intro hp_nn
        by_cases hq0 : h.eval q = 0
        · rw [hq0]
        · have := hsame_sign hq0; nlinarith
      · intro hp_neg
        by_cases hq0 : h.eval q = 0
        · rw [hq0]
        · have := hsame_sign hq0; nlinarith
  set L_all := R ++ R.map (fun h => ⟨WithLp.toLp 2 (fun j => -h.normal j), -h.offset⟩) ++
    simplexBounds d
  set L_ineq := simplexBounds d ++ ramEval (rOrientAt p R)
  have hq_poly : inPolytope [] L_ineq q := by
    rw [inPolytope_iff]
    refine ⟨fun _ h => absurd h List.not_mem_nil, fun g hg => ?_⟩
    rw [List.mem_append] at hg
    rcases hg with hstd | hor
    · exact (inStdSimplex_iff q).mp hq g hstd
    · exact hq_orient g hor
  have hineq_sub : ∀ g ∈ L_ineq, g ∈ L_all := by
    intro g hg
    rw [List.mem_append] at hg
    rcases hg with hstd | hor
    · exact List.mem_append_right _ hstd
    · exact List.mem_append_left _ (ramEval_rOrientAt_subset_pm p R g hor)
  obtain ⟨W, hW_tri, hq_W⟩ :=
    ramEval_rTriangulatePolytope_covers d L_all [] L_ineq (ramEval (rAllVertices d L_all))
      (fun g hg => List.mem_append_left _ hg) (fun _ h => absurd h List.not_mem_nil) hineq_sub
      (fun v hv _ => hv) (Nat.sub_le _ _) q hq_poly
  obtain ⟨hW_ne, _, _, hW_ind⟩ :=
    ramEval_rTriangulatePolytope_valid d [] L_ineq (ramEval (rAllVertices d L_all)) W hW_tri
  obtain ⟨t, ht_eq, ht_spec⟩ := ramEval_rBuildSimplexTester_of_affineIndep hW_ne hW_ind
  refine ⟨⟨W, t⟩, ?_, (ht_spec q).mpr hq_W⟩
  unfold rDecomposeSimplex
  rw [ramEval_bind, ramEval_bind, ramEval_bind, ramEval_pure, ramEval_rMap, List.mem_flatten]
  refine ⟨ramEval (rDecomposeForPoint d R (ramEval (rAllVertices d L_all)) p),
    List.mem_map.mpr ⟨p, hp_mem, rfl⟩, ?_⟩
  unfold rDecomposeForPoint
  rw [ramEval_bind, hp_off]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [ramEval_bind, ramEval_bind, ramEval_bind, ramEval_pure, ramEval_rMap, List.mem_flatten]
  refine ⟨ramEval (rBuildCell W), List.mem_map.mpr ⟨W, hW_tri, rfl⟩, ?_⟩
  unfold rBuildCell
  rw [ramEval_bind, ht_eq, ramEval_pure]
  simp

end Papers.arxiv_2411_06114
