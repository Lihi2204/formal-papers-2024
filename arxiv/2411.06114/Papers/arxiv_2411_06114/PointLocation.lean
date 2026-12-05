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
public import Papers.arxiv_2411_06114.ExactMedian
public import Papers.arxiv_2411_06114.DiscrepancyHalving
public import Papers.arxiv_2411_06114.SegmentEpsApprox
public import Papers.arxiv_2411_06114.SegmentEpsNet
public import Papers.arxiv_2411_06114.SimplexTester
public import Papers.arxiv_2411_06114.PolytopeTriangulation
public import Papers.arxiv_2411_06114.SimplexDecomp

import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Real-RAM HDD Query Data Structure

Formalizes Theorem `\label{thm:HDDAlg}` (`main.tex:294-318`) from *Hyperplane Distance Depth*
(Amirhossein Mashghdoust and Stephane Durocher, `arXiv:2411.06114`), proved unconditionally under
standard Lean axioms by combining deterministic segment `(1 / c)`-nets (`SegmentEpsNet.lean`),
standard-simplex arrangement triangulation (`PolytopeTriangulation.lean`), exact `O(d^2)` simplex
membership testers (`SimplexTester.lean`), and `2^d`-orthant homogenization.

## Main definitions

- `cutConst`: explicit power-of-two cutting branching constant `c(d) = 2^{2^s}` solving the
  hierarchical cutting master recurrence.
- `PLTree`: hierarchical point-location search tree on the standard `d`-simplex `Δ_d`.
- `HddDataStructure`, `rPreprocessHdd`, `rQueryHdd`: full `2^d`-orthant HDD query data structure.

## Main results

- `ramEval_rQueryHdd_eq_hdd`: exact equality `ramEval (rQueryHdd ds q) = hdd P.toFinset q` for all
  `q : Point d`.
- `ramSteps_rPreprocessHdd_le`: `ramSteps (rPreprocessHdd hd P) ≤ hddPreprocConst d *
  n ^ (2 * d ^ 2 + 2 * d)`.
- `ramSteps_rQueryHdd_le`: `ramSteps (rQueryHdd ds q) ≤ hddQueryConst d * (d * Nat.clog 2 n + 1)`.
- `hdd_query_algorithm`: combined statement of Theorem `\label{thm:HDDAlg}` (`main.tex:316-318`).
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Explicit Cutting Constant `cutConst d` and Master-Recurrence Inequality -/

private def cutExpA (d : ℕ) : ℕ :=
  Nat.clog 2 (1600 * (d + 1) ^ 3 + 1) + 2

private def cutExpB (d : ℕ) : ℕ :=
  Nat.clog 2 (2 * (140 * (d + 1) ^ 3) ^ (2 * d) + 1) + 1

private def cutExpS (d : ℕ) : ℕ :=
  cutExpA d + cutExpB d + 4 * d + 10

/-- Explicit cutting branching parameter `c(d) = 2^{2^{cutExpS d}}`. -/
public def cutConst (d : ℕ) : ℕ :=
  2 ^ (2 ^ cutExpS d)

private lemma four_mul_sq_le_two_pow : ∀ s : ℕ, 9 ≤ s → 4 * s * s ≤ 2 ^ s
  | s, hs => by
    induction s with
    | zero => omega
    | succ s' ih =>
      by_cases h8 : s' = 8
      · subst h8; norm_num
      · have hs'9 : 9 ≤ s' := by omega
        have ih' := ih hs'9
        have hstep : 4 * (s' + 1) * (s' + 1) ≤ 2 * (4 * s' * s') := by nlinarith
        have hpow : 2 ^ (s' + 1) = 2 * 2 ^ s' := by rw [pow_succ']
        omega

private lemma cutConst_ge_two (d : ℕ) : 2 ≤ cutConst d := by
  unfold cutConst
  have h1 : 1 ≤ 2 ^ cutExpS d := Nat.one_le_pow _ _ (by norm_num)
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ cutExpS d) := Nat.pow_le_pow_right (by norm_num) h1

/-- Key cutting inequality: `2 * B(d, r) ≤ c^{2 d + 1}` for `c = cutConst d` and
`r = epsNetSizeBound d (c * (d + 1)^2)`. -/
private lemma two_mul_decomp_le_cutConst_pow (d : ℕ) :
    2 * simplexDecompCountBound d (epsNetSizeBound d (cutConst d * (d + 1) ^ 2)) ≤
      (cutConst d) ^ (2 * d + 1) := by
  set s := cutExpS d
  set m := 2 ^ s
  set c := cutConst d
  have hc_eq : c = 2 ^ m := rfl
  set c' := c * (d + 1) ^ 2
  have hs9 : 9 ≤ s := by dsimp [s, cutExpS]; omega
  have h4s : 4 * s * s ≤ m := four_mul_sq_le_two_pow s hs9
  have hs_le_m : s ≤ m := by nlinarith
  have hc2 : 2 ≤ c := cutConst_ge_two d
  have hA_le_m : cutExpA d ≤ m := by dsimp [s, cutExpS] at hs_le_m; omega
  have h4d_le_m : 4 * d + 3 ≤ m := by dsimp [s, cutExpS] at hs_le_m; omega
  have hA_pow : 1600 * (d + 1) ^ 3 ≤ 2 ^ cutExpA d := by
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (1600 * (d + 1) ^ 3 + 1)
    have h2 : 2 ^ Nat.clog 2 (1600 * (d + 1) ^ 3 + 1) ≤ 2 ^ cutExpA d :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp [cutExpA]; omega)
    omega
  have hbase_le : 800 * (d + 1) * (c' + 1) ≤ 2 ^ (cutExpA d + m) := by
    have hc'1 : 1 ≤ c' := by
      dsimp [c']
      have : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
      nlinarith
    have h1 : c' + 1 ≤ 2 * c' := by omega
    calc
      800 * (d + 1) * (c' + 1) ≤ 800 * (d + 1) * (2 * c') := Nat.mul_le_mul_left _ h1
      _ = (1600 * (d + 1) ^ 3) * c := by dsimp [c']; ring
      _ ≤ 2 ^ cutExpA d * 2 ^ m := Nat.mul_le_mul hA_pow (by rw [hc_eq])
      _ = 2 ^ (cutExpA d + m) := (pow_add 2 _ _).symm
  have hM0_le : approxThreshold d c' ≤ 2 ^ (8 * (cutExpA d + m)) := by
    calc
      approxThreshold d c' ≤ (2 ^ (cutExpA d + m)) ^ 8 := approxThreshold_le_pow hbase_le
      _ = 2 ^ (8 * (cutExpA d + m)) := by rw [← pow_mul, mul_comm]
  have h2M0_le : 2 * approxThreshold d c' + 1 ≤ 2 ^ (8 * (cutExpA d + m) + 2) := by
    have h1 : 1 ≤ 2 ^ (8 * (cutExpA d + m)) := Nat.one_le_pow _ _ (by norm_num)
    have h4 : 2 ^ (8 * (cutExpA d + m) + 2) = 4 * 2 ^ (8 * (cutExpA d + m)) := by
      rw [pow_add]; norm_num; ring
    omega
  have hS0_le : (2 * approxThreshold d c' + 1) ^ (2 * d) + 1 ≤
      2 ^ (2 * d * (8 * (cutExpA d + m) + 2) + 1) := by
    have hpow : (2 * approxThreshold d c' + 1) ^ (2 * d) ≤
        2 ^ (2 * d * (8 * (cutExpA d + m) + 2)) := by
      calc
        (2 * approxThreshold d c' + 1) ^ (2 * d)
            ≤ (2 ^ (8 * (cutExpA d + m) + 2)) ^ (2 * d) := Nat.pow_le_pow_left h2M0_le (2 * d)
        _ = 2 ^ (2 * d * (8 * (cutExpA d + m) + 2)) := by rw [← pow_mul, mul_comm]
    have h1 : 1 ≤ 2 ^ (2 * d * (8 * (cutExpA d + m) + 2)) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (2 * d * (8 * (cutExpA d + m) + 2) + 1) =
        2 * 2 ^ (2 * d * (8 * (cutExpA d + m) + 2)) := by rw [pow_succ']
    omega
  have hclog_le : Nat.clog 2 ((2 * approxThreshold d c' + 1) ^ (2 * d) + 1) + 1 ≤
      33 * (d + 1) * m := by
    have h1 : Nat.clog 2 ((2 * approxThreshold d c' + 1) ^ (2 * d) + 1) ≤
        2 * d * (8 * (cutExpA d + m) + 2) + 1 := Nat.clog_le_of_le_pow hS0_le
    have h2 : 8 * (cutExpA d + m) + 2 ≤ 16 * m + 2 := by omega
    have h3 : 2 * d * (8 * (cutExpA d + m) + 2) ≤ 2 * d * (16 * m + 2) :=
      Nat.mul_le_mul_left _ h2
    have h4 : 2 * d * (16 * m + 2) + 2 = 32 * d * m + (4 * d + 2) := by ring
    have h5 : 32 * d * m + m ≤ 33 * (d + 1) * m := by nlinarith
    omega
  have hr_le : epsNetSizeBound d c' ≤ 67 * (d + 1) ^ 3 * m * c := by
    have hnet_le := epsNetSizeBound_le hclog_le
    have heq : 2 * c' * (33 * (d + 1) * m) = 66 * (d + 1) ^ 3 * m * c := by dsimp [c']; ring
    have hpos : 1 ≤ (d + 1) ^ 3 * m * c := by
      have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
      have h2 : 1 ≤ m := by omega
      calc
        1 = 1 * 1 * 1 := by norm_num
        _ ≤ (d + 1) ^ 3 * m * c := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (by omega)
    have h67 : 66 * (d + 1) ^ 3 * m * c + (d + 1) ^ 3 * m * c = 67 * (d + 1) ^ 3 * m * c := by
      ring
    omega
  have hbase2_le : 2 * epsNetSizeBound d c' + 2 * d + 3 ≤ 140 * (d + 1) ^ 3 * m * c := by
    have hpos : 2 * d + 3 ≤ 6 * (d + 1) ^ 3 * m * c := by
      have hd1 : d + 1 ≤ (d + 1) ^ 3 := Nat.le_self_pow (by norm_num) (d + 1)
      have hm1 : 1 ≤ m := by omega
      have hmc : 2 ≤ m * c := by nlinarith
      nlinarith
    have h140 : 2 * (67 * (d + 1) ^ 3 * m * c) + 6 * (d + 1) ^ 3 * m * c =
        140 * (d + 1) ^ 3 * m * c := by ring
    omega
  have hB_pow : 2 * (140 * (d + 1) ^ 3) ^ (2 * d) ≤ 2 ^ cutExpB d := by
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (2 * (140 * (d + 1) ^ 3) ^ (2 * d) + 1)
    have h2 : 2 ^ Nat.clog 2 (2 * (140 * (d + 1) ^ 3) ^ (2 * d) + 1) ≤ 2 ^ cutExpB d :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp [cutExpB]; omega)
    omega
  have hexp_le : cutExpB d + 2 * d * s ≤ m := by
    have hB_le : cutExpB d ≤ s := by dsimp [s, cutExpS]; omega
    have h2d_le : 2 * d ≤ s := by dsimp [s, cutExpS]; omega
    have hprod : 2 * d * s ≤ s * s := Nat.mul_le_mul_right s h2d_le
    nlinarith
  have hfactor_le : 2 * (140 * (d + 1) ^ 3) ^ (2 * d) * m ^ (2 * d) ≤ c := by
    calc
      2 * (140 * (d + 1) ^ 3) ^ (2 * d) * m ^ (2 * d)
          ≤ 2 ^ cutExpB d * (2 ^ s) ^ (2 * d) := Nat.mul_le_mul_right _ hB_pow
      _ = 2 ^ cutExpB d * 2 ^ (2 * d * s) := by rw [← pow_mul, mul_comm s (2 * d)]
      _ = 2 ^ (cutExpB d + 2 * d * s) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hexp_le
      _ = c := hc_eq.symm
  calc
    2 * simplexDecompCountBound d (epsNetSizeBound d c')
        ≤ 2 * (140 * (d + 1) ^ 3 * m * c) ^ (2 * d) :=
          Nat.mul_le_mul_left 2 (simplexDecompCountBound_le_pow hbase2_le)
    _ = (2 * (140 * (d + 1) ^ 3) ^ (2 * d) * m ^ (2 * d)) * c ^ (2 * d) := by
          rw [mul_pow, mul_pow]; ring
    _ ≤ c * c ^ (2 * d) := Nat.mul_le_mul_right _ hfactor_le
    _ = c ^ (2 * d + 1) := by rw [pow_succ']

/-! ### Simplex Partitioning and Hierarchical Point-Location Tree `PLTree d` -/

/-- Add two `AffineFunc d` values in `RealRAM` (`d + 1` steps). -/
private def rAddAffine {d : ℕ} (a b : AffineFunc d) : RealRAM (AffineFunc d) := do
  let norm ← rTabulate d (fun j => rAdd (a.normal j) (b.normal j))
  let off ← rAdd a.offset b.offset
  pure ⟨WithLp.toLp 2 norm, off⟩

private lemma ramSteps_rAddAffine {d : ℕ} (a b : AffineFunc d) :
    ramSteps (rAddAffine a b) = d + 1 := by
  simp only [rAddAffine, ramSteps_bind, ramSteps_rTabulate, ramSteps_rAdd, ramSteps_pure,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private lemma eval_ramEval_rAddAffine {d : ℕ} (a b : AffineFunc d) (x : Point d) :
    (ramEval (rAddAffine a b)).eval x = a.eval x + b.eval x := by
  simp only [rAddAffine, ramEval_bind, ramEval_pure, ramEval_rTabulate, ramEval_rAdd,
    AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : Fin d, x i * (a.normal i + b.normal i) =
      (∑ i : Fin d, x i * a.normal i) + ∑ i : Fin d, x i * b.normal i := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hsum]; ring

/-- Subtract `b` from `a` in `RealRAM` (`d + 1` steps). -/
private def rSubAffine {d : ℕ} (a b : AffineFunc d) : RealRAM (AffineFunc d) := do
  let norm ← rTabulate d (fun j => rSub (a.normal j) (b.normal j))
  let off ← rSub a.offset b.offset
  pure ⟨WithLp.toLp 2 norm, off⟩

private lemma ramSteps_rSubAffine {d : ℕ} (a b : AffineFunc d) :
    ramSteps (rSubAffine a b) = d + 1 := by
  simp only [rSubAffine, ramSteps_bind, ramSteps_rTabulate, ramSteps_rSub, ramSteps_pure,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private lemma eval_ramEval_rSubAffine {d : ℕ} (a b : AffineFunc d) (x : Point d) :
    (ramEval (rSubAffine a b)).eval x = a.eval x - b.eval x := by
  simp only [rSubAffine, ramEval_bind, ramEval_pure, ramEval_rTabulate, ramEval_rSub,
    AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : Fin d, x i * (a.normal i - b.normal i) =
      (∑ i : Fin d, x i * a.normal i) - ∑ i : Fin d, x i * b.normal i := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hsum]; ring

/-- Check whether `∀ w ∈ verts, 0 ≤ h.eval w` and `∀ w ∈ verts, h.eval w ≤ 0` in `RealRAM`. -/
private def rCheckSignsOnVerts {d : ℕ} (h : AffineFunc d) (verts : List (Point d)) :
    RealRAM (Bool × Bool) :=
  rFoldl (fun st w => do
    let v ← rEvalAffine h w
    let ge0 ← rLe 0 v
    let le0 ← rLe v 0
    pure (st.1 && ge0, st.2 && le0)) (true, true) verts

private lemma ramSteps_rCheckSignsOnVerts_le {d : ℕ} (h : AffineFunc d) (verts : List (Point d)) :
    ramSteps (rCheckSignsOnVerts h verts) ≤ verts.length * (2 * d + 3) := by
  unfold rCheckSignsOnVerts
  apply ramSteps_rFoldl_le
  intro st w
  simp only [ramSteps_bind, ramSteps_rEvalAffine, ramSteps_rLe, ramSteps_pure, add_zero]
  omega

private lemma ramEval_rCheckSignsOnVerts_iff {d : ℕ} (h : AffineFunc d) (verts : List (Point d)) :
    ((ramEval (rCheckSignsOnVerts h verts)).1 = true ↔ ∀ w ∈ verts, 0 ≤ h.eval w) ∧
    ((ramEval (rCheckSignsOnVerts h verts)).2 = true ↔ ∀ w ∈ verts, h.eval w ≤ 0) := by
  unfold rCheckSignsOnVerts
  rw [ramEval_rFoldl]
  have hfn : (fun (s : Bool × Bool) (w : Point d) => ramEval (do
      let v ← rEvalAffine h w
      let ge0 ← rLe 0 v
      let le0 ← rLe v 0
      pure (s.1 && ge0, s.2 && le0))) =
      (fun s w => (s.1 && ramEval (rLe 0 (h.eval w)), s.2 && ramEval (rLe (h.eval w) 0))) := by
    funext s w
    simp only [ramEval_bind, ramEval_pure, ramEval_rEvalAffine]
  rw [hfn]
  have hgen : ∀ (st : Bool × Bool) (ls : List (Point d)),
      let out := ls.foldl (fun s w =>
        (s.1 && ramEval (rLe 0 (h.eval w)), s.2 && ramEval (rLe (h.eval w) 0))) st
      (out.1 = true ↔ st.1 = true ∧ ∀ w ∈ ls, 0 ≤ h.eval w) ∧
      (out.2 = true ↔ st.2 = true ∧ ∀ w ∈ ls, h.eval w ≤ 0) := by
    intro st ls
    induction ls generalizing st with
    | nil => simp
    | cons w rest ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih
        (st.1 && ramEval (rLe 0 (h.eval w)), st.2 && ramEval (rLe (h.eval w) 0))
      simp only [Bool.and_eq_true, ramEval_rLe_eq_true] at h1 h2
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · constructor
        · rintro ⟨⟨hs, hw⟩, hr⟩
          refine ⟨hs, fun x hx => ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hm
          · exact hw
          · exact hr x hm
        · rintro ⟨hs, hall⟩
          exact ⟨⟨hs, hall w (List.mem_cons_self ..)⟩,
            fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
      · constructor
        · rintro ⟨⟨hs, hw⟩, hr⟩
          refine ⟨hs, fun x hx => ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hm
          · exact hw
          · exact hr x hm
        · rintro ⟨hs, hall⟩
          exact ⟨⟨hs, hall w (List.mem_cons_self ..)⟩,
            fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
  simpa using hgen (true, true) verts

/-- Partition `H` relative to simplex vertices `verts`: non-crossing hyperplanes are accumulated
into `acc`, while strictly crossing hyperplanes are collected in the output list. -/
private def rPartitionForCell {d : ℕ} (acc : AffineFunc d) (verts : List (Point d))
    (H : List (AffineFunc d)) : RealRAM (AffineFunc d × List (AffineFunc d)) :=
  rFoldl (fun st h => do
    let signs ← rCheckSignsOnVerts h verts
    if signs.1 then do
      let acc' ← rAddAffine st.1 h
      pure (acc', st.2)
    else if signs.2 then do
      let acc' ← rSubAffine st.1 h
      pure (acc', st.2)
    else
      pure (st.1, h :: st.2)) (acc, []) H

private lemma ramSteps_rPartitionForCell_le {d : ℕ} (acc : AffineFunc d) (verts : List (Point d))
    (H : List (AffineFunc d)) :
    ramSteps (rPartitionForCell acc verts H) ≤
      H.length * (verts.length * (2 * d + 3) + (d + 1)) := by
  unfold rPartitionForCell
  apply ramSteps_rFoldl_le
  intro st h
  simp only [ramSteps_bind]
  have h1 := ramSteps_rCheckSignsOnVerts_le h verts
  split_ifs
  · simp only [ramSteps_bind, ramSteps_rAddAffine, ramSteps_pure, add_zero]; omega
  · simp only [ramSteps_bind, ramSteps_rSubAffine, ramSteps_pure, add_zero]; omega
  · simp only [ramSteps_pure, add_zero]; omega

private lemma affine_nonneg_on_convexHull {d : ℕ} {h : AffineFunc d} {verts : List (Point d)}
    (hall : ∀ w ∈ verts, 0 ≤ h.eval w) {q : Point d}
    (hq : q ∈ convexHull ℝ {w : Point d | w ∈ verts}) : 0 ≤ h.eval q := by
  have hconv : Convex ℝ {x : Point d | 0 ≤ h.eval x} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, AffineFunc.eval_eq, inner_add_right,
      inner_smul_right] at hx₁ hx₂ ⊢
    have heq : a * inner ℝ h.normal x₁ + b * inner ℝ h.normal x₂ - h.offset =
        a * (inner ℝ h.normal x₁ - h.offset) + b * (inner ℝ h.normal x₂ - h.offset) := by
      have : (a + b) * h.offset = h.offset := by rw [hab, one_mul]
      linarith
    rw [heq]; nlinarith
  exact convexHull_min (fun w hw => hall w hw) hconv hq

private lemma affine_nonpos_on_convexHull {d : ℕ} {h : AffineFunc d} {verts : List (Point d)}
    (hall : ∀ w ∈ verts, h.eval w ≤ 0) {q : Point d}
    (hq : q ∈ convexHull ℝ {w : Point d | w ∈ verts}) : h.eval q ≤ 0 := by
  have hconv : Convex ℝ {x : Point d | h.eval x ≤ 0} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, AffineFunc.eval_eq, inner_add_right,
      inner_smul_right] at hx₁ hx₂ ⊢
    have heq : a * inner ℝ h.normal x₁ + b * inner ℝ h.normal x₂ - h.offset =
        a * (inner ℝ h.normal x₁ - h.offset) + b * (inner ℝ h.normal x₂ - h.offset) := by
      have : (a + b) * h.offset = h.offset := by rw [hab, one_mul]
      linarith
    rw [heq]; nlinarith
  exact convexHull_min (fun w hw => hall w hw) hconv hq

/-- Exact correctness and crossing-count bound for `rPartitionForCell`. -/
private lemma ramEval_rPartitionForCell_spec {d : ℕ} (acc : AffineFunc d) (verts : List (Point d))
    (H : List (AffineFunc d)) :
    let res := ramEval (rPartitionForCell acc verts H)
    (∀ q ∈ convexHull ℝ {w : Point d | w ∈ verts},
      res.1.eval q + (res.2.map (fun h => |h.eval q|)).sum =
        acc.eval q + (H.map (fun h => |h.eval q|)).sum) ∧
    res.2.length ≤
      (verts.flatMap (fun w₁ => verts.map (fun w₂ => crossCount H w₁ w₂))).sum := by
  dsimp only
  unfold rPartitionForCell
  rw [ramEval_rFoldl]
  have hgen : ∀ (st : AffineFunc d × List (AffineFunc d)) (ls : List (AffineFunc d)),
      let res := ls.foldl (fun s h => ramEval (do
        let signs ← rCheckSignsOnVerts h verts
        if signs.1 then do let acc' ← rAddAffine s.1 h; pure (acc', s.2)
        else if signs.2 then do let acc' ← rSubAffine s.1 h; pure (acc', s.2)
        else pure (s.1, h :: s.2))) st
      (∀ q ∈ convexHull ℝ {w : Point d | w ∈ verts},
        res.1.eval q + (res.2.map (fun h => |h.eval q|)).sum =
          st.1.eval q + (st.2.map (fun h => |h.eval q|)).sum +
            (ls.map (fun h => |h.eval q|)).sum) ∧
      res.2.length ≤ st.2.length +
        (verts.flatMap (fun w₁ => verts.map (fun w₂ => crossCount ls w₁ w₂))).sum := by
    intro st ls
    induction ls generalizing st with
    | nil =>
      refine ⟨fun q _ => by simp, ?_⟩
      simp only [List.foldl_nil, Nat.le_add_right]
    | cons h rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      set next := ramEval (do
        let signs ← rCheckSignsOnVerts h verts
        if signs.1 then do let acc' ← rAddAffine st.1 h; pure (acc', st.2)
        else if signs.2 then do let acc' ← rSubAffine st.1 h; pure (acc', st.2)
        else pure (st.1, h :: st.2))
      obtain ⟨hval, hlen⟩ := ih next
      have hsigns := ramEval_rCheckSignsOnVerts_iff h verts
      have hle_sum : ∀ {α : Type} (xs : List α) (f g : α → ℕ),
          (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
        intro α xs f g hfg
        induction xs with
        | nil => simp
        | cons x tail iht =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := hfg x (List.mem_cons_self ..)
          have h2 := iht (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
          omega
      have hflat_le : ∀ (xs : List (Point d)),
          (xs.flatMap (fun w₁ => verts.map (fun w₂ => crossCount rest w₁ w₂))).sum ≤
          (xs.flatMap (fun w₁ => verts.map (fun w₂ => crossCount (h :: rest) w₁ w₂))).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons w₁ tail iht =>
          simp only [List.flatMap_cons, List.sum_append]
          have h1 := hle_sum verts (fun w₂ => crossCount rest w₁ w₂)
            (fun w₂ => crossCount (h :: rest) w₁ w₂) (fun w₂ _ => by
              rw [crossCount_cons]; omega)
          omega
      have hpair_mono := hflat_le verts
      by_cases h1 : (ramEval (rCheckSignsOnVerts h verts)).1 = true
      · have hnext : next = (ramEval (rAddAffine st.1 h), st.2) := by
          dsimp [next]; simp only [ramEval_bind, h1, ↓reduceIte, ramEval_pure]
        have hnext_len : next.2.length = st.2.length := by rw [hnext]
        refine ⟨fun q hq => ?_, by omega⟩
        rw [hval q hq, hnext, eval_ramEval_rAddAffine]
        have hnn : 0 ≤ h.eval q := affine_nonneg_on_convexHull (hsigns.1.mp h1) hq
        rw [abs_of_nonneg hnn]; ring
      · have h1f : (ramEval (rCheckSignsOnVerts h verts)).1 = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : (ramEval (rCheckSignsOnVerts h verts)).2 = true
        · have hnext : next = (ramEval (rSubAffine st.1 h), st.2) := by
            dsimp [next]
            simp only [ramEval_bind, h1f, Bool.false_eq_true, h2, ↓reduceIte, ramEval_pure]
          have hnext_len : next.2.length = st.2.length := by rw [hnext]
          refine ⟨fun q hq => ?_, by omega⟩
          rw [hval q hq, hnext, eval_ramEval_rSubAffine]
          have hnp : h.eval q ≤ 0 := affine_nonpos_on_convexHull (hsigns.2.mp h2) hq
          rw [abs_of_nonpos hnp]; ring
        · have h2f : (ramEval (rCheckSignsOnVerts h verts)).2 = false := Bool.eq_false_iff.mpr h2
          have hnext : next = (st.1, h :: st.2) := by
            dsimp [next]
            simp only [ramEval_bind, h1f, h2f, Bool.false_eq_true, ↓reduceIte, ramEval_pure]
          have hnext_len : next.2.length = st.2.length + 1 := by rw [hnext]; simp
          -- Both `¬ (∀ w ∈ verts, 0 ≤ h.eval w)` and `¬ (∀ w ∈ verts, h.eval w ≤ 0)`, so some
          -- pair `(w₁, w₂) ∈ verts × verts` satisfies `strictlyCrosses h w₁ w₂`!
          have hnot1 : ¬ ∀ w ∈ verts, 0 ≤ h.eval w := fun hall => h1 (hsigns.1.mpr hall)
          have hnot2 : ¬ ∀ w ∈ verts, h.eval w ≤ 0 := fun hall => h2 (hsigns.2.mpr hall)
          push Not at hnot1 hnot2
          obtain ⟨w₁, hw₁, hw₁_neg⟩ := hnot1
          obtain ⟨w₂, hw₂, hw₂_pos⟩ := hnot2
          have hcr : strictlyCrosses h w₁ w₂ := by
            rw [strictlyCrosses_iff]; nlinarith
          have hpair_strict :
              (verts.flatMap (fun a => verts.map (fun b => crossCount rest a b))).sum + 1 ≤
              (verts.flatMap (fun a => verts.map (fun b => crossCount (h :: rest) a b))).sum := by
            have hrow_strict : ∀ (a : Point d) (bs : List (Point d)),
                (∃ b ∈ bs, strictlyCrosses h a b) →
                (bs.map (fun b => crossCount rest a b)).sum + 1 ≤
                  (bs.map (fun b => crossCount (h :: rest) a b)).sum := by
              intro a bs
              induction bs with
              | nil => rintro ⟨_, h, _⟩; simp at h
              | cons b tail ihb =>
                rintro ⟨b', hb', hcr'⟩
                simp only [List.map_cons, List.sum_cons]
                rw [List.mem_cons] at hb'
                rcases hb' with rfl | htail
                · have hhead : crossCount (h :: rest) a b' = 1 + crossCount rest a b' := by
                    rw [crossCount_cons]; simp [hcr']
                  have htail_le := hle_sum tail (fun x => crossCount rest a x)
                    (fun x => crossCount (h :: rest) a x)
                    (fun x _ => by rw [crossCount_cons]; omega)
                  omega
                · have hsub := ihb ⟨b', htail, hcr'⟩
                  rw [crossCount_cons]
                  omega
            have houter : ∀ (as : List (Point d)), w₁ ∈ as →
                (as.flatMap (fun a => verts.map (fun b => crossCount rest a b))).sum + 1 ≤
                (as.flatMap (fun a => verts.map (fun b => crossCount (h :: rest) a b))).sum := by
              intro as
              induction as with
              | nil => intro h; simp at h
              | cons a tail iha =>
                intro hmem
                simp only [List.flatMap_cons, List.sum_append]
                rw [List.mem_cons] at hmem
                rcases hmem with rfl | htail
                · have h1 := hrow_strict w₁ verts ⟨w₂, hw₂, hcr⟩
                  have h2 := hflat_le tail
                  omega
                · have h1 := hle_sum verts (fun b => crossCount rest a b)
                    (fun b => crossCount (h :: rest) a b)
                    (fun b _ => by rw [crossCount_cons]; omega)
                  have h2 := iha htail
                  omega
            exact houter verts hw₁
          refine ⟨fun q hq => ?_, by omega⟩
          rw [hval q hq, hnext]
          simp only [List.map_cons, List.sum_cons]; ring
  obtain ⟨hval, hlen⟩ := hgen (acc, []) H
  refine ⟨fun q hq => ?_, by simpa using hlen⟩
  simpa using hval q hq

/-- Hierarchical simplex point-location tree on `Δ_d`. -/
public inductive PLTree (d : ℕ) : Type
  | leaf (acc : AffineFunc d) (rem : List (AffineFunc d))
  | node (children : List (SimplexTester d × PLTree d))

private def rBuildChildren (d : ℕ) (acc : AffineFunc d) (H : List (AffineFunc d))
    (recurse : (H' : List (AffineFunc d)) → H'.length < H.length → AffineFunc d →
      RealRAM (PLTree d)) :
    List (SimplexCell d) → RealRAM (List (SimplexTester d × PLTree d))
  | [] => pure []
  | cell :: rest => do
    let part ← rPartitionForCell acc cell.verts H
    let child ← if hlt : part.2.length < H.length then
      recurse part.2 hlt part.1
    else
      pure (PLTree.leaf part.1 part.2)
    let tail ← rBuildChildren d acc H recurse rest
    pure ((cell.tester, child) :: tail)

/-- Recursively build a `PLTree d` for `H` on `Δ_d` via deterministic `(1 / c')`-nets and
simplex triangulation. -/
public def rPreprocessSimplex (d : ℕ) (acc : AffineFunc d) (H : List (AffineFunc d)) :
    RealRAM (PLTree d) :=
  if H.length < cutConst d then
    pure (PLTree.leaf acc H)
  else do
    let R ← rEpsNetSegments d (cutConst d * (d + 1) ^ 2) H
    let cells ← rDecomposeSimplex d R
    let children ← rBuildChildren d acc H (fun H' _ acc' => rPreprocessSimplex d acc' H') cells
    pure (PLTree.node children)
termination_by H.length

/-- Query a `PLTree d` at `q ∈ Δ_d` in `RealRAM`. -/
public def rQueryTree {d : ℕ} : PLTree d → Point d → RealRAM ℝ
  | PLTree.leaf acc rem, q => do
    let base ← rEvalAffine acc q
    rFoldl (fun s h => do
      let v ← rEvalAffine h q
      let av ← rAbs v
      rAdd s av) base rem
  | PLTree.node children, q => rQueryChildren children q
where
  rQueryChildren : List (SimplexTester d × PLTree d) → Point d → RealRAM ℝ
    | [], _ => pure 0
    | (t, sub) :: rest, q => do
      let hit ← rMemSimplex t q
      if hit then rQueryTree sub q else rQueryChildren rest q

/-- Per-node preprocessing overhead constant `C_node(d)` for `rPreprocessSimplex`. -/
private def nodeStepConst (d : ℕ) : ℕ :=
  let c' := cutConst d * (d + 1) ^ 2
  let r := epsNetSizeBound d c'
  let B := simplexDecompCountBound d r
  epsNetStepConst d c' + simplexDecompStepBound d r +
    B * ((d + 1) * (2 * d + 3) + (d + 1))

/-- Preprocessing step-count constant for `rPreprocessSimplex`. -/
private def preprocSimplexConst (d : ℕ) : ℕ :=
  4 * nodeStepConst d

/-- Helper lemma: for any cell emitted by `rDecomposeSimplex d R` where `R` is the `(1 / c')`-net
of `H`, the crossing sublist from `rPartitionForCell` has length `≤ H.length / cutConst d`. -/
private lemma partition_cross_length_le (d : ℕ) (acc : AffineFunc d) (H : List (AffineFunc d))
    {cell : SimplexCell d}
    (hcell : cell ∈ ramEval (rDecomposeSimplex d
      (ramEval (rEpsNetSegments d (cutConst d * (d + 1) ^ 2) H)))) :
    (ramEval (rPartitionForCell acc cell.verts H)).2.length ≤ H.length / cutConst d := by
  set c' := cutConst d * (d + 1) ^ 2
  set R := ramEval (rEpsNetSegments d c' H)
  have hc'_pos : 1 ≤ c' := by
    have h1 := cutConst_ge_two d
    have h2 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
    dsimp [c']
    nlinarith
  obtain ⟨_, hlen_v, _, _, havoid_cell⟩ := ramEval_rDecomposeSimplex_cell_spec d R cell hcell
  have hpart_le := (ramEval_rPartitionForCell_spec acc cell.verts H).2
  have hpair_bd : ∀ w₁ ∈ cell.verts, ∀ w₂ ∈ cell.verts, c' * crossCount H w₁ w₂ ≤ H.length :=
    fun w₁ hw₁ w₂ hw₂ =>
      ramEval_rEpsNetSegments_net d c' hc'_pos H w₁ w₂ (fun h hh => havoid_cell h hh w₁ hw₁ w₂ hw₂)
  have hsum_bd : c' * (cell.verts.flatMap (fun w₁ =>
      cell.verts.map (fun w₂ => crossCount H w₁ w₂))).sum ≤
      (cell.verts.length * cell.verts.length) * H.length := by
    have hrow : ∀ (w₁ : Point d) (bs : List (Point d)),
        (∀ w₂ ∈ bs, c' * crossCount H w₁ w₂ ≤ H.length) →
        c' * (bs.map (fun w₂ => crossCount H w₁ w₂)).sum ≤ bs.length * H.length := by
      intro w₁ bs hbs
      induction bs with
      | nil => simp
      | cons w₂ rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, mul_add]
        have h1 := hbs w₂ (List.mem_cons_self ..)
        have h2 := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
        have : (rest.length + 1) * H.length = H.length + rest.length * H.length := by ring
        omega
    have houter : ∀ (as : List (Point d)),
        (∀ w₁ ∈ as, ∀ w₂ ∈ cell.verts, c' * crossCount H w₁ w₂ ≤ H.length) →
        c' * (as.flatMap (fun w₁ => cell.verts.map (fun w₂ => crossCount H w₁ w₂))).sum ≤
          (as.length * cell.verts.length) * H.length := by
      intro as has
      induction as with
      | nil => simp
      | cons w₁ rest ih =>
        simp only [List.flatMap_cons, List.sum_append, List.length_cons, mul_add]
        have h1 := hrow w₁ cell.verts (has w₁ (List.mem_cons_self ..))
        have h2 := ih (fun x hx => has x (List.mem_cons_of_mem _ hx))
        have : (rest.length + 1) * cell.verts.length * H.length =
            cell.verts.length * H.length + rest.length * cell.verts.length * H.length := by ring
        omega
    exact houter cell.verts hpair_bd
  have hcomb : cutConst d * (d + 1) ^ 2 *
      (ramEval (rPartitionForCell acc cell.verts H)).2.length ≤ (d + 1) ^ 2 * H.length := by
    calc
      cutConst d * (d + 1) ^ 2 * (ramEval (rPartitionForCell acc cell.verts H)).2.length
          ≤ c' * (cell.verts.flatMap (fun w₁ =>
              cell.verts.map (fun w₂ => crossCount H w₁ w₂))).sum :=
            Nat.mul_le_mul_left c' hpart_le
      _ ≤ (cell.verts.length * cell.verts.length) * H.length := hsum_bd
      _ ≤ (d + 1) ^ 2 * H.length := by
            rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hlen_v hlen_v)
  have hd2_pos : 0 < (d + 1) ^ 2 := by positivity
  have hmul_le :
      cutConst d * (ramEval (rPartitionForCell acc cell.verts H)).2.length ≤ H.length := by
    apply Nat.le_of_mul_le_mul_left _ hd2_pos
    calc
      (d + 1) ^ 2 * (cutConst d * (ramEval (rPartitionForCell acc cell.verts H)).2.length)
          = cutConst d * (d + 1) ^ 2 * (ramEval (rPartitionForCell acc cell.verts H)).2.length := by
            ring
      _ ≤ (d + 1) ^ 2 * H.length := hcomb
  exact (Nat.le_div_iff_mul_le (by have := cutConst_ge_two d; omega)).mpr
    (by rw [mul_comm]; exact hmul_le)

private lemma ramSteps_rPreprocessSimplex_le (d : ℕ) :
    ∀ (H : List (AffineFunc d)) (acc : AffineFunc d),
      ramSteps (rPreprocessSimplex d acc H) ≤ preprocSimplexConst d * H.length ^ (2 * d + 1) := by
  intro H
  induction hn : H.length using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    subst hn
    intro acc
    rw [rPreprocessSimplex]
    split_ifs with hlt
    · simp
    · simp only [ramSteps_bind, ramSteps_pure, add_zero]
      set c := cutConst d
      set c' := c * (d + 1) ^ 2
      set R := ramEval (rEpsNetSegments d c' H)
      set cells := ramEval (rDecomposeSimplex d R)
      have hc2 : 2 ≤ c := cutConst_ge_two d
      have hH_ge : c ≤ H.length := by omega
      have hH_pos : 1 ≤ H.length := by omega
      have hnet : ramSteps (rEpsNetSegments d c' H) ≤
          epsNetStepConst d c' * (H.length ^ (d + 1) + 1) := ramSteps_rEpsNetSegments_le d c' H
      have hR_len : R.length ≤ epsNetSizeBound d c' := ramEval_rEpsNetSegments_length_le d c' H
      have hdec : ramSteps (rDecomposeSimplex d R) ≤
          simplexDecompStepBound d (epsNetSizeBound d c') :=
        le_trans (ramSteps_rDecomposeSimplex_le d R) (simplexDecompStepBound_mono hR_len)
      have hcells_len : cells.length ≤ simplexDecompCountBound d (epsNetSizeBound d c') :=
        le_trans (ramEval_rDecomposeSimplex_length_le d R) (simplexDecompCountBound_mono hR_len)
      have hchildren : ∀ cs : List (SimplexCell d),
          (∀ cell ∈ cs, cell ∈ cells) →
          ramSteps (rBuildChildren d acc H
            (fun H' _ acc' => rPreprocessSimplex d acc' H') cs) ≤
          cs.length * (H.length * ((d + 1) * (2 * d + 3) + (d + 1)) +
            preprocSimplexConst d * (H.length / c) ^ (2 * d + 1)) := by
        intro cs hcs
        induction cs with
        | nil => simp [rBuildChildren]
        | cons cell tail iht =>
          simp only [rBuildChildren, ramSteps_bind, List.length_cons]
          have hcmem := hcs cell (List.mem_cons_self ..)
          have hvlen := (ramEval_rDecomposeSimplex_cell_spec d R cell hcmem).2.1
          have hpart_st : ramSteps (rPartitionForCell acc cell.verts H) ≤
              H.length * ((d + 1) * (2 * d + 3) + (d + 1)) :=
            le_trans (ramSteps_rPartitionForCell_le acc cell.verts H)
              (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hvlen) _))
          set part := ramEval (rPartitionForCell acc cell.verts H)
          have hcross_le : part.2.length ≤ H.length / c :=
            partition_cross_length_le d acc H hcmem
          have hcross_lt : part.2.length < H.length := by
            have : H.length / c < H.length := Nat.div_lt_self (by omega) (by omega)
            omega
          simp only [hcross_lt, ↓reduceDIte, ramSteps_bind, ramSteps_pure, add_zero]
          have hrec : ramSteps (rPreprocessSimplex d part.1 part.2) ≤
              preprocSimplexConst d * (H.length / c) ^ (2 * d + 1) :=
            le_trans (ih part.2.length hcross_lt part.2 rfl part.1)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcross_le _))
          have htail := iht (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
          set U := H.length * ((d + 1) * (2 * d + 3) + (d + 1)) +
            preprocSimplexConst d * (H.length / c) ^ (2 * d + 1)
          have heq : (tail.length + 1) * U = U + tail.length * U := by ring
          omega
      have hch := hchildren cells (fun _ h => h)
      set B := simplexDecompCountBound d (epsNetSizeBound d c')
      have hch' : ramSteps (rBuildChildren d acc H
          (fun H' _ acc' => rPreprocessSimplex d acc' H') cells) ≤
          B * (H.length * ((d + 1) * (2 * d + 3) + (d + 1))) +
          B * (preprocSimplexConst d * (H.length / c) ^ (2 * d + 1)) := by
        calc
          _ ≤ cells.length * (H.length * ((d + 1) * (2 * d + 3) + (d + 1)) +
                preprocSimplexConst d * (H.length / c) ^ (2 * d + 1)) := hch
          _ ≤ B * (H.length * ((d + 1) * (2 * d + 3) + (d + 1)) +
                preprocSimplexConst d * (H.length / c) ^ (2 * d + 1)) :=
                Nat.mul_le_mul_right _ hcells_len
          _ = B * (H.length * ((d + 1) * (2 * d + 3) + (d + 1))) +
                B * (preprocSimplexConst d * (H.length / c) ^ (2 * d + 1)) := by ring
      -- Bound non-recursive work by `2 * nodeStepConst d * H.length ^ (2 * d + 1)`.
      have hpow_ge1 : 1 ≤ H.length ^ (2 * d + 1) := Nat.one_le_pow _ _ hH_pos
      have hpow_d1 : H.length ^ (d + 1) ≤ H.length ^ (2 * d + 1) :=
        Nat.pow_le_pow_right hH_pos (by omega)
      have hpow_1 : H.length ≤ H.length ^ (2 * d + 1) :=
        Nat.le_self_pow (by omega) H.length
      have hnonrec : ramSteps (rEpsNetSegments d c' H) + ramSteps (rDecomposeSimplex d R) +
          B * (H.length * ((d + 1) * (2 * d + 3) + (d + 1))) ≤
          2 * nodeStepConst d * H.length ^ (2 * d + 1) := by
        have h1 : epsNetStepConst d c' * (H.length ^ (d + 1) + 1) ≤
            2 * epsNetStepConst d c' * H.length ^ (2 * d + 1) := by
          have : H.length ^ (d + 1) + 1 ≤ 2 * H.length ^ (2 * d + 1) := by omega
          calc
            epsNetStepConst d c' * (H.length ^ (d + 1) + 1)
                ≤ epsNetStepConst d c' * (2 * H.length ^ (2 * d + 1)) := Nat.mul_le_mul_left _ this
            _ = 2 * epsNetStepConst d c' * H.length ^ (2 * d + 1) := by ring
        have h2 : simplexDecompStepBound d (epsNetSizeBound d c') ≤
            simplexDecompStepBound d (epsNetSizeBound d c') * H.length ^ (2 * d + 1) :=
          Nat.le_mul_of_pos_right _ hpow_ge1
        have h3 : B * (H.length * ((d + 1) * (2 * d + 3) + (d + 1))) ≤
            (B * ((d + 1) * (2 * d + 3) + (d + 1))) * H.length ^ (2 * d + 1) := by
          calc
            B * (H.length * ((d + 1) * (2 * d + 3) + (d + 1)))
                = (B * ((d + 1) * (2 * d + 3) + (d + 1))) * H.length := by ring
            _ ≤ (B * ((d + 1) * (2 * d + 3) + (d + 1))) * H.length ^ (2 * d + 1) :=
                  Nat.mul_le_mul_left _ hpow_1
        have h4 : 2 * epsNetStepConst d c' * H.length ^ (2 * d + 1) +
            simplexDecompStepBound d (epsNetSizeBound d c') * H.length ^ (2 * d + 1) +
            (B * ((d + 1) * (2 * d + 3) + (d + 1))) * H.length ^ (2 * d + 1) ≤
            2 * nodeStepConst d * H.length ^ (2 * d + 1) := by
          have hc_le : 2 * epsNetStepConst d c' +
              simplexDecompStepBound d (epsNetSizeBound d c') +
              B * ((d + 1) * (2 * d + 3) + (d + 1)) ≤ 2 * nodeStepConst d := by
            dsimp [nodeStepConst, B, c', c]; omega
          calc
            _ = (2 * epsNetStepConst d c' +
                  simplexDecompStepBound d (epsNetSizeBound d c') +
                  B * ((d + 1) * (2 * d + 3) + (d + 1))) * H.length ^ (2 * d + 1) := by ring
            _ ≤ 2 * nodeStepConst d * H.length ^ (2 * d + 1) := Nat.mul_le_mul_right _ hc_le
        omega
      -- Bound recursive work using `2 * B ≤ c ^ (2 * d + 1)`!
      have hrec_tot : B * (preprocSimplexConst d * (H.length / c) ^ (2 * d + 1)) ≤
          2 * nodeStepConst d * H.length ^ (2 * d + 1) := by
        have hmaster := two_mul_decomp_le_cutConst_pow d
        have hdiv : (c * (H.length / c)) ^ (2 * d + 1) ≤ H.length ^ (2 * d + 1) :=
          Nat.pow_le_pow_left (Nat.mul_div_le H.length c) _
        rw [mul_pow] at hdiv
        have h2B : 2 * B * (H.length / c) ^ (2 * d + 1) ≤ H.length ^ (2 * d + 1) :=
          le_trans (Nat.mul_le_mul_right _ hmaster) hdiv
        calc
          B * (preprocSimplexConst d * (H.length / c) ^ (2 * d + 1))
              = (2 * nodeStepConst d) * (2 * B * (H.length / c) ^ (2 * d + 1)) := by
                dsimp [preprocSimplexConst]; ring
          _ ≤ 2 * nodeStepConst d * H.length ^ (2 * d + 1) := Nat.mul_le_mul_left _ h2B
      have h4eq : 2 * nodeStepConst d * H.length ^ (2 * d + 1) +
          2 * nodeStepConst d * H.length ^ (2 * d + 1) =
          preprocSimplexConst d * H.length ^ (2 * d + 1) := by
        dsimp [preprocSimplexConst]; ring
      omega

/-- Per-level query cost constant for `rQueryTree`. -/
private def queryLevelConst (d : ℕ) : ℕ :=
  let B := simplexDecompCountBound d (epsNetSizeBound d (cutConst d * (d + 1) ^ 2))
  B * (2 * d * d + 5 * d + 2) + cutConst d * (2 * d + 4) + (2 * d + 1)

/-- Joint exactness and logarithmic query-time guarantee for `rPreprocessSimplex` + `rQueryTree`. -/
private lemma ramEval_and_steps_rQueryTree_preprocessSimplex (d : ℕ) :
    ∀ (H : List (AffineFunc d)) (acc : AffineFunc d) (q : Point d),
      inStdSimplex q →
      let T := ramEval (rPreprocessSimplex d acc H)
      ramEval (rQueryTree T q) = acc.eval q + (H.map (fun h => |h.eval q|)).sum ∧
      ramSteps (rQueryTree T q) ≤ queryLevelConst d * (Nat.clog 2 (H.length + 1) + 1) := by
  intro H
  induction hn : H.length using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    subst hn
    intro acc q hq
    rw [rPreprocessSimplex]
    split_ifs with hlt
    · simp only [ramEval_pure, rQueryTree, ramEval_bind, ramSteps_bind, ramEval_rEvalAffine,
        ramSteps_rEvalAffine]
      have hleaf_eval : ∀ (init : ℝ) (ls : List (AffineFunc d)),
          ramEval (rFoldl (fun s h => do
            let v ← rEvalAffine h q; let av ← rAbs v; rAdd s av) init ls) =
          init + (ls.map (fun h => |h.eval q|)).sum := by
        intro init ls
        rw [ramEval_rFoldl]
        have hfn : (fun (s : ℝ) (h : AffineFunc d) => ramEval (do
            let v ← rEvalAffine h q; let av ← rAbs v; rAdd s av)) =
            (fun s h => s + |h.eval q|) := by
          funext s h
          simp only [ramEval_bind, ramEval_rEvalAffine, ramEval_rAbs, ramEval_rAdd]
        rw [hfn]
        induction ls generalizing init with
        | nil => simp
        | cons h rest ihr =>
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ihr (init + |h.eval q|)]; ring
      have hleaf_steps : ramSteps (rFoldl (fun s h => do
          let v ← rEvalAffine h q; let av ← rAbs v; rAdd s av) (acc.eval q) H) ≤
          H.length * (2 * d + 4) := by
        apply ramSteps_rFoldl_le
        intro s h
        simp only [ramSteps_bind, ramSteps_rEvalAffine, ramEval_rEvalAffine, ramSteps_rAdd]
        have := ramSteps_rAbs_le (h.eval q)
        omega
      refine ⟨hleaf_eval (acc.eval q) H, ?_⟩
      have h1 : (2 * d + 1) + H.length * (2 * d + 4) ≤ queryLevelConst d := by
        dsimp [queryLevelConst]
        have : H.length * (2 * d + 4) ≤ cutConst d * (2 * d + 4) :=
          Nat.mul_le_mul_right _ (le_of_lt hlt)
        omega
      have h2 : queryLevelConst d ≤ queryLevelConst d * (Nat.clog 2 (H.length + 1) + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    · simp only [ramEval_bind, ramEval_pure, rQueryTree]
      set c := cutConst d
      set c' := c * (d + 1) ^ 2
      set R := ramEval (rEpsNetSegments d c' H)
      set cells := ramEval (rDecomposeSimplex d R)
      have hc2 : 2 ≤ c := cutConst_ge_two d
      have hH_ge : c ≤ H.length := by omega
      have hcells_len : cells.length ≤ simplexDecompCountBound d (epsNetSizeBound d c') :=
        le_trans (ramEval_rDecomposeSimplex_length_le d R)
          (simplexDecompCountBound_mono (ramEval_rEpsNetSegments_length_le d c' H))
      obtain ⟨cellHit, hcellHit_mem, hcellHit_acc⟩ := ramEval_rDecomposeSimplex_covers d R q hq
      -- Helper induction over `cs : List (SimplexCell d)` containing `cellHit`.
      have hscan : ∀ cs : List (SimplexCell d),
          (∀ cell ∈ cs, cell ∈ cells) →
          (∃ cell ∈ cs, ramEval (rMemSimplex cell.tester q) = true) →
          let ch := ramEval (rBuildChildren d acc H
            (fun H' _ acc' => rPreprocessSimplex d acc' H') cs)
          ramEval (rQueryTree.rQueryChildren ch q) =
            acc.eval q + (H.map (fun h => |h.eval q|)).sum ∧
          ramSteps (rQueryTree.rQueryChildren ch q) ≤
            cs.length * (2 * d * d + 5 * d + 2) +
              queryLevelConst d * (Nat.clog 2 (H.length / c + 1) + 1) := by
        intro cs hcs hex
        induction cs with
        | nil => obtain ⟨_, h, _⟩ := hex; simp at h
        | cons cell tail iht =>
          have hcmem := hcs cell (List.mem_cons_self ..)
          have hmem_st := ramSteps_rMemSimplex_le cell.tester q
          set part := ramEval (rPartitionForCell acc cell.verts H)
          have hcross_le : part.2.length ≤ H.length / c :=
            partition_cross_length_le d acc H hcmem
          have hcross_lt : part.2.length < H.length := by
            have : H.length / c < H.length := Nat.div_lt_self (by omega) (by omega)
            omega
          have hch_eq :
              ramEval (rBuildChildren d acc H
                (fun H' _ acc' => rPreprocessSimplex d acc' H') (cell :: tail)) =
              (cell.tester, ramEval (rPreprocessSimplex d part.1 part.2)) ::
                ramEval (rBuildChildren d acc H
                  (fun H' _ acc' => rPreprocessSimplex d acc' H') tail) := by
            simp only [rBuildChildren, ramEval_bind]
            change ramEval (do
              let child ← if hlt : part.2.length < H.length then
                rPreprocessSimplex d part.1 part.2
              else
                pure (PLTree.leaf part.1 part.2)
              let tail' ← rBuildChildren d acc H
                (fun H' _ acc' => rPreprocessSimplex d acc' H') tail
              pure ((cell.tester, child) :: tail')) = _
            simp only [hcross_lt, ↓reduceDIte, ramEval_bind, ramEval_pure]
          dsimp only
          rw [hch_eq]
          simp only [rQueryTree.rQueryChildren, ramEval_bind, ramSteps_bind, List.length_cons]
          by_cases hhit : ramEval (rMemSimplex cell.tester q) = true
          · simp only [hhit, ↓reduceIte]
            obtain ⟨heval_sub, hsteps_sub⟩ := ih part.2.length hcross_lt part.2 rfl part.1 q hq
            have hq_hull : q ∈ convexHull ℝ {w : Point d | w ∈ cell.verts} :=
              ((ramEval_rDecomposeSimplex_cell_spec d R cell hcmem).2.2.2.1 q).mp hhit
            have hpart_eq := (ramEval_rPartitionForCell_spec acc cell.verts H).1 q hq_hull
            have hclog_sub : Nat.clog 2 (part.2.length + 1) ≤ Nat.clog 2 (H.length / c + 1) :=
              Nat.clog_mono_right 2 (by omega)
            have hsteps_sub' :
                ramSteps (rQueryTree (ramEval (rPreprocessSimplex d part.1 part.2)) q) ≤
                queryLevelConst d * (Nat.clog 2 (H.length / c + 1) + 1) :=
              le_trans hsteps_sub (Nat.mul_le_mul_left _ (by omega))
            have h1 : (tail.length + 1) * (2 * d * d + 5 * d + 2) =
                (2 * d * d + 5 * d + 2) + tail.length * (2 * d * d + 5 * d + 2) := by ring
            exact ⟨by rw [heval_sub, hpart_eq], by omega⟩
          · have hhitf : ramEval (rMemSimplex cell.tester q) = false := Bool.eq_false_iff.mpr hhit
            simp only [hhitf, Bool.false_eq_true, ↓reduceIte]
            have hex_tail : ∃ x ∈ tail, ramEval (rMemSimplex x.tester q) = true := by
              obtain ⟨x, hx, hacc⟩ := hex
              rw [List.mem_cons] at hx
              rcases hx with rfl | hm
              · exact absurd hacc hhit
              · exact ⟨x, hm, hacc⟩
            obtain ⟨heval_t, hsteps_t⟩ :=
              iht (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hex_tail
            have h1 : (tail.length + 1) * (2 * d * d + 5 * d + 2) =
                (2 * d * d + 5 * d + 2) + tail.length * (2 * d * d + 5 * d + 2) := by ring
            exact ⟨heval_t, by omega⟩
      obtain ⟨heval, hsteps⟩ := hscan cells (fun _ h => h) ⟨cellHit, hcellHit_mem, hcellHit_acc⟩
      refine ⟨heval, ?_⟩
      -- Bound `clog 2 (H.length / c + 1) + 1 ≤ clog 2 (H.length + 1)` using `2 ≤ c ≤ H.length`.
      have hclog_drop : Nat.clog 2 (H.length / c + 1) + 1 ≤ Nat.clog 2 (H.length + 1) := by
        have hhalf : H.length / c + 1 ≤ (H.length + 1 + 1) / 2 := by
          have : H.length / c ≤ H.length / 2 := Nat.div_le_div_left hc2 (by norm_num)
          omega
        have hmono := Nat.clog_mono_right 2 hhalf
        have hclog_step : Nat.clog 2 (H.length + 1) =
            Nat.clog 2 ((H.length + 1 + 1) / 2) + 1 := by
          rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
          congr 2
        omega
      have hscan_le : cells.length * (2 * d * d + 5 * d + 2) ≤ queryLevelConst d := by
        dsimp [queryLevelConst]
        have := Nat.mul_le_mul_right (2 * d * d + 5 * d + 2) hcells_len
        dsimp [c', c] at this
        omega
      have hcomb : queryLevelConst d + queryLevelConst d * (Nat.clog 2 (H.length / c + 1) + 1) ≤
          queryLevelConst d * (Nat.clog 2 (H.length + 1) + 1) := by
        have heq : queryLevelConst d + queryLevelConst d * (Nat.clog 2 (H.length / c + 1) + 1) =
            queryLevelConst d * (Nat.clog 2 (H.length / c + 1) + 1 + 1) := by ring
        rw [heq]
        exact Nat.mul_le_mul_left _ (by omega)
      omega

/-! ### `2^d`-Orthant Homogenization and Theorem `\label{thm:HDDAlg}` -/

/-- Sign `±1` of coordinate `j` in orthant `idx : Fin (2 ^ d)`. -/
private def orthantSign {d : ℕ} (idx : Fin (2 ^ d)) (j : Fin d) : ℝ :=
  if idx.1.testBit j.1 then -1 else 1

private def rOrthantIndexAux {d : ℕ} (q : Point d) : (k : ℕ) → k ≤ d → RealRAM {m : ℕ // m < 2 ^ k}
  | 0, _ => pure ⟨0, by norm_num⟩
  | k + 1, hk => do
    let prev ← rOrthantIndexAux q k (Nat.le_of_succ_le hk)
    let nn ← rLe 0 (q ⟨k, hk⟩)
    if nn then
      pure ⟨prev.1, by have := prev.2; rw [pow_succ']; omega⟩
    else
      pure ⟨prev.1 + 2 ^ k, by have := prev.2; rw [pow_succ']; omega⟩

private lemma ramSteps_rOrthantIndexAux_le {d : ℕ} (q : Point d) :
    ∀ (k : ℕ) (hk : k ≤ d), ramSteps (rOrthantIndexAux q k hk) ≤ k
  | 0, _ => by simp [rOrthantIndexAux]
  | k + 1, hk => by
      simp only [rOrthantIndexAux, ramSteps_bind, ramSteps_rLe]
      have h1 := ramSteps_rOrthantIndexAux_le q k (Nat.le_of_succ_le hk)
      split_ifs <;> simp only [ramSteps_pure, add_zero] <;> omega

private lemma ramEval_rOrthantIndexAux_testBit {d : ℕ} (q : Point d) :
    ∀ (k : ℕ) (hk : k ≤ d) (j : Fin d), j.1 < k →
      ((ramEval (rOrthantIndexAux q k hk)).1.testBit j.1 = true ↔ q j < 0)
  | 0, _, _, hj => by omega
  | k + 1, hk, j, hj => by
      simp only [rOrthantIndexAux, ramEval_bind]
      set prev := ramEval (rOrthantIndexAux q k (Nat.le_of_succ_le hk))
      by_cases hjk : j.1 < k
      · have ih := ramEval_rOrthantIndexAux_testBit q k (Nat.le_of_succ_le hk) j hjk
        split_ifs with hnn
        · simp only [ramEval_pure]; exact ih
        · simp only [ramEval_pure]
          set p : ℕ := prev.1
          have hbit : (p + 2 ^ k).testBit j.1 = p.testBit j.1 := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hpow : 2 ^ k = 2 ^ j.1 * 2 ^ (k - j.1) := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hjk)]
            have h2dvd : 2 ∣ 2 ^ (k - j.1) := dvd_pow_self 2 (by omega)
            obtain ⟨t, ht⟩ := h2dvd
            rw [hpow, ht, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
          rw [hbit]; exact ih
      · have heq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        subst heq
        have hlt_prev : prev.1 < 2 ^ k := prev.2
        have hdiv0 : prev.1 / 2 ^ k = 0 := Nat.div_eq_of_lt hlt_prev
        split_ifs with hnn
        · simp only [ramEval_pure]
          have hq_nn : 0 ≤ q ⟨k, hk⟩ := (ramEval_rLe_eq_true _ _).mp hnn
          rw [Nat.testBit_eq_decide_div_mod_eq, hdiv0]
          simp [not_lt.mpr hq_nn]
        · simp only [ramEval_pure]
          have hq_neg : q ⟨k, hk⟩ < 0 := (ramEval_rLe_eq_false _ _).mp (Bool.eq_false_iff.mpr hnn)
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (by positivity), hdiv0]
          simp [hq_neg]

/-- Compute the orthant index `idx : Fin (2 ^ d)` of `q : Point d` in `≤ d` real-RAM steps. -/
private def rOrthantIndex {d : ℕ} (q : Point d) : RealRAM (Fin (2 ^ d)) := do
  let res ← rOrthantIndexAux q d le_rfl
  pure ⟨res.1, res.2⟩

private lemma ramEval_rOrthantIndex_sign {d : ℕ} (q : Point d) (j : Fin d) :
    orthantSign (ramEval (rOrthantIndex q)) j * |q j| = q j := by
  unfold orthantSign rOrthantIndex
  simp only [ramEval_bind, ramEval_pure]
  have hbit := ramEval_rOrthantIndexAux_testBit q d le_rfl j j.2
  by_cases hneg : q j < 0
  · simp only [hbit.mpr hneg, ↓reduceIte, abs_of_neg hneg]; ring
  · have hf : (ramEval (rOrthantIndexAux q d le_rfl)).1.testBit j.1 = false := by
      cases hb : (ramEval (rOrthantIndexAux q d le_rfl)).1.testBit j.1
      · rfl
      · exact absurd (hbit.mp hb) hneg
    simp only [hf, Bool.false_eq_true, ↓reduceIte, abs_of_nonneg (not_lt.mp hneg)]; ring

/-- Homogenize `h : HyperplaneRep d` onto the standard simplex `Δ_d` for orthant `idx`. -/
private def rHomogenize {d : ℕ} (idx : Fin (2 ^ d)) (h : HyperplaneRep d) :
    RealRAM (AffineFunc d) := do
  let norm ← rTabulate d (fun j => do
    let prod ← rMul (h.normal j) (orthantSign idx j)
    rAdd prod h.offset)
  pure ⟨WithLp.toLp 2 norm, h.offset⟩

private lemma ramSteps_rHomogenize {d : ℕ} (idx : Fin (2 ^ d)) (h : HyperplaneRep d) :
    ramSteps (rHomogenize idx h) = 2 * d := by
  simp only [rHomogenize, ramSteps_bind, ramSteps_rTabulate, ramSteps_rMul, ramSteps_rAdd,
    ramSteps_pure, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Preprocessed `2^d`-orthant HDD point-location data structure. -/
public structure HddDataStructure (d : ℕ) : Type where
  /-- Point-location cutting tree for each of the `2^d` orthants of `ℝ^d`. -/
  trees : Fin (2 ^ d) → PLTree d

/-- Preprocess a finite point set `P` in `ℝ^d` (`1 ≤ d`) for logarithmic-time HDD queries
(Theorem `\label{thm:HDDAlg}`, `main.tex:316-318`). -/
public noncomputable def rPreprocessHdd {d : ℕ} (hd : 1 ≤ d) (P : List (Point d)) :
    RealRAM (HddDataStructure d) := do
  let H ← rHyperplanesOfList hd P
  let trees ← rTabulate (2 ^ d) (fun idx => do
    let H_hom ← rMap (rHomogenize idx) H
    rPreprocessSimplex d ⟨0, 0⟩ H_hom)
  pure ⟨trees⟩

/-- Query `D_P(q)` using `ds : HddDataStructure d` in `O_d(d log n)` real-RAM operations. -/
public def rQueryHdd {d : ℕ} (ds : HddDataStructure d) (q : Point d) : RealRAM ℝ := do
  let idx ← rOrthantIndex q
  let absQ ← rTabulate d (fun j => rAbs (q j))
  let sumAbs ← rFinSum d absQ
  let s ← rAdd 1 sumAbs
  let yFun ← rTabulate d (fun j => rDiv (absQ j) s)
  let y : Point d := WithLp.toLp 2 yFun
  let val ← rQueryTree (ds.trees idx) y
  rMul s val

/-- Explicit dimension-dependent preprocessing constant for Theorem `\label{thm:HDDAlg}`. -/
public def hddPreprocConst (d : ℕ) : ℕ :=
  (d * (2 * d * d + 7 * d + 8) + 5) + 2 ^ d * (2 * d + preprocSimplexConst d)

/-- Explicit dimension-dependent query constant for Theorem `\label{thm:HDDAlg}`. -/
public def hddQueryConst (d : ℕ) : ℕ :=
  6 * d + 3 + 2 * queryLevelConst d

/-- **Theorem `\label{thm:HDDAlg}` (Exact Correctness)**: for every finite point set `P` in
general position in `ℝ^d` (`1 ≤ d`) and every query point `q : Point d`, `rQueryHdd` returns the
exact hyperplane distance depth `hdd P.toFinset q`. -/
public theorem ramEval_rQueryHdd_eq_hdd {d : ℕ} (hd : 1 ≤ d) {P : List (Point d)}
    (hnd : P.Nodup) (hgp : InGeneralPosition (d := d) (by classical exact P.toFinset))
    (q : Point d) :
    ramEval (rQueryHdd (ramEval (rPreprocessHdd hd P)) q) =
      hdd (d := d) (by classical exact P.toFinset) q := by
  classical
  have hspec := ramEval_rHyperplanesOfList_spec hd hnd hgp
  set H := ramEval (rHyperplanesOfList hd P)
  set idx := ramEval (rOrthantIndex q)
  set s : ℝ := 1 + ∑ j : Fin d, |q j|
  have hs_ge1 : 1 ≤ s := by
    have : 0 ≤ ∑ j : Fin d, |q j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  set y : Point d := WithLp.toLp 2 (fun j => |q j| / s)
  have hy_std : inStdSimplex y := by
    rw [inStdSimplex_coords_iff]
    refine ⟨fun j => div_nonneg (abs_nonneg _) (le_of_lt hs_pos), ?_⟩
    have hsum : ∑ j : Fin d, |q j| / s = (∑ j : Fin d, |q j|) / s := (Finset.sum_div _ _ _).symm
    change ∑ j : Fin d, |q j| / s ≤ 1
    rw [hsum, div_le_one hs_pos]
    dsimp [s]; linarith
  set H_hom := H.map (fun h => ramEval (rHomogenize idx h))
  have hhom_eval : ∀ h : HyperplaneRep d,
      s * |(ramEval (rHomogenize idx h)).eval y| = |h.signedDist q| := by
    intro h
    have h1 : (ramEval (rHomogenize idx h)).eval y = h.signedDist q / s := by
      simp only [rHomogenize, ramEval_bind, ramEval_pure, ramEval_rTabulate, ramEval_rMul,
        ramEval_rAdd, AffineFunc.eval_eq, HyperplaneRep.signedDist_eq, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, y]
      have hsum1 : ∑ i : Fin d, |q i| / s * (h.normal i * orthantSign idx i + h.offset) =
          (∑ i : Fin d, q i * h.normal i) / s + h.offset * ((∑ i : Fin d, |q i|) / s) := by
        rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        have hsign := ramEval_rOrthantIndex_sign q i
        have hrew : |q i| / s * (h.normal i * orthantSign idx i + h.offset) =
            (orthantSign idx i * |q i|) * h.normal i / s + h.offset * (|q i| / s) := by ring
        rw [hrew, hsign]
      rw [hsum1]
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hs_def : ∑ i : Fin d, |q i| = s - 1 := by dsimp [s]; ring
      rw [hs_def]
      field_simp [hs_ne]
      ring
    rw [h1, abs_div, abs_of_pos hs_pos, mul_div_cancel₀ _ (ne_of_gt hs_pos)]
  have htree := (ramEval_and_steps_rQueryTree_preprocessSimplex d H_hom ⟨0, 0⟩ y hy_std).1
  simp only [rPreprocessHdd, rQueryHdd, ramEval_bind, ramEval_pure, ramEval_rTabulate,
    ramEval_rAbs, ramEval_rFinSum, ramEval_rAdd, ramEval_rDiv, ramEval_rMul, ramEval_rMap]
  change s * ramEval (rQueryTree (ramEval (rPreprocessSimplex d ⟨0, 0⟩ H_hom)) y) = _
  rw [htree, hspec.2.2.2 q]
  have hzero : (AffineFunc.mk (0 : Point d) 0).eval y = 0 := by simp [AffineFunc.eval_eq]
  rw [hzero, zero_add]
  have hsum_mul : ∀ ls : List (HyperplaneRep d),
      s * ((ls.map (fun h => ramEval (rHomogenize idx h))).map (fun g => |g.eval y|)).sum =
      (ls.map (fun h => |h.signedDist q|)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons h rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [hhom_eval h, ih]
  exact hsum_mul H

/-- **Theorem `\label{thm:HDDAlg}` (Preprocessing Time)**: preprocessing runs in
`O_d(n^{2 d^2 + 2 d})` real-RAM operations. -/
public theorem ramSteps_rPreprocessHdd_le {d : ℕ} (hd : 1 ≤ d) {P : List (Point d)}
    (hn : 1 ≤ P.length) (hnd : P.Nodup)
    (hgp : InGeneralPosition (d := d) (by classical exact P.toFinset)) :
    ramSteps (rPreprocessHdd hd P) ≤ hddPreprocConst d * P.length ^ (2 * d ^ 2 + 2 * d) := by
  have hspec := ramEval_rHyperplanesOfList_spec hd hnd hgp
  set H := ramEval (rHyperplanesOfList hd P)
  have hH_len : H.length = P.length.choose d := hspec.1
  have hch_le : P.length.choose d ≤ P.length ^ d := Nat.choose_le_pow P.length d
  have hH_pow : H.length ≤ P.length ^ d := by omega
  have hH_pow_big : H.length ^ (2 * d + 1) ≤ P.length ^ (2 * d ^ 2 + 2 * d) := by
    calc
      H.length ^ (2 * d + 1) ≤ (P.length ^ d) ^ (2 * d + 1) := Nat.pow_le_pow_left hH_pow _
      _ = P.length ^ (d * (2 * d + 1)) := (pow_mul _ _ _).symm
      _ ≤ P.length ^ (2 * d ^ 2 + 2 * d) := by
            apply Nat.pow_le_pow_right hn
            have : d * (2 * d + 1) = 2 * d ^ 2 + d := by ring
            omega
  have hH_le_big : H.length ≤ P.length ^ (2 * d ^ 2 + 2 * d) :=
    le_trans (Nat.le_self_pow (by omega) H.length) hH_pow_big
  simp only [rPreprocessHdd, ramSteps_bind, ramSteps_pure, add_zero]
  have h1 : ramSteps (rHyperplanesOfList hd P) ≤
      (d * (2 * d * d + 7 * d + 8) + 5) * P.length ^ (2 * d ^ 2 + 2 * d) := by
    calc
      ramSteps (rHyperplanesOfList hd P)
          ≤ P.length.choose d * (d * (2 * d * d + 7 * d + 8) + 5) :=
            ramSteps_rHyperplanesOfList_le hd P
      _ = (d * (2 * d * d + 7 * d + 8) + 5) * H.length := by rw [hH_len, mul_comm]
      _ ≤ (d * (2 * d * d + 7 * d + 8) + 5) * P.length ^ (2 * d ^ 2 + 2 * d) :=
            Nat.mul_le_mul_left _ hH_le_big
  have h2 : ramSteps (rTabulate (2 ^ d) (fun idx => do
      let H_hom ← rMap (rHomogenize idx) H
      rPreprocessSimplex d ⟨0, 0⟩ H_hom)) ≤
      2 ^ d * ((2 * d + preprocSimplexConst d) * P.length ^ (2 * d ^ 2 + 2 * d)) := by
    apply ramSteps_rTabulate_le
    intro idx
    simp only [ramSteps_bind]
    have hm : ramSteps (rMap (rHomogenize idx) H) ≤ H.length * (2 * d) :=
      ramSteps_rMap_le (fun h => by rw [ramSteps_rHomogenize]) H
    have hlen_hom : (ramEval (rMap (rHomogenize idx) H)).length = H.length := by
      rw [ramEval_rMap, List.length_map]
    have hp := ramSteps_rPreprocessSimplex_le d (ramEval (rMap (rHomogenize idx) H)) ⟨0, 0⟩
    rw [hlen_hom] at hp
    have hm' : ramSteps (rMap (rHomogenize idx) H) ≤ 2 * d * P.length ^ (2 * d ^ 2 + 2 * d) := by
      calc
        _ ≤ 2 * d * H.length := by rw [mul_comm]; exact hm
        _ ≤ 2 * d * P.length ^ (2 * d ^ 2 + 2 * d) := Nat.mul_le_mul_left _ hH_le_big
    have hp' : ramSteps (rPreprocessSimplex d ⟨0, 0⟩ (ramEval (rMap (rHomogenize idx) H))) ≤
        preprocSimplexConst d * P.length ^ (2 * d ^ 2 + 2 * d) :=
      le_trans hp (Nat.mul_le_mul_left _ hH_pow_big)
    have hadd : 2 * d * P.length ^ (2 * d ^ 2 + 2 * d) +
        preprocSimplexConst d * P.length ^ (2 * d ^ 2 + 2 * d) =
        (2 * d + preprocSimplexConst d) * P.length ^ (2 * d ^ 2 + 2 * d) := by ring
    omega
  have hexp : hddPreprocConst d * P.length ^ (2 * d ^ 2 + 2 * d) =
      (d * (2 * d * d + 7 * d + 8) + 5) * P.length ^ (2 * d ^ 2 + 2 * d) +
      2 ^ d * ((2 * d + preprocSimplexConst d) * P.length ^ (2 * d ^ 2 + 2 * d)) := by
    unfold hddPreprocConst; ring
  change ramSteps (rHyperplanesOfList hd P) +
      ramSteps (rTabulate (2 ^ d) (fun idx => do
        let H_hom ← rMap (rHomogenize idx) H
        rPreprocessSimplex d ⟨0, 0⟩ H_hom)) ≤ _
  omega

/-- **Theorem `\label{thm:HDDAlg}` (Query Time)**: every query runs in `O_d(d log n)` real-RAM
operations. -/
public theorem ramSteps_rQueryHdd_le {d : ℕ} (hd : 1 ≤ d) {P : List (Point d)}
    (hnd : P.Nodup) (hgp : InGeneralPosition (d := d) (by classical exact P.toFinset))
    (q : Point d) :
    ramSteps (rQueryHdd (ramEval (rPreprocessHdd hd P)) q) ≤
      hddQueryConst d * (d * Nat.clog 2 P.length + 1) := by
  have hspec := ramEval_rHyperplanesOfList_spec hd hnd hgp
  set H := ramEval (rHyperplanesOfList hd P)
  have hH_len : H.length = P.length.choose d := hspec.1
  have hch_le : P.length.choose d ≤ P.length ^ d := Nat.choose_le_pow P.length d
  set idx := ramEval (rOrthantIndex q)
  set s : ℝ := 1 + ∑ j : Fin d, |q j|
  have hs_pos : 0 < s := by
    have : 0 ≤ ∑ j : Fin d, |q j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp [s]; linarith
  set y : Point d := WithLp.toLp 2 (fun j => |q j| / s)
  have hy_std : inStdSimplex y := by
    rw [inStdSimplex_coords_iff]
    refine ⟨fun j => div_nonneg (abs_nonneg _) (le_of_lt hs_pos), ?_⟩
    have hsum : ∑ j : Fin d, |q j| / s = (∑ j : Fin d, |q j|) / s := (Finset.sum_div _ _ _).symm
    change ∑ j : Fin d, |q j| / s ≤ 1
    rw [hsum, div_le_one hs_pos]
    dsimp [s]; linarith
  set H_hom := H.map (fun h => ramEval (rHomogenize idx h))
  have hclog_H : Nat.clog 2 (H.length + 1) + 1 ≤ 2 * (d * Nat.clog 2 P.length + 1) := by
    have hpow : H.length + 1 ≤ 2 ^ (d * Nat.clog 2 P.length + 1) := by
      have h1 : P.length ≤ 2 ^ Nat.clog 2 P.length :=
        Nat.le_pow_clog (b := 2) (by norm_num) P.length
      have h2 : P.length ^ d ≤ 2 ^ (d * Nat.clog 2 P.length) := by
        calc
          P.length ^ d ≤ (2 ^ Nat.clog 2 P.length) ^ d := Nat.pow_le_pow_left h1 d
          _ = 2 ^ (d * Nat.clog 2 P.length) := by rw [← pow_mul, mul_comm]
      have hpos : 1 ≤ 2 ^ (d * Nat.clog 2 P.length) := Nat.one_le_pow _ _ (by norm_num)
      have h2x : 2 ^ (d * Nat.clog 2 P.length + 1) = 2 * 2 ^ (d * Nat.clog 2 P.length) := by
        rw [pow_succ']
      omega
    have hcl := Nat.clog_le_of_le_pow hpow
    omega
  have hq_steps : ramSteps (rQueryTree (ramEval (rPreprocessSimplex d ⟨0, 0⟩ H_hom)) y) ≤
      2 * queryLevelConst d * (d * Nat.clog 2 P.length + 1) := by
    have h1 := (ramEval_and_steps_rQueryTree_preprocessSimplex d H_hom ⟨0, 0⟩ y hy_std).2
    have hlen : H_hom.length = H.length := by simp [H_hom]
    rw [hlen] at h1
    calc
      _ ≤ queryLevelConst d * (Nat.clog 2 (H.length + 1) + 1) := h1
      _ ≤ queryLevelConst d * (2 * (d * Nat.clog 2 P.length + 1)) := Nat.mul_le_mul_left _ hclog_H
      _ = 2 * queryLevelConst d * (d * Nat.clog 2 P.length + 1) := by ring
  simp only [rPreprocessHdd, rQueryHdd, ramSteps_bind, ramSteps_rFinSum, ramSteps_rAdd,
    ramSteps_rMul, ramEval_bind, ramEval_pure, ramEval_rTabulate, ramEval_rAbs, ramEval_rFinSum,
    ramEval_rAdd, ramEval_rDiv, ramEval_rMap]
  have hidx_st : ramSteps (rOrthantIndex q) ≤ d := by
    simp only [rOrthantIndex, ramSteps_bind, ramSteps_pure, add_zero]
    exact ramSteps_rOrthantIndexAux_le q d le_rfl
  have habs_st : ramSteps (rTabulate d (fun j => rAbs (q j))) ≤ d * 2 :=
    ramSteps_rTabulate_le (fun j => ramSteps_rAbs_le (q j))
  have hdiv_st : ramSteps (rTabulate d (fun j => rDiv |q j| s)) ≤ d * 1 :=
    ramSteps_rTabulate_le (fun j => by simp [ramSteps_rDiv])
  have hbase_le : 6 * d + 3 ≤ (6 * d + 3) * (d * Nat.clog 2 P.length + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hexp : hddQueryConst d * (d * Nat.clog 2 P.length + 1) =
      (6 * d + 3) * (d * Nat.clog 2 P.length + 1) +
      2 * queryLevelConst d * (d * Nat.clog 2 P.length + 1) := by
    unfold hddQueryConst; ring
  change ramSteps (rOrthantIndex q) +
      (ramSteps (rTabulate d (fun j => rAbs (q j))) +
        (d + (1 + (ramSteps (rTabulate d (fun j => rDiv |q j| s)) +
          (ramSteps (rQueryTree (ramEval (rPreprocessSimplex d ⟨0, 0⟩ H_hom)) y) + 1))))) ≤ _
  omega

/-- **Theorem `\label{thm:HDDAlg}` (`main.tex:316-318`)**: any set `P` of `n ≥ 1` points in general
position in `ℝ^d` (`1 ≤ d`) can be preprocessed in `O_d(n^{2 d^2 + 2 d})` real-RAM operations so
that any query point `q ∈ ℝ^d` has its exact hyperplane distance depth `D_P(q)` computed in
`O_d(d log n)` real-RAM operations. -/
public theorem hdd_query_algorithm {d : ℕ} (hd : 1 ≤ d) {P : List (Point d)}
    (hn : 1 ≤ P.length) (hnd : P.Nodup)
    (hgp : InGeneralPosition (d := d) (by classical exact P.toFinset)) :
    ramSteps (rPreprocessHdd hd P) ≤ hddPreprocConst d * P.length ^ (2 * d ^ 2 + 2 * d) ∧
    ∀ q : Point d,
      ramEval (rQueryHdd (ramEval (rPreprocessHdd hd P)) q) =
        hdd (d := d) (by classical exact P.toFinset) q ∧
      ramSteps (rQueryHdd (ramEval (rPreprocessHdd hd P)) q) ≤
        hddQueryConst d * (d * Nat.clog 2 P.length + 1) :=
  ⟨ramSteps_rPreprocessHdd_le hd hn hnd hgp,
   fun q => ⟨ramEval_rQueryHdd_eq_hdd hd hnd hgp q, ramSteps_rQueryHdd_le hd hnd hgp q⟩⟩

end Papers.arxiv_2411_06114
