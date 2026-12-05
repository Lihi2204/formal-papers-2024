module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.Defs
public import Papers.arxiv_2404_00078.OrigamiEquidistribution
public import Papers.arxiv_2404_00078.UnitTorusBarrier
public import Papers.arxiv_2404_00078.SmallAttractor
public import PaperLib.Dynamics.Circle.ConvergentError
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extension of the Modified Veech Model: Weak Area Theorem (`n`-Square Torus)

This module formalizes the `n`-square torus cyclic-barrier model, horizontal rescaling onto the
unit torus `[0, 1)²` (`UnitTorusBarrier`), and the Weak Area Theorem (`Theorem 2`) from Section 3
of `arXiv:2404.00078` (J. Beck, W. W. L. Chen, Y. Yang, *Irreversible and dissipative systems*):

- **Horizontal `n`-square torus and cyclic `(n - 1)`-barrier synchronization**
  (`nSquareTorusRegion`, `isConnected_nSquareTorusRegion`, `card_squares_nSquareTorusRegion`,
  `cyclicBarrierEdgeTarget`, `cyclicBarrierEdgeMap`, `cyclicBarrierFlow`,
  `cyclicBarrierEdgeMap_sync_of_mem`, `cyclicBarrierFlow_eventually_sync`).
- **Single-barrier `n`-square torus and horizontal rescaling** (`singleBarrierNSquareSystem`,
  `rescaleToUnit`, `unitTorusOfNSquare`, `rescaleToUnit_flowWithHoriz`,
  `phaseMeasure_recurrentSet_singleBarrierNSquare_le`): exact conjugacy between
  `singleBarrierNSquareSystem n d` at slope `α / n` and `unitTorusOfNSquare n d` at slope `α`.
- **Weak Area Theorem (`Theorem 2`)** (`unbounded_cfPartQuotNat_of_not_hasBoundedPartialQuotients`,
  `unbounded_cfPartQuotNat_liouvilleNumber_ten`, `thmIDS_2`): using `liouvilleNumber 10`
  (unbounded partial quotients via `Real.not_hasBoundedPartialQuotients_liouvilleNumber`) and
  `exists_smallAttractor_rationalBarrier`, for every `ε > 0`, there exist an irrational slope
  `α > 0`, `n ≥ 1`, and a modified `n`-square torus
  `P : DissipativeSystem (nSquareTorusRegion n).squares` with
  `P.origami = (nSquareTorusRegion n).toOrigami` and
  `(P.phaseMeasure (P.recurrentSet α)).toReal / n < ε`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter PaperLib
open scoped ENNReal Topology

section NSquareTorusAndCyclicBarriers

/-- Horizontal `n`-square torus region `{(0, 0), (1, 0), ..., (n - 1, 0)}` with no interior walls.
-/
@[expose]
def nSquareTorusRegion (n : ℕ) : Dynamics.PolysquareRegion where
  squares := (Finset.range n).image (fun i : ℕ ↦ ((i : ℤ), (0 : ℤ)))
  horizWalls := ∅
  vertWalls := ∅

lemma nSquareTorusRegion_def (n : ℕ) :
    nSquareTorusRegion n =
      ⟨(Finset.range n).image (fun i : ℕ ↦ ((i : ℤ), (0 : ℤ))), ∅, ∅⟩ := rfl

@[simp]
lemma nSquareTorusRegion_squares (n : ℕ) :
    (nSquareTorusRegion n).squares = (Finset.range n).image (fun i : ℕ ↦ ((i : ℤ), (0 : ℤ))) :=
  rfl

@[simp]
lemma nSquareTorusRegion_horizWalls (n : ℕ) : (nSquareTorusRegion n).horizWalls = ∅ := rfl

@[simp]
lemma nSquareTorusRegion_vertWalls (n : ℕ) : (nSquareTorusRegion n).vertWalls = ∅ := rfl

lemma mem_squares_nSquareTorusRegion_iff {n : ℕ} {c : ℤ × ℤ} :
    c ∈ (nSquareTorusRegion n).squares ↔ 0 ≤ c.1 ∧ c.1 < (n : ℤ) ∧ c.2 = 0 := by
  simp only [nSquareTorusRegion_squares, Finset.mem_image, Finset.mem_range, Prod.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨by omega, by omega, h2.symm⟩
  · rintro ⟨h0, hn, h2⟩
    exact ⟨c.1.toNat, by omega, by omega, h2.symm⟩

/-- The `n`-square torus region has `n` atomic squares. -/
theorem card_squares_nSquareTorusRegion (n : ℕ) : (nSquareTorusRegion n).squares.card = n := by
  rw [nSquareTorusRegion_squares, Finset.card_image_of_injective]
  · exact Finset.card_range n
  · intro i j h
    exact Int.ofNat.inj (congrArg Prod.fst h)

private lemma reflTransGen_nSquare_of_lt {n : ℕ} :
    ∀ k < n, Relation.ReflTransGen (nSquareTorusRegion n).CanStep (0, 0) ((k : ℤ), 0)
  | 0, _ => Relation.ReflTransGen.refl
  | k + 1, hk => by
    refine Relation.ReflTransGen.tail (reflTransGen_nSquare_of_lt k (by omega)) ?_
    rw [Dynamics.PolysquareRegion.canStep_iff]
    refine Or.inl ⟨?_, by ext <;> simp⟩
    rw [Dynamics.PolysquareRegion.canStepHoriz_iff]
    exact ⟨mem_squares_nSquareTorusRegion_iff.mpr ⟨by omega, by omega, rfl⟩,
      mem_squares_nSquareTorusRegion_iff.mpr ⟨by omega, by dsimp only; omega, rfl⟩,
      by simp⟩

/-- For `1 ≤ n`, `nSquareTorusRegion n` is connected. -/
theorem isConnected_nSquareTorusRegion {n : ℕ} (hn : 1 ≤ n) :
    (nSquareTorusRegion n).IsConnected := by
  refine Dynamics.PolysquareRegion.isConnected_of_star (c₀ := (0, 0))
    (mem_squares_nSquareTorusRegion_iff.mpr ⟨le_rfl, by omega, rfl⟩) fun c hc ↦ ?_
  obtain ⟨h0, hlt, h2⟩ := mem_squares_nSquareTorusRegion_iff.mp hc
  have hceq : c = ((c.1.toNat : ℤ), 0) := Prod.ext (by omega) h2
  rw [hceq]
  exact reflTransGen_nSquare_of_lt c.1.toNat (by omega)

/-- The `i`-th atomic square `(i, 0)` of `nSquareTorusRegion n` for `i < n`. -/
@[expose]
def nSquareCell (n i : ℕ) (hi : i < n) : (nSquareTorusRegion n).squares :=
  ⟨((i : ℤ), 0), mem_squares_nSquareTorusRegion_iff.mpr ⟨by omega, by omega, rfl⟩⟩

lemma nSquareCell_def (n i : ℕ) (hi : i < n) :
    nSquareCell n i hi =
      ⟨((i : ℤ), 0), mem_squares_nSquareTorusRegion_iff.mpr ⟨by omega, by omega, rfl⟩⟩ := rfl

@[simp]
lemma coe_nSquareCell (n i : ℕ) (hi : i < n) :
    (nSquareCell n i hi : ℤ × ℤ) = ((i : ℤ), 0) := rfl

/-- Leftmost atomic square `(0, 0)` of `nSquareTorusRegion n` for `1 ≤ n`. -/
@[expose]
def nSquareZero (n : ℕ) (hn : 1 ≤ n) : (nSquareTorusRegion n).squares :=
  nSquareCell n 0 hn

lemma nSquareZero_def (n : ℕ) (hn : 1 ≤ n) : nSquareZero n hn = nSquareCell n 0 hn := rfl

private lemma nSquare_eq_cell {n : ℕ} (c : (nSquareTorusRegion n).squares) :
    ∃ (i : ℕ) (hi : i < n), c = nSquareCell n i hi := by
  obtain ⟨h0, hlt, h2⟩ := mem_squares_nSquareTorusRegion_iff.mp c.2
  refine ⟨c.1.1.toNat, by omega, Subtype.ext (Prod.ext ?_ h2)⟩
  dsimp only [coe_nSquareCell]
  omega

lemma canStepHoriz_nSquareCell {n i : ℕ} (hi : i + 1 < n) :
    (nSquareTorusRegion n).CanStepHoriz (nSquareCell n i (by omega)).1 := by
  rw [Dynamics.PolysquareRegion.canStepHoriz_iff]
  refine ⟨(nSquareCell n i (by omega)).2, ?_, by simp⟩
  rw [coe_nSquareCell]
  exact mem_squares_nSquareTorusRegion_iff.mpr ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩

/-- Horizontal gluing `σa` steps from `nSquareCell n i` to `nSquareCell n (i + 1)` when
`i + 1 < n`. -/
lemma nSquareTorusRegion_toOrigami_σa_of_lt {n i : ℕ} (hi : i + 1 < n) :
    (nSquareTorusRegion n).toOrigami.σa (nSquareCell n i (by omega)) =
      nSquareCell n (i + 1) hi := by
  have hstep := canStepHoriz_nSquareCell hi
  rw [Dynamics.PolysquareRegion.toOrigami_σa_apply_of_canStepHoriz
    (nSquareCell n i (by omega)) hstep]
  ext <;> simp

/-- Horizontal gluing `σa` wraps `nSquareCell n (n - 1)` around to `nSquareZero n`. -/
lemma nSquareTorusRegion_toOrigami_σa_pred {n : ℕ} (hn : 1 ≤ n) :
    (nSquareTorusRegion n).toOrigami.σa (nSquareCell n (n - 1) (by omega)) =
      nSquareZero n hn := by
  obtain ⟨m, hm, heq⟩ :=
    nSquare_eq_cell ((nSquareTorusRegion n).toOrigami.σa (nSquareCell n (n - 1) (by omega)))
  by_cases hm0 : m = 0
  · subst hm0; exact heq
  · have hm_lt : (m - 1) + 1 < n := by omega
    have hprev := nSquareTorusRegion_toOrigami_σa_of_lt hm_lt
    have heq' : nSquareCell n ((m - 1) + 1) hm_lt = nSquareCell n m hm := by
      ext <;> simp [show m - 1 + 1 = m by omega]
    rw [heq', ← heq] at hprev
    have hinj := (nSquareTorusRegion n).toOrigami.σa.injective hprev
    have hfst : ((m - 1 : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) :=
      congrArg (fun s : (nSquareTorusRegion n).squares ↦ s.1.1) hinj
    omega

/-- Vertical gluing `σb` on `nSquareTorusRegion n` is the identity on every square. -/
lemma nSquareTorusRegion_toOrigami_σb {n : ℕ} (c : (nSquareTorusRegion n).squares) :
    (nSquareTorusRegion n).toOrigami.σb c = c := by
  have hc2 : c.1.2 = 0 := (mem_squares_nSquareTorusRegion_iff.mp c.2).2.2
  have hσ2 : ((nSquareTorusRegion n).toOrigami.σb c).1.2 = 0 :=
    (mem_squares_nSquareTorusRegion_iff.mp ((nSquareTorusRegion n).toOrigami.σb c).2).2.2
  apply Subtype.ext
  refine Prod.ext ?_ (hσ2.trans hc2.symm)
  let R' := (nSquareTorusRegion n).transpose
  let d : R'.squares := (nSquareTorusRegion n).transposeEquiv c
  change (if h : R'.CanStepHoriz d.1 then _ else _ : R'.squares).1.2 = c.1.1
  split_ifs <;> rfl

lemma nSquareTorusRegion_toOrigami_σb_eq_one (n : ℕ) :
    (nSquareTorusRegion n).toOrigami.σb = 1 := by
  ext c : 1
  exact nSquareTorusRegion_toOrigami_σb c

lemma pow_σa_nSquareZero {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) (hk : k < n), ((nSquareTorusRegion n).toOrigami.σa ^ k) (nSquareZero n hn) =
      nSquareCell n k hk
  | 0, _ => by rw [pow_zero, Equiv.Perm.one_apply, nSquareZero_def]
  | k + 1, hk => by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_σa_nSquareZero hn k (by omega),
      nSquareTorusRegion_toOrigami_σa_of_lt hk]

/-- Cyclic `(n - 1)`-barrier vertical-edge transition on `nSquareTorusRegion n` (Figure 11):
identical one-sided barriers `B` on the right edges of squares `0, ..., n - 2` all jump to the
left edge `A` of square `0`, while unblocked trajectories follow `σa`. -/
@[expose]
noncomputable def cyclicBarrierEdgeTarget (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (c : (nSquareTorusRegion n).squares) (y : ℝ) : (nSquareTorusRegion n).squares :=
  by classical
     exact if c.1.1 < (n : ℤ) - 1 ∧ y ∈ B then nSquareZero n hn
       else (nSquareTorusRegion n).toOrigami.σa c

lemma cyclicBarrierEdgeTarget_def (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ)
    (c : (nSquareTorusRegion n).squares) (y : ℝ) :
    cyclicBarrierEdgeTarget n hn B c y =
      by classical
         exact if c.1.1 < (n : ℤ) - 1 ∧ y ∈ B then nSquareZero n hn
           else (nSquareTorusRegion n).toOrigami.σa c := rfl

/-- Because square `n - 1` already wraps around to square `0` via `σa`, hitting height `y ∈ B`
synchronizes *every* square `c` to `nSquareZero n hn`. -/
theorem cyclicBarrierEdgeTarget_eq_zero_of_mem {n : ℕ} (hn : 1 ≤ n) {B : Set ℝ}
    (c : (nSquareTorusRegion n).squares) {y : ℝ} (hy : y ∈ B) :
    cyclicBarrierEdgeTarget n hn B c y = nSquareZero n hn := by
  classical
  rw [cyclicBarrierEdgeTarget_def]
  split_ifs with h
  · rfl
  · obtain ⟨m, hm, rfl⟩ := nSquare_eq_cell c
    have hmn : m = n - 1 := by simp only [coe_nSquareCell, hy, and_true, not_lt] at h; omega
    subst hmn
    exact nSquareTorusRegion_toOrigami_σa_pred hn

/-- Discretized left-edge map for the cyclic `(n - 1)`-barrier `n`-square torus (Figure 11). -/
@[expose]
noncomputable def cyclicBarrierEdgeMap (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ) :
    (nSquareTorusRegion n).squares × ℝ → (nSquareTorusRegion n).squares × ℝ :=
  edgeMapWith (nSquareTorusRegion n).toOrigami (cyclicBarrierEdgeTarget n hn B) α

lemma cyclicBarrierEdgeMap_def (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ) :
    cyclicBarrierEdgeMap n hn B α =
      edgeMapWith (nSquareTorusRegion n).toOrigami (cyclicBarrierEdgeTarget n hn B) α := rfl

/-- Continuous-time semiflow for the cyclic `(n - 1)`-barrier `n`-square torus (Figure 11). -/
@[expose]
noncomputable def cyclicBarrierFlow (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α t : ℝ) :
    (nSquareTorusRegion n).squares × ℝ × ℝ → (nSquareTorusRegion n).squares × ℝ × ℝ :=
  flowWithTime (nSquareTorusRegion n).toOrigami (cyclicBarrierEdgeTarget n hn B) α t

lemma cyclicBarrierFlow_def (n : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (α t : ℝ) :
    cyclicBarrierFlow n hn B α t =
      flowWithTime (nSquareTorusRegion n).toOrigami (cyclicBarrierEdgeTarget n hn B) α t := rfl

/-- Single-step synchronization of `cyclicBarrierEdgeMap` to square `0` whenever
`Int.fract (y + α) ∈ B`. -/
theorem cyclicBarrierEdgeMap_sync_of_mem {n : ℕ} (hn : 1 ≤ n) {B : Set ℝ} {α y : ℝ}
    (hy : Int.fract (y + α) ∈ B) (c : (nSquareTorusRegion n).squares) :
    cyclicBarrierEdgeMap n hn B α (c, y) = (nSquareZero n hn, Int.fract (y + α)) := by
  rw [cyclicBarrierEdgeMap_def, edgeMapWith_def, cyclicBarrierEdgeTarget_eq_zero_of_mem hn _ hy]

private lemma cyclicBarrierEdgeMap_iterate_snd {n : ℕ} (hn : 1 ≤ n) (B : Set ℝ) (α : ℝ)
    (k : ℕ) {c : (nSquareTorusRegion n).squares} {y : ℝ} (hy : y ∈ Ico 0 1) :
    ((cyclicBarrierEdgeMap n hn B α)^[k] (c, y)).2 = Int.fract (y + (k : ℝ) * α) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero, Int.fract_eq_self.mpr hy]
  | succ k ih =>
    rw [Function.iterate_succ_apply', cyclicBarrierEdgeMap_def, edgeMapWith_def]
    dsimp only
    rw [← cyclicBarrierEdgeMap_def, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    have h : Int.fract (y + (k : ℝ) * α) + α =
        y + (k : ℝ) * α + α + ((-⌊y + (k : ℝ) * α⌋ : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [h, Int.fract_add_intCast]

/-- Eventual synchronization on the cyclic `(n - 1)`-barrier `n`-square torus: for irrational
`α > 0` and any barrier `B ⊆ [0, 1)` with nonempty interior, every vertical fiber
`{(c, x, y) | c}` synchronizes onto square `0` at some time `t₀ ≥ 0` and moves identically
for all `t ≥ t₀`. -/
theorem cyclicBarrierFlow_eventually_sync {n : ℕ} (hn : 1 ≤ n) {B : Set ℝ}
    (hB_sub : B ⊆ Ico 0 1) (hB_int : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) {x y : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧
      (∀ c : (nSquareTorusRegion n).squares,
        (cyclicBarrierFlow n hn B α t₀ (c, x, y)).1 = nSquareZero n hn) ∧
      (∀ t : ℝ, t₀ ≤ t → ∀ c₁ c₂ : (nSquareTorusRegion n).squares,
        cyclicBarrierFlow n hn B α t (c₁, x, y) = cyclicBarrierFlow n hn B α t (c₂, x, y)) := by
  obtain ⟨y_b, hy_b⟩ := hB_int
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y_b hy_b
  have hy_b_Ioo : y_b ∈ Ioo 0 1 := (interior_mono hB_sub |>.trans (by rw [interior_Ico])) hy_b
  let u := max 0 (y_b - r / 2)
  let v := min 1 (y_b + r / 2)
  have huv : u < v := lt_min
    (max_lt (by norm_num) (by linarith [hy_b_Ioo.2]))
    (max_lt (by linarith [hy_b_Ioo.1]) (by linarith))
  have hIoo_B : Ioo u v ⊆ B := fun z ⟨hz1, hz2⟩ ↦ interior_subset (hball (by
    dsimp only [u, v] at hz1 hz2
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [min_le_right 1 (y_b + r / 2)],
      by linarith [le_max_right 0 (y_b - r / 2)]⟩))
  let y₁ := Int.fract (y + α * (1 - x))
  have hy₁ : y₁ ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨m, hm1, hhit⟩ := origamiEdgeMap_exists_iterate_mem Dynamics.Origami.trivial
    Dynamics.Origami.isConnected_trivial hα0 hα () () hy₁ (le_max_left _ _) huv (min_le_left _ _)
  have hhit_snd : ((origamiEdgeMap Dynamics.Origami.trivial α)^[m] ((), y₁)).2 =
      Int.fract (y₁ + (m : ℝ) * α) := by
    have htriv : ∀ k : ℕ, ((origamiEdgeMap Dynamics.Origami.trivial α)^[k] ((), y₁)).2 =
        Int.fract (y₁ + (k : ℝ) * α) := fun k ↦ by
      induction k with
      | zero =>
        rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero,
          Int.fract_eq_self.mpr hy₁]
      | succ k ih =>
        rw [Function.iterate_succ_apply', origamiEdgeMap_def]
        dsimp only
        rw [ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
        have h : Int.fract (y₁ + (k : ℝ) * α) + α =
            y₁ + (k : ℝ) * α + α + ((-⌊y₁ + (k : ℝ) * α⌋ : ℤ) : ℝ) := by
          rw [Int.fract]; push_cast; ring
        rw [h, Int.fract_add_intCast]
    exact htriv m
  have hmemB : Int.fract (y₁ + (m : ℝ) * α) ∈ B := hIoo_B (hhit_snd ▸ hhit.2)
  let h₀ : ℝ := (1 - x) + (m : ℝ)
  have hh₀ : 0 ≤ h₀ := by positivity [sub_nonneg.mpr hx.2.le]
  let sq := √(1 + α ^ 2)
  have hsq : 0 < sq := Real.sqrt_pos.mpr (by positivity)
  let t₀ := h₀ * sq
  have ht₀ : 0 ≤ t₀ := mul_nonneg hh₀ hsq.le
  have hdiv : t₀ / sq = h₀ := mul_div_cancel_right₀ h₀ hsq.ne'
  have hsync_pt : ∀ c : (nSquareTorusRegion n).squares,
      cyclicBarrierFlow n hn B α t₀ (c, x, y) =
        (nSquareZero n hn, 0, Int.fract (y₁ + (m : ℝ) * α)) := fun c ↦ by
    rw [cyclicBarrierFlow_def, flowWithTime_def, hdiv, flowWithHoriz_def]
    dsimp only
    have hge : ¬ (x + h₀ < 1) := by
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      dsimp only [h₀]; linarith
    have hx_add : x + h₀ = ((m + 1 : ℕ) : ℝ) := by dsimp only [h₀]; push_cast; ring
    split_ifs
    simp only [hx_add, Int.floor_natCast, Int.toNat_natCast, add_tsub_cancel_right,
      Int.fract_natCast, mul_zero, add_zero, nSquareTorusRegion_toOrigami_σb_eq_one,
      one_pow, Equiv.Perm.one_apply, ← cyclicBarrierEdgeMap_def]
    let startEdge : (nSquareTorusRegion n).squares × ℝ :=
      (cyclicBarrierEdgeTarget n hn B c y₁, y₁)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Function.iterate_succ_apply']
    have hsnd_m' := cyclicBarrierEdgeMap_iterate_snd hn B α m' (c := startEdge.1) hy₁
    have heq : Int.fract (((cyclicBarrierEdgeMap n hn B α)^[m'] startEdge).2 + α) =
        Int.fract (y₁ + ((m' + 1 : ℕ) : ℝ) * α) := by
      rw [hsnd_m', Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      have h : Int.fract (y₁ + (m' : ℝ) * α) + α =
          y₁ + (m' : ℝ) * α + α + ((-⌊y₁ + (m' : ℝ) * α⌋ : ℤ) : ℝ) := by
        rw [Int.fract]; push_cast; ring
      rw [h, Int.fract_add_intCast]
    have hstep_B : Int.fract (((cyclicBarrierEdgeMap n hn B α)^[m'] startEdge).2 + α) ∈ B := by
      rwa [heq]
    let q' := (cyclicBarrierEdgeMap n hn B α)^[m'] startEdge
    have hsync_q : cyclicBarrierEdgeMap n hn B α q' =
        (nSquareZero n hn, Int.fract (y₁ + ((m' + 1 : ℕ) : ℝ) * α)) := by
      rw [← Prod.eta q', cyclicBarrierEdgeMap_sync_of_mem hn hstep_B, heq]
    change ((cyclicBarrierEdgeMap n hn B α q').1, 0,
      Int.fract (cyclicBarrierEdgeMap n hn B α q').2) = _
    rw [hsync_q]
    simp [Int.fract_fract]
  refine ⟨t₀, ht₀, fun c ↦ by rw [hsync_pt c], fun t ht c₁ c₂ ↦ ?_⟩
  have hadd : t / sq = h₀ + (t - t₀) / sq := by
    rw [← hdiv, ← add_div, add_sub_cancel]
  rw [cyclicBarrierFlow_def, flowWithTime_def, flowWithTime_def, hadd,
    ← flowWithHoriz_add _ _ hα0.le hh₀ (div_nonneg (sub_nonneg.mpr ht) hsq.le) hx hy,
    ← flowWithHoriz_add _ _ hα0.le hh₀ (div_nonneg (sub_nonneg.mpr ht) hsq.le) hx hy]
  have hs1 := hsync_pt c₁
  have hs2 := hsync_pt c₂
  rw [cyclicBarrierFlow_def, flowWithTime_def, hdiv] at hs1 hs2
  rw [hs1, hs2]

/-- Single-barrier modified `n`-square torus (`2 ≤ n`, `1 ≤ d < n`) with barrier `B` on the right
vertical edge of square `d - 1` (planar `x = d`) and jump target `A` on the left vertical edge of
square `0` (planar `x = 0`). -/
@[expose]
noncomputable def singleBarrierNSquareSystem (n d : ℕ) (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    DissipativeSystem (nSquareTorusRegion n).squares where
  origami := (nSquareTorusRegion n).toOrigami
  connected := (isConnected_nSquareTorusRegion (by omega)).isConnected_toOrigami
  barrierSquare := nSquareCell n (d - 1) (by omega)
  jumpTargetSquare := nSquareZero n (by omega)
  sameHorizStreet := by
    rw [Dynamics.Origami.mem_horizStreet_iff]
    refine ⟨-(((d - 1 : ℕ) : ℤ)), ?_⟩
    rw [zpow_neg, zpow_natCast]
    exact Equiv.Perm.inv_eq_iff_eq.mpr
      (pow_σa_nSquareZero (by omega) (d - 1) (by omega)).symm
  distinctVertEdge := by
    intro h
    have hσ := nSquareTorusRegion_toOrigami_σa_of_lt (n := n) (i := d - 1) (by omega)
    have heq' : nSquareCell n ((d - 1) + 1) (by omega) = nSquareCell n d hdn := by
      ext <;> simp [show d - 1 + 1 = d by omega]
    rw [hσ, heq'] at h
    have hfst : (0 : ℤ) = (d : ℤ) :=
      congrArg (fun s : (nSquareTorusRegion n).squares ↦ s.1.1) h
    omega
  barrierSet := B
  barrierFiniteUnion := hB

@[simp]
lemma origami_singleBarrierNSquareSystem (n d : ℕ) (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    (singleBarrierNSquareSystem n d hn hd1 hdn B hB).origami =
      (nSquareTorusRegion n).toOrigami := rfl

@[simp]
lemma barrierSet_singleBarrierNSquareSystem (n d : ℕ) (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    (singleBarrierNSquareSystem n d hn hd1 hdn B hB).barrierSet = B := rfl

@[simp]
lemma openBarrierSet_singleBarrierNSquareSystem (n d : ℕ) (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    (singleBarrierNSquareSystem n d hn hd1 hdn B hB).openBarrierSet = interior B := rfl

end NSquareTorusAndCyclicBarriers

section SingleBarrierRescaling

/-- Horizontal rescaling `(c, x, y) ↦ ((c.1 + x) / n, y)` from `nSquareTorusRegion n` to `[0, 1)²`.
-/
@[expose]
noncomputable def rescaleToUnit (n : ℕ) (p : (nSquareTorusRegion n).squares × ℝ × ℝ) : ℝ × ℝ :=
  (((p.1.1.1 : ℝ) + p.2.1) / (n : ℝ), p.2.2)

lemma rescaleToUnit_def (n : ℕ) (p : (nSquareTorusRegion n).squares × ℝ × ℝ) :
    rescaleToUnit n p = (((p.1.1.1 : ℝ) + p.2.1) / (n : ℝ), p.2.2) := rfl

/-- Associated `UnitTorusBarrierSystem` at `x_B = d / n` corresponding to
`singleBarrierNSquareSystem n d`. -/
@[expose]
noncomputable def unitTorusOfNSquare (n d : ℕ) (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    (B : Set ℝ) (hB : IsFiniteIntervalUnion B) : UnitTorusBarrierSystem where
  barrierX := (d : ℝ) / (n : ℝ)
  barrierX_pos := div_pos (by exact_mod_cast hd1) (by exact_mod_cast (by omega : 0 < n))
  barrierX_lt_one := (div_lt_one (by exact_mod_cast (by omega : 0 < n))).mpr (by exact_mod_cast hdn)
  barrierSet := B
  barrierFiniteUnion := hB

lemma unitTorusOfNSquare_def (n d : ℕ) (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    unitTorusOfNSquare n d hn hd1 hdn B hB =
      ⟨(d : ℝ) / (n : ℝ), div_pos (by exact_mod_cast hd1) (by exact_mod_cast (by omega : 0 < n)),
        (div_lt_one (by exact_mod_cast (by omega : 0 < n))).mpr (by exact_mod_cast hdn),
        B, hB⟩ := rfl

@[simp]
lemma unitTorusOfNSquare_barrierX (n d : ℕ) (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    (unitTorusOfNSquare n d hn hd1 hdn B hB).barrierX = (d : ℝ) / (n : ℝ) := rfl

@[simp]
lemma unitTorusOfNSquare_barrierSet (n d : ℕ) (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    (unitTorusOfNSquare n d hn hd1 hdn B hB).barrierSet = B := rfl

private noncomputable def singleBarrierEdgeTarget (n d : ℕ) (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hdn : d < n) (B : Set ℝ) (c : (nSquareTorusRegion n).squares) (y : ℝ) :
    (nSquareTorusRegion n).squares :=
  by classical
     exact if c = nSquareCell n (d - 1) (by omega) ∧ y ∈ B then nSquareZero n (by omega)
       else (nSquareTorusRegion n).toOrigami.σa c

private lemma singleBarrier_origami_σb (n : ℕ) (k : ℕ) :
    (nSquareTorusRegion n).toOrigami.σb ^ k = 1 := by
  rw [nSquareTorusRegion_toOrigami_σb_eq_one, one_pow]

private lemma singleBarrier_cell_fst_eq {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) {i : ℕ}
    (hi : i < n) :
    (nSquareCell n i hi = nSquareCell n (d - 1) (by omega)) ↔ i = d - 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hfst : (i : ℤ) = ((d - 1 : ℕ) : ℤ) :=
      congrArg (fun s : (nSquareTorusRegion n).squares ↦ s.1.1) h
    omega
  · subst h; rfl

private lemma singleBarrier_edgeTarget_not {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    {B : Set ℝ} {i : ℕ} (hi : i + 1 < n) {y : ℝ} (h : ¬ (i = d - 1 ∧ y ∈ B)) :
    singleBarrierEdgeTarget n d hn hd1 hdn B (nSquareCell n i (by omega)) y =
      nSquareCell n (i + 1) hi := by
  classical
  dsimp only [singleBarrierEdgeTarget]
  rw [ite_eq_right (by rwa [singleBarrier_cell_fst_eq hd1 hdn (by omega)]),
    nSquareTorusRegion_toOrigami_σa_of_lt hi]

private lemma singleBarrier_edgeTarget_barrier {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    {B : Set ℝ} {y : ℝ} (hy : y ∈ B) :
    singleBarrierEdgeTarget n d hn hd1 hdn B (nSquareCell n (d - 1) (by omega)) y =
      nSquareZero n (by omega) := by
  classical
  dsimp only [singleBarrierEdgeTarget]
  exact ite_eq_left ⟨rfl, hy⟩

private lemma singleBarrier_edgeTarget_pred {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    (B : Set ℝ) (y : ℝ) :
    singleBarrierEdgeTarget n d hn hd1 hdn B (nSquareCell n (n - 1) (by omega)) y =
      nSquareZero n (by omega) := by
  classical
  dsimp only [singleBarrierEdgeTarget]
  rw [ite_eq_right (fun ⟨hc, _⟩ ↦ by
    have := (singleBarrier_cell_fst_eq hd1 hdn (by omega)).mp hc
    omega), nSquareTorusRegion_toOrigami_σa_pred (by omega)]

private lemma flowWithHoriz_singleBarrier_eq {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    {B : Set ℝ} (hB : IsFiniteIntervalUnion B) (α h : ℝ)
    (p : (nSquareTorusRegion n).squares × ℝ × ℝ) :
    flowWithHoriz (singleBarrierNSquareSystem n d hn hd1 hdn B hB).origami
      (singleBarrierNSquareSystem n d hn hd1 hdn B hB).edgeTarget α h p =
    flowWithHoriz (nSquareTorusRegion n).toOrigami
      (singleBarrierEdgeTarget n d hn hd1 hdn B) α h p := by
  have htarget : (singleBarrierNSquareSystem n d hn hd1 hdn B hB).edgeTarget =
      singleBarrierEdgeTarget n d hn hd1 hdn B := by
    funext c y
    by_cases h : c = nSquareCell n (d - 1) (by omega) ∧ y ∈ B <;>
      simp only [DissipativeSystem.edgeTarget_def, singleBarrierEdgeTarget,
        singleBarrierNSquareSystem, h, ↓reduceIte]
  rw [origami_singleBarrierNSquareSystem, htarget]

private lemma iterate_edgeMap_advance {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    (B : Set ℝ) (α : ℝ) :
    ∀ (i k : ℕ) (hik : i + k < n) {y : ℝ},
      (∀ j < k, i + j ≠ d - 1 ∨ Int.fract (y + ((j + 1 : ℕ) : ℝ) * α) ∉ B) →
      (edgeMapWith (nSquareTorusRegion n).toOrigami
        (singleBarrierEdgeTarget n d hn hd1 hdn B) α)^[k]
        (nSquareCell n i (by omega), Int.fract y) =
          (nSquareCell n (i + k) hik, Int.fract (y + (k : ℝ) * α))
  | i, 0, hik, y, _ => by
    rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul]
    exact Prod.ext (Subtype.ext (by simp [coe_nSquareCell])) (by simp)
  | i, k + 1, hik, y, havoid => by
    rw [Function.iterate_succ_apply',
      iterate_edgeMap_advance hn hd1 hdn B α i k (by omega) (fun j hj ↦ havoid j (by omega)),
      edgeMapWith_def]
    dsimp only
    rw [singleBarrier_origami_σb, Equiv.Perm.one_apply,
      UnitTorusBarrierSystem.fract_fract_add_local,
      show y + (k : ℝ) * α + α = y + ((k + 1 : ℕ) : ℝ) * α by push_cast; ring,
      singleBarrier_edgeTarget_not hn hd1 hdn (by omega : (i + k) + 1 < n) (fun ⟨h1, h2⟩ ↦
        (havoid k (Nat.lt_succ_self k)).elim (· h1) (· h2))]
    exact Prod.ext (Subtype.ext (by simp [Nat.add_assoc])) rfl

private lemma flowWithHoriz_singleBarrier_no_jump_lt {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hdn : d < n) (B : Set ℝ) {α h : ℝ} (hh : 0 ≤ h)
    {i : ℕ} (hi : i < n) {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (_hy : y ∈ Ico (0 : ℝ) 1)
    (hlt : (i : ℝ) + x + h < (n : ℝ))
    (havoid : (i : ℝ) + x + h < (d : ℝ) ∨ (d : ℝ) ≤ (i : ℝ) + x ∨
      Int.fract (y + (α / n) * ((d : ℝ) - ((i : ℝ) + x))) ∉ B) :
    rescaleToUnit n (flowWithHoriz (nSquareTorusRegion n).toOrigami
      (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n) h
      (nSquareCell n i hi, x, y)) =
      (((i : ℝ) + x + h) / (n : ℝ), Int.fract (y + (α / n) * h)) := by
  rw [flowWithHoriz_def]
  dsimp only
  split_ifs with hx1
  · rw [rescaleToUnit_def, singleBarrier_origami_σb, Equiv.Perm.one_apply, coe_nSquareCell]
    exact Prod.ext (by push_cast; ring) rfl
  · push Not at hx1
    have h0 : 0 ≤ ⌊x + h⌋ := Int.floor_nonneg.mpr (add_nonneg hx.1 hh)
    have hcast : ((⌊x + h⌋.toNat : ℕ) : ℝ) = (⌊x + h⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    have hfl_pos : 1 ≤ ⌊x + h⌋.toNat := by
      have : (1 : ℤ) ≤ ⌊x + h⌋ := Int.le_floor.mpr (by exact_mod_cast hx1)
      omega
    have hfl_lt : i + ⌊x + h⌋.toNat < n := by
      have hle : (⌊x + h⌋ : ℝ) ≤ x + h := Int.floor_le _
      exact_mod_cast (by push_cast; rw [hcast]; linarith :
        ((i + ⌊x + h⌋.toNat : ℕ) : ℝ) < (n : ℝ))
    have hstep_all : ∀ j < ⌊x + h⌋.toNat,
        i + j ≠ d - 1 ∨ Int.fract (y + (α / n) * (1 - x) + ((j : ℕ) : ℝ) * (α / n)) ∉ B := by
      intro j hj
      by_cases hjd : i + j = d - 1
      · right
        rcases havoid with hlt_d | hge_d | hnotB
        · exfalso
          have hle : (⌊x + h⌋ : ℝ) ≤ x + h := Int.floor_le _
          have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (⌊x + h⌋.toNat : ℝ) := by exact_mod_cast hj
          have hdi : (i : ℝ) + ((j + 1 : ℕ) : ℝ) = (d : ℝ) := by
            exact_mod_cast (by omega : i + (j + 1) = d)
          linarith
        · exfalso
          have : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ d)
          linarith [hx.2]
        · have h1 : (1 - x) + (j : ℝ) = (d : ℝ) - ((i : ℝ) + x) := by
            have : (i : ℝ) + 1 + (j : ℝ) = (d : ℝ) := by exact_mod_cast (by omega : i + 1 + j = d)
            linarith
          rw [show y + (α / n) * (1 - x) + ((j : ℕ) : ℝ) * (α / n) =
            y + (α / n) * ((1 - x) + (j : ℝ)) by ring, h1]
          exact hnotB
      · exact Or.inl hjd
    simp only [singleBarrier_origami_σb, Equiv.Perm.one_apply]
    rw [singleBarrier_edgeTarget_not hn hd1 hdn (by omega : i + 1 < n) (fun ⟨h1, h2⟩ ↦
        (hstep_all 0 hfl_pos).elim (· h1) (fun hnb ↦ hnb (by simpa using h2))),
      iterate_edgeMap_advance hn hd1 hdn B (α / n) (i + 1) (⌊x + h⌋.toNat - 1) (by omega)
        (fun j hj ↦ (hstep_all (j + 1) (by omega)).elim (fun hne ↦ Or.inl (by omega))
          (fun hnb ↦ Or.inr hnb)),
      rescaleToUnit_def, coe_nSquareCell]
    have hsub1 : ((⌊x + h⌋.toNat - 1 : ℕ) : ℝ) = (⌊x + h⌋ : ℝ) - 1 := by
      rw [Nat.cast_sub hfl_pos, Nat.cast_one, hcast]
    refine Prod.ext ?_ ?_
    · dsimp only
      have hid : i + 1 + (⌊x + h⌋.toNat - 1) = i + ⌊x + h⌋.toNat := by omega
      rw [hid]; push_cast; rw [hcast, Int.fract]; ring
    · dsimp only
      rw [UnitTorusBarrierSystem.fract_fract_add_local, hsub1]
      congr 1; rw [Int.fract]; ring

private lemma flowWithHoriz_singleBarrier_step_to_zero {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hdn : d < n) (B : Set ℝ) {α : ℝ} (hα : 0 ≤ α)
    {i m : ℕ} (hi : i < m) (hm1 : 1 ≤ m) (hmn : m ≤ n) {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    (havoid : ∀ j < m - 1 - i, i + j ≠ d - 1 ∨
      Int.fract (y + (α / n) * ((1 - x) + (j : ℝ))) ∉ B)
    (hlast : (m = d ∧ Int.fract (y + (α / n) * ((m : ℝ) - ((i : ℝ) + x))) ∈ B) ∨
      (m = n ∧ (d - 1 < i ∨ Int.fract (y + (α / n) * ((d : ℝ) - ((i : ℝ) + x))) ∉ B))) :
    flowWithHoriz (nSquareTorusRegion n).toOrigami
      (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n)
      ((m : ℝ) - ((i : ℝ) + x)) (nSquareCell n i (by omega), x, y) =
      (nSquareZero n (by omega), 0, Int.fract (y + (α / n) * ((m : ℝ) - ((i : ℝ) + x)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hαn : 0 ≤ α / (n : ℝ) := div_nonneg hα hn_pos.le
  have hsub_eq : (m : ℝ) - ((i : ℝ) + x) = ((m - 1 - i : ℕ) : ℝ) + (1 - x) := by
    rw [Nat.cast_sub (by omega : i ≤ m - 1), Nat.cast_sub hm1]; push_cast; ring
  have h1 : flowWithHoriz (nSquareTorusRegion n).toOrigami
      (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n)
      ((m - 1 - i : ℕ) : ℝ) (nSquareCell n i (by omega), x, y) =
      (nSquareCell n (m - 1) (by omega), x, Int.fract (y + (α / n) * ((m - 1 - i : ℕ) : ℝ))) := by
    have hlt_n : (i : ℝ) + x + ((m - 1 - i : ℕ) : ℝ) < (n : ℝ) := by
      have : (i : ℝ) + ((m - 1 - i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (show i + (m - 1 - i) + 1 ≤ n by omega)
      linarith [hx.2]
    have havoid_lt : (i : ℝ) + x + ((m - 1 - i : ℕ) : ℝ) < (d : ℝ) ∨ (d : ℝ) ≤ (i : ℝ) + x ∨
        Int.fract (y + (α / n) * ((d : ℝ) - ((i : ℝ) + x))) ∉ B := by
      by_cases hdi : d ≤ i
      · exact Or.inr (Or.inl (by linarith [(by exact_mod_cast hdi : (d : ℝ) ≤ (i : ℝ)), hx.1]))
      · by_cases hdm : m - 1 < d
        · left
          have : (i : ℝ) + ((m - 1 - i : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by
            exact_mod_cast (show i + (m - 1 - i) + 1 ≤ d by omega)
          linarith [hx.2]
        · right; right
          rcases havoid (d - 1 - i) (by omega) with hne | hnotB
          · exfalso; exact hne (by omega)
          · have hcast : ((d - 1 - i : ℕ) : ℝ) = (d : ℝ) - 1 - (i : ℝ) := by
              rw [Nat.cast_sub (by omega : i ≤ d - 1), Nat.cast_sub hd1]; push_cast; ring
            rwa [show y + (α / n) * ((d : ℝ) - ((i : ℝ) + x)) =
              y + (α / n) * ((1 - x) + ((d - 1 - i : ℕ) : ℝ)) by rw [hcast]; ring]
    have hresc := flowWithHoriz_singleBarrier_no_jump_lt hn hd1 hdn B (α := α)
      (h := ((m - 1 - i : ℕ) : ℝ)) (Nat.cast_nonneg _) (by omega) hx hy hlt_n havoid_lt
    let q := flowWithHoriz (nSquareTorusRegion n).toOrigami
      (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n)
      ((m - 1 - i : ℕ) : ℝ) (nSquareCell n i (by omega), x, y)
    have hmem := flowWithHoriz_mem_Ico (nSquareTorusRegion n).toOrigami
      (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n)
      (Nat.cast_nonneg (m - 1 - i)) (p := (nSquareCell n i (by omega), x, y)) hx
    have hmul : (q.1.1.1 : ℝ) + q.2.1 = ((m - 1 : ℕ) : ℝ) + x := by
      have hfst : ((q.1.1.1 : ℝ) + q.2.1) / (n : ℝ) = (((m - 1 : ℕ) : ℝ) + x) / (n : ℝ) := by
        have h' := congrArg Prod.fst hresc
        simp only [rescaleToUnit_def] at h'
        change ((q.1.1.1 : ℝ) + q.2.1) / (n : ℝ) = _ at h'
        rw [h']; congr 1
        have : (i : ℝ) + ((m - 1 - i : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show i + (m - 1 - i) = m - 1 by omega)
        linarith
      exact (div_left_inj₀ hn_pos.ne').mp hfst
    have hq1_int : q.1.1.1 = ((m - 1 : ℕ) : ℤ) := by
      have h1z : q.1.1.1 < ((m - 1 : ℕ) : ℤ) + 1 := by
        exact_mod_cast (by linarith [hmem.1.1, hx.2] : (q.1.1.1 : ℝ) < ((m - 1 : ℕ) : ℝ) + 1)
      have h2z : ((m - 1 : ℕ) : ℤ) - 1 < q.1.1.1 := by
        exact_mod_cast (by linarith [hmem.1.2, hx.1] : ((m - 1 : ℕ) : ℝ) - 1 < (q.1.1.1 : ℝ))
      omega
    have hsnd : q.2.2 = Int.fract (y + (α / n) * ((m - 1 - i : ℕ) : ℝ)) := by
      have h' := congrArg Prod.snd hresc
      dsimp only [rescaleToUnit, q] at h' ⊢
      exact h'
    exact Prod.ext
      (Subtype.ext (Prod.ext hq1_int (mem_squares_nSquareTorusRegion_iff.mp q.1.2).2.2))
      (Prod.ext (by rw [hq1_int] at hmul; push_cast at hmul; linarith) hsnd)
  conv_lhs => rw [hsub_eq]
  rw [← flowWithHoriz_add _ _ hαn (Nat.cast_nonneg _) (sub_nonneg.mpr hx.2.le) hx hy, h1,
    flowWithHoriz_def]
  dsimp only
  rw [show x + (1 - x) = 1 from by ring, ite_eq_right (lt_irrefl 1)]
  simp only [Int.floor_one, Int.toNat_one, Nat.sub_self, Function.iterate_zero_apply,
    Int.fract_one, mul_zero, add_zero, singleBarrier_origami_σb, Equiv.Perm.one_apply,
    UnitTorusBarrierSystem.fract_fract_add_local, Int.fract_fract,
    show y + (α / n) * ((m - 1 - i : ℕ) : ℝ) + (α / n) * (1 - x) =
      y + (α / n) * ((m : ℝ) - ((i : ℝ) + x)) by rw [hsub_eq]; ring]
  rcases hlast with ⟨rfl, hmemB⟩ | ⟨rfl, _⟩
  · rw [singleBarrier_edgeTarget_barrier hn hd1 hdn hmemB]
  · rw [singleBarrier_edgeTarget_pred hn hd1 hdn B]

private lemma rescaleToUnit_flowFromZero_aux {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    {B : Set ℝ} (hB : IsFiniteIntervalUnion B) {α : ℝ} (hα : 0 ≤ α) :
    ∀ (m : ℕ) {h y : ℝ}, 0 ≤ h → y ∈ Ico (0 : ℝ) 1 →
      h < (m : ℝ) * (unitTorusOfNSquare n d hn hd1 hdn B hB).barrierX →
      rescaleToUnit n (flowWithHoriz (nSquareTorusRegion n).toOrigami
        (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n) ((n : ℝ) * h)
        (nSquareZero n (by omega), 0, y)) =
        (unitTorusOfNSquare n d hn hd1 hdn B hB).flowFromZeroAux α m h y
  | 0, _, _, _, _, hm => by simp only [Nat.cast_zero, zero_mul] at hm; linarith
  | m + 1, h, y, hh, hy, hm => by
    classical
    let U := unitTorusOfNSquare n d hn hd1 hdn B hB
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hαn : 0 ≤ α / (n : ℝ) := div_nonneg hα hn_pos.le
    rw [UnitTorusBarrierSystem.flowFromZeroAux_succ]
    split_ifs with hltB hmem hlt1
    · have hnh_lt : (n : ℝ) * h < (d : ℝ) := by
        rw [mul_comm]; exact (lt_div_iff₀ hn_pos).mp hltB
      have hres := flowWithHoriz_singleBarrier_no_jump_lt hn hd1 hdn B (α := α)
        (h := (n : ℝ) * h) (mul_nonneg hn_pos.le hh) (i := 0) (by omega)
        ⟨le_rfl, one_pos⟩ hy
        (by rw [Nat.cast_zero, zero_add]; linarith [(by exact_mod_cast hdn : (d : ℝ) < (n : ℝ))])
        (Or.inl (by rw [Nat.cast_zero, zero_add, zero_add]; exact hnh_lt))
      simpa [nSquareZero_def, mul_div_cancel_left₀ _ hn_pos.ne',
        show (α / (n : ℝ)) * ((n : ℝ) * h) = α * h by field_simp [hn_pos.ne']] using hres
    · have hsplit : (n : ℝ) * h = (d : ℝ) + (n : ℝ) * (h - U.barrierX) := by
        rw [unitTorusOfNSquare_barrierX]; field_simp [hn_pos.ne']; ring
      have hd_step : flowWithHoriz (nSquareTorusRegion n).toOrigami
          (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n) (d : ℝ)
          (nSquareZero n (by omega), 0, y) =
          (nSquareZero n (by omega), 0, Int.fract (y + α * U.barrierX)) := by
        have hmem' : Int.fract (y + (α / (n : ℝ)) * ((d : ℝ) - ((0 : ℕ) + (0 : ℝ)))) ∈ B := by
          rw [show y + (α / (n : ℝ)) * ((d : ℝ) - ((0 : ℕ) + (0 : ℝ))) = y + α * U.barrierX by
            rw [unitTorusOfNSquare_barrierX]; ring]
          exact hmem
        have hstep := flowWithHoriz_singleBarrier_step_to_zero hn hd1 hdn B hα (i := 0) (m := d)
          hd1 hd1 hdn.le ⟨le_rfl, one_pos⟩ hy (fun j _ ↦ Or.inl (by omega)) (Or.inl ⟨rfl, hmem'⟩)
        simpa [nSquareZero_def, show (α / (n : ℝ)) * (d : ℝ) = α * U.barrierX by
          rw [unitTorusOfNSquare_barrierX]; ring] using hstep
      rw [hsplit, ← flowWithHoriz_add _ _ hαn (Nat.cast_nonneg d)
        (mul_nonneg hn_pos.le (by linarith)) ⟨le_rfl, one_pos⟩ hy, hd_step]
      exact rescaleToUnit_flowFromZero_aux hn hd1 hdn hB hα m (by linarith)
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (by push_cast at hm; linarith)
    · have hmem' : Int.fract (y + (α / (n : ℝ)) * ((d : ℝ) - ((0 : ℕ) + (0 : ℝ)))) ∉ B := by
        rw [show y + (α / (n : ℝ)) * ((d : ℝ) - ((0 : ℕ) + (0 : ℝ))) = y + α * U.barrierX by
          rw [unitTorusOfNSquare_barrierX]; ring]
        exact hmem
      have hres := flowWithHoriz_singleBarrier_no_jump_lt hn hd1 hdn B (α := α)
        (h := (n : ℝ) * h) (mul_nonneg hn_pos.le hh) (i := 0) (by omega)
        ⟨le_rfl, one_pos⟩ hy (by rw [Nat.cast_zero, zero_add]; nlinarith)
        (Or.inr (Or.inr hmem'))
      simpa [nSquareZero_def, mul_div_cancel_left₀ _ hn_pos.ne',
        show (α / (n : ℝ)) * ((n : ℝ) * h) = α * h by field_simp [hn_pos.ne']] using hres
    · have hsplit : (n : ℝ) * h = (n : ℝ) + (n : ℝ) * (h - 1) := by ring
      have hmem' : Int.fract (y + (α / (n : ℝ)) * ((d : ℝ) - ((0 : ℕ) + (0 : ℝ)))) ∉ B := by
        rw [show y + (α / (n : ℝ)) * ((d : ℝ) - ((0 : ℕ) + (0 : ℝ))) = y + α * U.barrierX by
          rw [unitTorusOfNSquare_barrierX]; ring]
        exact hmem
      have hn_step : flowWithHoriz (nSquareTorusRegion n).toOrigami
          (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n) (n : ℝ)
          (nSquareZero n (by omega), 0, y) =
          (nSquareZero n (by omega), 0, Int.fract (y + α)) := by
        have hstep := flowWithHoriz_singleBarrier_step_to_zero hn hd1 hdn B hα (i := 0) (m := n)
          (by omega) (by omega) le_rfl ⟨le_rfl, one_pos⟩ hy
          (fun j _ ↦ if hjd : j = d - 1 then Or.inr (by
            rw [show y + (α / (n : ℝ)) * ((1 - 0) + (j : ℝ)) = y + α * U.barrierX by
              rw [unitTorusOfNSquare_barrierX, hjd, Nat.cast_sub hd1]
              push_cast; field_simp [hn_pos.ne']; ring]
            exact hmem)
            else Or.inl (by omega))
          (Or.inr ⟨rfl, Or.inr hmem'⟩)
        simpa [nSquareZero_def, div_mul_cancel₀ α hn_pos.ne'] using hstep
      rw [hsplit, ← flowWithHoriz_add _ _ hαn hn_pos.le
        (mul_nonneg hn_pos.le (by linarith)) ⟨le_rfl, one_pos⟩ hy, hn_step]
      exact rescaleToUnit_flowFromZero_aux hn hd1 hdn hB hα m (by linarith)
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (by push_cast at hm; linarith [U.barrierX_lt_one])

private lemma rescaleToUnit_flowWithHoriz_region {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hdn : d < n) {B : Set ℝ} (hB : IsFiniteIntervalUnion B) {α h : ℝ} (hα : 0 ≤ α)
    (hh : 0 ≤ h) {p : (nSquareTorusRegion n).squares × ℝ × ℝ}
    (hx : p.2.1 ∈ Ico (0 : ℝ) 1) (hy : p.2.2 ∈ Ico (0 : ℝ) 1) :
    rescaleToUnit n (flowWithHoriz (nSquareTorusRegion n).toOrigami
      (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n) ((n : ℝ) * h) p) =
      (unitTorusOfNSquare n d hn hd1 hdn B hB).flowHoriz α h (rescaleToUnit n p) := by
  classical
  let U := unitTorusOfNSquare n d hn hd1 hdn B hB
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hαn : 0 ≤ α / (n : ℝ) := div_nonneg hα hn_pos.le
  rcases p with ⟨c, x, y⟩
  dsimp only at hx hy
  obtain ⟨i, hi, rfl⟩ := nSquare_eq_cell c
  have hfz : ∀ {s y' : ℝ}, 0 ≤ s → y' ∈ Ico (0 : ℝ) 1 →
      rescaleToUnit n (flowWithHoriz (nSquareTorusRegion n).toOrigami
        (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n) ((n : ℝ) * s)
        (nSquareZero n (by omega), 0, y')) = U.flowFromZero α s y' := fun {s y'} hs hy' ↦ by
    rw [UnitTorusBarrierSystem.flowFromZero_eq_aux U α hs
      (UnitTorusBarrierSystem.lt_fuel_mul_barrierX U s)]
    exact rescaleToUnit_flowFromZero_aux hn hd1 hdn hB hα _ hs hy'
      (UnitTorusBarrierSystem.lt_fuel_mul_barrierX U s)
  have hdiv_lt_d : ((i : ℝ) + x) / (n : ℝ) < (d : ℝ) / (n : ℝ) ↔ (i : ℝ) + x < (d : ℝ) :=
    div_lt_div_iff_of_pos_right hn_pos
  have hsum_lt_d : ((i : ℝ) + x) / (n : ℝ) + h < (d : ℝ) / (n : ℝ) ↔
      (i : ℝ) + x + (n : ℝ) * h < (d : ℝ) := by
    rw [← mul_div_cancel_left₀ h hn_pos.ne', ← add_div, div_lt_div_iff_of_pos_right hn_pos]
    simp [mul_div_cancel_left₀ _ hn_pos.ne']
  have hsum_lt_1 : ((i : ℝ) + x) / (n : ℝ) + h < 1 ↔ (i : ℝ) + x + (n : ℝ) * h < (n : ℝ) := by
    rw [← div_self hn_pos.ne', ← mul_div_cancel_left₀ h hn_pos.ne', ← add_div,
      div_lt_div_iff_of_pos_right hn_pos]
    simp [mul_div_cancel_left₀ _ hn_pos.ne']
  have hα_d : α * ((d : ℝ) / (n : ℝ) - ((i : ℝ) + x) / (n : ℝ)) =
      (α / (n : ℝ)) * ((d : ℝ) - ((i : ℝ) + x)) := by field_simp [hn_pos.ne']
  have hα_1 : α * (1 - ((i : ℝ) + x) / (n : ℝ)) =
      (α / (n : ℝ)) * ((n : ℝ) - ((i : ℝ) + x)) := by field_simp [hn_pos.ne']
  have hα_h : α * h = (α / (n : ℝ)) * ((n : ℝ) * h) := by field_simp [hn_pos.ne']
  have hfin_nojump : ∀ (havoid : (i : ℝ) + x + (n : ℝ) * h < (d : ℝ) ∨ (d : ℝ) ≤ (i : ℝ) + x ∨
      Int.fract (y + (α / n) * ((d : ℝ) - ((i : ℝ) + x))) ∉ B),
      (i : ℝ) + x + (n : ℝ) * h < (n : ℝ) →
      rescaleToUnit n (flowWithHoriz (nSquareTorusRegion n).toOrigami
        (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n) ((n : ℝ) * h)
        (nSquareCell n i hi, x, y)) =
        (((i : ℝ) + x) / (n : ℝ) + h, Int.fract (y + α * h)) := fun havoid hlt_n ↦ by
    have hres := flowWithHoriz_singleBarrier_no_jump_lt hn hd1 hdn B (α := α)
      (h := (n : ℝ) * h) (mul_nonneg hn_pos.le hh) hi hx hy hlt_n havoid
    rw [hres, hα_h]
    exact Prod.ext (by field_simp [hn_pos.ne']) rfl
  have hjump_step_n : (d : ℝ) ≤ (i : ℝ) + x ∨
      Int.fract (y + (α / n) * ((d : ℝ) - ((i : ℝ) + x))) ∉ B →
      ¬ ((i : ℝ) + x + (n : ℝ) * h < (n : ℝ)) →
      rescaleToUnit n (flowWithHoriz (nSquareTorusRegion n).toOrigami
        (singleBarrierEdgeTarget n d hn hd1 hdn B) (α / n) ((n : ℝ) * h)
        (nSquareCell n i hi, x, y)) =
        U.flowFromZero α (h - (1 - ((i : ℝ) + x) / (n : ℝ)))
          (Int.fract (y + (α / n) * ((n : ℝ) - ((i : ℝ) + x)))) := fun hnot hge_n ↦ by
    have hrem_nn : 0 ≤ h - (1 - ((i : ℝ) + x) / (n : ℝ)) := by
      have h1 : (n : ℝ) - ((i : ℝ) + x) ≤ (n : ℝ) * h := by linarith [not_lt.mp hge_n]
      have h2 := (div_le_iff₀ hn_pos).mpr (by linarith : ((n : ℝ) - ((i : ℝ) + x)) ≤ h * (n : ℝ))
      rw [show 1 - ((i : ℝ) + x) / (n : ℝ) = ((n : ℝ) - ((i : ℝ) + x)) / (n : ℝ) by
        field_simp [hn_pos.ne']]
      linarith
    have hsplit : (n : ℝ) * h =
        ((n : ℝ) - ((i : ℝ) + x)) + (n : ℝ) * (h - (1 - ((i : ℝ) + x) / (n : ℝ))) := by
      field_simp [hn_pos.ne']; ring
    have hstep_n := flowWithHoriz_singleBarrier_step_to_zero hn hd1 hdn B hα hi (by omega) le_rfl
      hx hy (fun j _ ↦ if hjd : i + j = d - 1 then Or.inr (by
        rcases hnot with hge | hnotB
        · exfalso
          have : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ d)
          linarith [hx.2]
        · have h1 : (i : ℝ) + 1 + (j : ℝ) = (d : ℝ) := by exact_mod_cast (by omega : i + 1 + j = d)
          rwa [show y + (α / (n : ℝ)) * ((1 - x) + (j : ℝ)) =
            y + (α / (n : ℝ)) * ((d : ℝ) - ((i : ℝ) + x)) by
              rw [show (1 - x) + (j : ℝ) = (d : ℝ) - ((i : ℝ) + x) by linarith only [h1]]])
        else Or.inl hjd)
      (Or.inr ⟨rfl, by
        rcases hnot with hge | hnotB
        · left
          by_contra hlt'
          have : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ d)
          linarith [hx.2]
        · exact Or.inr hnotB⟩)
    have hi_le : (i : ℝ) + x ≤ (n : ℝ) := by
      have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
      linarith [hx.2]
    rw [hsplit, ← flowWithHoriz_add _ _ hαn (sub_nonneg.mpr hi_le)
      (mul_nonneg hn_pos.le hrem_nn) hx hy, hstep_n]
    exact hfz hrem_nn ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [UnitTorusBarrierSystem.flowHoriz_def]
  dsimp only [rescaleToUnit_def, U, unitTorusOfNSquare, coe_nSquareCell]
  change _ =
    if ((i : ℝ) + x) / (n : ℝ) < (d : ℝ) / (n : ℝ) then
      if ((i : ℝ) + x) / (n : ℝ) + h < (d : ℝ) / (n : ℝ) then
        (((i : ℝ) + x) / (n : ℝ) + h, Int.fract (y + α * h))
      else if Int.fract (y + α * ((d : ℝ) / (n : ℝ) - ((i : ℝ) + x) / (n : ℝ))) ∈ B then
        U.flowFromZero α (h - ((d : ℝ) / (n : ℝ) - ((i : ℝ) + x) / (n : ℝ)))
          (Int.fract (y + α * ((d : ℝ) / (n : ℝ) - ((i : ℝ) + x) / (n : ℝ))))
      else if ((i : ℝ) + x) / (n : ℝ) + h < 1 then
        (((i : ℝ) + x) / (n : ℝ) + h, Int.fract (y + α * h))
      else
        U.flowFromZero α (h - (1 - ((i : ℝ) + x) / (n : ℝ)))
          (Int.fract (y + α * (1 - ((i : ℝ) + x) / (n : ℝ))))
    else
      if ((i : ℝ) + x) / (n : ℝ) + h < 1 then
        (((i : ℝ) + x) / (n : ℝ) + h, Int.fract (y + α * h))
      else
        U.flowFromZero α (h - (1 - ((i : ℝ) + x) / (n : ℝ)))
          (Int.fract (y + α * (1 - ((i : ℝ) + x) / (n : ℝ))))
  by_cases hlt_d : ((i : ℝ) + x) / (n : ℝ) < (d : ℝ) / (n : ℝ)
  · rw [ite_eq_left hlt_d]
    by_cases hsum_d : ((i : ℝ) + x) / (n : ℝ) + h < (d : ℝ) / (n : ℝ)
    · rw [ite_eq_left hsum_d]
      rw [hsum_lt_d] at hsum_d
      exact hfin_nojump (Or.inl hsum_d) (hsum_d.trans (by exact_mod_cast hdn))
    · rw [ite_eq_right hsum_d]
      rw [hdiv_lt_d] at hlt_d
      rw [hsum_lt_d, not_lt] at hsum_d
      by_cases hmemB : Int.fract (y + α * ((d : ℝ) / (n : ℝ) - ((i : ℝ) + x) / (n : ℝ))) ∈ B
      · rw [ite_eq_left hmemB, hα_d]
        rw [hα_d] at hmemB
        have hrem_nn : 0 ≤ h - ((d : ℝ) / (n : ℝ) - ((i : ℝ) + x) / (n : ℝ)) := by
          have := (div_le_iff₀ hn_pos).mpr
            (show (d : ℝ) - ((i : ℝ) + x) ≤ h * (n : ℝ) by linarith)
          rw [show (d : ℝ) / (n : ℝ) - ((i : ℝ) + x) / (n : ℝ) =
            ((d : ℝ) - ((i : ℝ) + x)) / (n : ℝ) by ring]
          linarith
        have hsplit : (n : ℝ) * h = ((d : ℝ) - ((i : ℝ) + x)) +
            (n : ℝ) * (h - ((d : ℝ) / (n : ℝ) - ((i : ℝ) + x) / (n : ℝ))) := by
          field_simp [hn_pos.ne']; ring
        have hid : i < d := by exact_mod_cast (by linarith [hx.1] : (i : ℝ) < (d : ℝ))
        have hstep_d := flowWithHoriz_singleBarrier_step_to_zero hn hd1 hdn B hα hid hd1 hdn.le
          hx hy (fun j _ ↦ Or.inl (by omega)) (Or.inl ⟨rfl, hmemB⟩)
        rw [hsplit, ← flowWithHoriz_add _ _ hαn (sub_nonneg.mpr hlt_d.le)
          (mul_nonneg hn_pos.le hrem_nn) hx hy, hstep_d]
        exact hfz hrem_nn ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      · rw [ite_eq_right hmemB]
        rw [hα_d] at hmemB
        by_cases hsum_1 : ((i : ℝ) + x) / (n : ℝ) + h < 1
        · rw [ite_eq_left hsum_1]
          exact hfin_nojump (Or.inr (Or.inr hmemB)) (hsum_lt_1.mp hsum_1)
        · rw [ite_eq_right hsum_1, hα_1]
          exact hjump_step_n (Or.inr hmemB) (mt hsum_lt_1.mpr hsum_1)
  · rw [ite_eq_right hlt_d]
    rw [hdiv_lt_d, not_lt] at hlt_d
    by_cases hsum_1' : ((i : ℝ) + x) / (n : ℝ) + h < 1
    · rw [ite_eq_left hsum_1']
      exact hfin_nojump (Or.inr (Or.inl hlt_d)) (hsum_lt_1.mp hsum_1')
    · rw [ite_eq_right hsum_1', hα_1]
      exact hjump_step_n (Or.inl hlt_d) (mt hsum_lt_1.mpr hsum_1')

/-- **Exact horizontal-rescaling conjugacy** between `singleBarrierNSquareSystem n d` (with slope
`α / n` and horizontal displacement `n * h`) and `unitTorusOfNSquare n d` (with slope `α` and
horizontal displacement `h`). -/
theorem rescaleToUnit_flowWithHoriz {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    {B : Set ℝ} (hB : IsFiniteIntervalUnion B) {α h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h)
    {p : (singleBarrierNSquareSystem n d hn hd1 hdn B hB).PhaseSpace}
    (hp : p ∈ (singleBarrierNSquareSystem n d hn hd1 hdn B hB).systemDomain) :
    rescaleToUnit n (flowWithHoriz (singleBarrierNSquareSystem n d hn hd1 hdn B hB).origami
      (singleBarrierNSquareSystem n d hn hd1 hdn B hB).edgeTarget (α / n) ((n : ℝ) * h) p) =
      (unitTorusOfNSquare n d hn hd1 hdn B hB).flowHoriz α h (rescaleToUnit n p) := by
  have hp' := DissipativeSystem.mem_systemDomain_iff.mp hp
  exact (congrArg (rescaleToUnit n)
      (flowWithHoriz_singleBarrier_eq hn hd1 hdn hB (α / n) ((n : ℝ) * h) p)).trans
    (rescaleToUnit_flowWithHoriz_region hn hd1 hdn hB hα hh ⟨hp'.1, hp'.2.1⟩ ⟨hp'.2.2.1, hp'.2.2.2⟩)

/-- Open wandering subsets `W ⊆ (0, 1)²` of `unitTorusOfNSquare n d` pull back along
`rescaleToUnit n` into `P.transientSet (α / n)`. -/
lemma rescaleToUnit_preimage_transient_subset {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    {B : Set ℝ} (hB : IsFiniteIntervalUnion B) {α : ℝ} (hα : 0 < α) {W : Set (ℝ × ℝ)}
    (hW_open : IsOpen W) (hW_sub : W ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hW_wand : ∀ p ∈ W, ∃ t₀ ≥ 0, ∀ t > t₀,
      Disjoint W ((unitTorusOfNSquare n d hn hd1 hdn B hB).flow α t '' W)) :
    { p : (singleBarrierNSquareSystem n d hn hd1 hdn B hB).SystemDomain |
        rescaleToUnit n p.1 ∈ W ∧ 0 < p.1.2.1 } ⊆
      (singleBarrierNSquareSystem n d hn hd1 hdn B hB).transientSet (α / n) := by
  let P := singleBarrierNSquareSystem n d hn hd1 hdn B hB
  let U := unitTorusOfNSquare n d hn hd1 hdn B hB
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let D : Set P.SystemDomain := { p | rescaleToUnit n p.1 ∈ W ∧ 0 < p.1.2.1 }
  have hD_open : IsOpen D := by
    rw [isOpen_systemDomain_iff]
    intro p ⟨hpW, hp_x⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open (rescaleToUnit n p.1) hpW
    have hp_dom := DissipativeSystem.mem_systemDomain_iff.mp p.2
    have hpy_pos : 0 < p.1.2.2 := (hW_sub hpW).2.1
    let r' := min r (min p.1.2.1 (min (1 - p.1.2.1) p.1.2.2))
    refine ⟨r', lt_min hr (lt_min hp_x (lt_min (sub_pos.mpr hp_dom.2.1) hpy_pos)), fun q hq ↦ ?_⟩
    rw [mem_surfaceBall_iff] at hq
    rcases hq with ⟨hqc, hqdist⟩ | ⟨_, hp2, _⟩ | ⟨hp1, _⟩
    · have hr'_r : r' ≤ r := min_le_left _ _
      have hr'_x : r' ≤ p.1.2.1 := (min_le_right _ _).trans (min_le_left _ _)
      have hdx : |q.1.2.1 - p.1.2.1| < r' := (le_max_left _ _).trans_lt hqdist
      have hdy : |q.1.2.2 - p.1.2.2| < r' := (le_max_right _ _).trans_lt hqdist
      have hdist_x : |(rescaleToUnit n q.1).1 - (rescaleToUnit n p.1).1| < r := by
        have h1 : (rescaleToUnit n q.1).1 - (rescaleToUnit n p.1).1 =
            (q.1.2.1 - p.1.2.1) / (n : ℝ) := by
          dsimp only [rescaleToUnit]
          rw [hqc]; ring
        rw [h1, abs_div, abs_of_pos hn_pos]
        exact (div_le_self (abs_nonneg _) (by exact_mod_cast (by omega : 1 ≤ n))).trans_lt
          (hdx.trans_le hr'_r)
      refine ⟨hball (Metric.mem_ball.mpr (max_lt ?_ (hdy.trans_le hr'_r))),
        by linarith [(abs_sub_lt_iff.mp hdx).2]⟩
      simpa only [Real.dist_eq] using hdist_x
    · exact absurd hp2 hpy_pos.ne'
    · exact absurd hp1 hp_x.ne'
  intro p hpD
  obtain ⟨t₀, ht₀, hdisj⟩ := hW_wand (rescaleToUnit n p.1) hpD.1
  let scale : ℝ := (n : ℝ) * √(1 + (α / (n : ℝ)) ^ 2) / √(1 + α ^ 2)
  have hsq1 : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq2 : 0 < √(1 + (α / (n : ℝ)) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hscale_pos : 0 < scale := by positivity
  refine ⟨D, hD_open, hpD, t₀ * scale, mul_nonneg ht₀ hscale_pos.le, fun t ht hgt ↦ ?_⟩
  rw [Set.disjoint_left]
  rintro q hqD ⟨r, hrD, hrq⟩
  have hdisj_t := hdisj (t / scale) ((lt_div_iff₀ hscale_pos).mpr hgt)
  have hh_eq : t / √(1 + (α / (n : ℝ)) ^ 2) = (n : ℝ) * ((t / scale) / √(1 + α ^ 2)) := by
    dsimp only [scale]; field_simp [hn_pos.ne', hsq1.ne', hsq2.ne']
  have hq_eq : rescaleToUnit n q.1 = U.flow α (t / scale) (rescaleToUnit n r.1) := by
    rw [← hrq, DissipativeSystem.coe_dissipativeFlowDom, DissipativeSystem.dissipativeFlow_def,
      flowWithTime_def, hh_eq, UnitTorusBarrierSystem.flow_def]
    exact rescaleToUnit_flowWithHoriz hn hd1 hdn hB hα.le
      (div_nonneg (div_nonneg ht hscale_pos.le) hsq1.le) r.2
  exact Set.disjoint_left.mp hdisj_t hqD.1 ⟨rescaleToUnit n r.1, hrD.1, hq_eq.symm⟩

/-- Upper bound on the normalized recurrent measure `(P.phaseMeasure (P.recurrentSet (α / n))) / n`
from any open wandering set `W ⊆ (0, 1)²` of `unitTorusOfNSquare n d`. -/
theorem phaseMeasure_recurrentSet_singleBarrierNSquare_le {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hdn : d < n) {B : Set ℝ} (hB : IsFiniteIntervalUnion B) {α : ℝ} (hα : 0 < α)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hW_wand : ∀ p ∈ W, ∃ t₀ ≥ 0, ∀ t > t₀,
      Disjoint W ((unitTorusOfNSquare n d hn hd1 hdn B hB).flow α t '' W)) :
    let P := singleBarrierNSquareSystem n d hn hd1 hdn B hB
    P.phaseMeasure (P.recurrentSet (α / n)) ≤ (n : ℝ≥0∞) * (1 - volume W) := by
  intro P
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let W_dom : Set P.SystemDomain := { p | rescaleToUnit n p.1 ∈ W ∧ 0 < p.1.2.1 }
  have hrec_sub : P.recurrentSet (α / n) ⊆ W_domᶜ :=
    Set.compl_subset_compl.mpr (rescaleToUnit_preimage_transient_subset hn hd1 hdn hB hα hW_open
      hW_sub hW_wand)
  let E_c (c : (nSquareTorusRegion n).squares) : Set (ℝ × ℝ) :=
    (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) \
      { q | (((c.1.1 : ℝ) + q.1) / (n : ℝ), q.2) ∈ W ∧ 0 < q.1 }
  have himg : (Subtype.val '' (W_domᶜ : Set P.SystemDomain) :
        Set ((nSquareTorusRegion n).squares × ℝ × ℝ)) =
      ⋃ c : (nSquareTorusRegion n).squares,
        ({c} : Set (nSquareTorusRegion n).squares) ×ˢ E_c c := by
    ext ⟨c, x, y⟩
    simp only [E_c, W_dom]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨c', x', y'⟩, hdom⟩, hnot, heq⟩
      obtain ⟨rfl, rfl, rfl⟩ : c' = c ∧ x' = x ∧ y' = y := by simpa [Prod.ext_iff] using heq
      have hd := DissipativeSystem.mem_systemDomain_iff.mp hdom
      exact mem_iUnion.mpr ⟨_, rfl, ⟨⟨hd.1, hd.2.1⟩, ⟨hd.2.2.1, hd.2.2.2⟩⟩, hnot⟩
    · intro hmem
      obtain ⟨c', hc', ⟨⟨hx1, hy1⟩, hnot⟩⟩ := mem_iUnion.mp hmem
      rw [Set.mem_singleton_iff] at hc'
      subst hc'
      exact ⟨⟨(_, x, y), DissipativeSystem.mem_systemDomain_iff.mpr
        ⟨hx1.1, hx1.2, hy1.1, hy1.2⟩⟩, hnot, rfl⟩
  have hmeas_E : ∀ c : (nSquareTorusRegion n).squares,
      volume (E_c c) = (n : ℝ≥0∞) * volume ((Ico ((c.1.1 : ℝ) / (n : ℝ))
        (((c.1.1 : ℝ) + 1) / (n : ℝ)) ×ˢ Ico (0 : ℝ) 1) \ W) := by
    intro c
    let f : ℝ × ℝ → ℝ × ℝ := fun q ↦ (((c.1.1 : ℝ) + q.1) / (n : ℝ), q.2)
    let S₁ : Set (ℝ × ℝ) := (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) \ (f ⁻¹' W)
    have hvol_eq : volume (E_c c) = volume S₁ := by
      refine le_antisymm ?_ (measure_mono fun q ⟨hq, hnot⟩ ↦ ⟨hq, fun h ↦ hnot h.1⟩)
      have hdiff_null : volume (E_c c \ S₁) = 0 := by
        have hnull : volume (({0} : Set ℝ) ×ˢ Ico (0 : ℝ) 1) = 0 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
        refine measure_mono_null (s := E_c c \ S₁) ?_ hnull
        rintro ⟨x, y⟩ ⟨⟨⟨hx, hy⟩, hnot⟩, hnotS⟩
        refine ⟨?_, hy⟩
        by_contra hx0
        exact hnotS ⟨⟨hx, hy⟩, fun hW ↦ hnot ⟨hW, lt_of_le_of_ne hx.1 (Ne.symm hx0)⟩⟩
      refine (measure_mono fun x hx ↦ ?_).trans
        ((measure_union_le S₁ (E_c c \ S₁)).trans (by rw [hdiff_null, add_zero]))
      by_cases h : x ∈ S₁
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    rw [hvol_eq]
    let gx : ℝ → ℝ := fun x ↦ (n : ℝ)⁻¹ * x + (c.1.1 : ℝ) / (n : ℝ)
    have hf_map : f = Prod.map gx id := by
      ext q <;> [simp [f, gx, div_eq_inv_mul, mul_add, add_comm]; rfl]
    have hgx_bij : Function.Bijective gx :=
      (Equiv.addRight ((c.1.1 : ℝ) / (n : ℝ))).bijective.comp
        (Equiv.mulLeft₀ (n : ℝ)⁻¹ (inv_ne_zero hn_pos.ne')).bijective
    have hf_img : f '' S₁ =
        (Ico ((c.1.1 : ℝ) / (n : ℝ)) (((c.1.1 : ℝ) + 1) / (n : ℝ)) ×ˢ Ico (0 : ℝ) 1) \ W := by
      ext ⟨u, v⟩
      simp only [mem_image, S₁, Set.mem_sdiff, f]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨⟨hx0, hx1⟩, hy⟩, hnotW⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨⟨(div_le_div_iff_of_pos_right hn_pos).mpr (by linarith),
          (div_lt_div_iff_of_pos_right hn_pos).mpr (by linarith)⟩, hy⟩, hnotW⟩
      · rintro ⟨⟨⟨hu0, hu1⟩, hv⟩, hnotW⟩
        refine ⟨((n : ℝ) * u - (c.1.1 : ℝ), v),
          ⟨⟨⟨by linarith [(div_le_iff₀ hn_pos).mp hu0], by linarith [(lt_div_iff₀ hn_pos).mp hu1]⟩,
            hv⟩, by
              change (((c.1.1 : ℝ) + ((n : ℝ) * u - (c.1.1 : ℝ))) / (n : ℝ), v) ∉ W
              rw [show (((c.1.1 : ℝ) + ((n : ℝ) * u - (c.1.1 : ℝ))) / (n : ℝ), v) = (u, v) from
                Prod.ext (by field_simp [hn_pos.ne']; ring) rfl]
              exact hnotW⟩,
          Prod.ext (by field_simp [hn_pos.ne']; ring) rfl⟩
    have hvol_img : volume (f '' S₁) = ENNReal.ofReal (n : ℝ)⁻¹ * volume S₁ := by
      rw [hf_map, Measure.volume_eq_prod]
      have hmap_eq : ((volume : Measure ℝ).prod (volume : Measure ℝ)).map (Prod.map gx id) =
          (volume.map gx).prod (volume.map id) :=
        (Measure.map_prod_map volume volume (by fun_prop) measurable_id).symm
      have hgx_map : volume.map gx = (ENNReal.ofReal (n : ℝ)) • volume := by
        have h1 : gx = (fun t ↦ t + (c.1.1 : ℝ) / (n : ℝ)) ∘ (fun x ↦ (n : ℝ)⁻¹ * x) := rfl
        have h2 : Measure.map ((fun t ↦ t + (c.1.1 : ℝ) / (n : ℝ)) ∘ (fun x ↦ (n : ℝ)⁻¹ * x))
            volume = Measure.map (fun t ↦ t + (c.1.1 : ℝ) / (n : ℝ))
              (Measure.map (fun x ↦ (n : ℝ)⁻¹ * x) volume) :=
          (Measure.map_map (by fun_prop) (by fun_prop)).symm
        rw [h1, h2, Real.map_volume_mul_left (inv_ne_zero hn_pos.ne'), Measure.map_smul]
        · rw [MeasureTheory.map_add_right_eq_self, inv_inv, abs_of_pos hn_pos]
        · fun_prop
      have hpre : (Prod.map gx id) ⁻¹' (Prod.map gx id '' S₁) = S₁ :=
        Set.preimage_image_eq S₁ (hgx_bij.1.prodMap Function.injective_id)
      have hmeas_img : MeasurableSet (Prod.map gx id '' S₁) := by
        rw [← hf_map, hf_img]
        exact (measurableSet_Ico.prod measurableSet_Ico).diff hW_open.measurableSet
      have hmap_apply := Measure.map_apply (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
        (f := Prod.map gx id)
        ((measurable_const_mul _ |>.add_const _).prodMap measurable_id) hmeas_img
      rw [hpre, hmap_eq, hgx_map, Measure.map_id, Measure.prod_smul_left, smul_apply,
        smul_eq_mul] at hmap_apply
      have hmul := congrArg (fun z : ℝ≥0∞ ↦ (ENNReal.ofReal (n : ℝ))⁻¹ * z) hmap_apply
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hn_pos).ne'
        ENNReal.ofReal_ne_top, one_mul] at hmul
      rw [hmul, ENNReal.ofReal_inv_of_pos hn_pos]
    rw [← hf_img, hvol_img, ENNReal.ofReal_inv_of_pos hn_pos, ← mul_assoc,
      show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) by rw [ENNReal.ofReal_natCast],
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hn_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  have hW_sub' : W ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
    hW_sub.trans (prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self)
  have hvol_sq : volume (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      one_mul]
  have hW_fin : volume W ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hvol_sq]; exact ENNReal.one_ne_top) (measure_mono hW_sub')
  have hdisj_E : Pairwise (Function.onFun Disjoint fun c : (nSquareTorusRegion n).squares ↦
      ({c} : Set (nSquareTorusRegion n).squares) ×ˢ E_c c) := fun c₁ c₂ hne ↦ by
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro _ h1 h2; exact hne (h1.1.symm.trans h2.1)
  have hmeas_E_set : ∀ c : (nSquareTorusRegion n).squares,
      MeasurableSet (({c} : Set (nSquareTorusRegion n).squares) ×ˢ E_c c) := fun c ↦
    (MeasurableSet.singleton c).prod ((measurableSet_Ico.prod measurableSet_Ico).diff
      ((hW_open.measurableSet.preimage
        (((measurable_const.add measurable_fst).div_const _).prodMk measurable_snd)).inter
        (measurableSet_Ioi.preimage measurable_fst)))
  have hmeas_W : (Measure.count.prod volume) (Subtype.val '' (W_domᶜ : Set P.SystemDomain)) =
      ∑ c : (nSquareTorusRegion n).squares,
        (Measure.count.prod volume) (({c} : Set (nSquareTorusRegion n).squares) ×ˢ E_c c) := by
    have h1 : (Measure.count.prod volume) (Subtype.val '' (W_domᶜ : Set P.SystemDomain)) =
        (Measure.count.prod volume : Measure ((nSquareTorusRegion n).squares × ℝ × ℝ))
          (⋃ c : (nSquareTorusRegion n).squares,
            ({c} : Set (nSquareTorusRegion n).squares) ×ˢ E_c c) :=
      congrArg (fun S : Set ((nSquareTorusRegion n).squares × ℝ × ℝ) ↦
          (Measure.count.prod volume : Measure ((nSquareTorusRegion n).squares × ℝ × ℝ)) S) himg
    rw [h1, measure_iUnion hdisj_E hmeas_E_set]
    exact tsum_fintype _
  calc P.phaseMeasure (P.recurrentSet (α / n))
      ≤ P.phaseMeasure (W_domᶜ) := measure_mono hrec_sub
    _ = (Measure.count.prod volume) (Subtype.val '' (W_domᶜ : Set P.SystemDomain)) :=
        P.phaseMeasure_apply _
    _ = ∑ c : (nSquareTorusRegion n).squares,
          (Measure.count.prod volume) (({c} : Set (nSquareTorusRegion n).squares) ×ˢ E_c c) :=
        hmeas_W
    _ = ∑ c : (nSquareTorusRegion n).squares,
          (n : ℝ≥0∞) * volume ((Ico ((c.1.1 : ℝ) / (n : ℝ)) (((c.1.1 : ℝ) + 1) / (n : ℝ)) ×ˢ
            Ico (0 : ℝ) 1) \ W) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Measure.prod_prod, Measure.count_singleton, one_mul, hmeas_E c]
    _ = (n : ℝ≥0∞) * volume ((Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) \ W) := by
        have h_union_eq :
            (⋃ c : (nSquareTorusRegion n).squares,
              (Ico ((c.1.1 : ℝ) / (n : ℝ)) (((c.1.1 : ℝ) + 1) / (n : ℝ)) ×ˢ Ico (0 : ℝ) 1) \ W) =
              (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) \ W := by
          ext ⟨u, v⟩
          simp only [mem_iUnion, Set.mem_sdiff]
          refine ⟨?_, ?_⟩
          · rintro ⟨c, ⟨⟨hu1, hu2⟩, hv⟩, hnotW⟩
            obtain ⟨h0, hlt, _⟩ := mem_squares_nSquareTorusRegion_iff.mp c.2
            exact ⟨⟨⟨(div_nonneg (by exact_mod_cast h0) hn_pos.le).trans hu1,
              hu2.trans_le ((div_le_one hn_pos).mpr
                (by exact_mod_cast (by omega : c.1.1 + 1 ≤ n)))⟩,
              hv⟩, hnotW⟩
          · rintro ⟨⟨⟨hu0, hu1⟩, hv⟩, hnotW⟩
            let k := ⌊(n : ℝ) * u⌋.toNat
            have hfl_nn : 0 ≤ ⌊(n : ℝ) * u⌋ := Int.floor_nonneg.mpr (mul_nonneg hn_pos.le hu0)
            have hfl_lt_z : ⌊(n : ℝ) * u⌋ < (n : ℤ) := by
              exact_mod_cast (Int.floor_le _).trans_lt ((mul_lt_iff_lt_one_right hn_pos).mpr hu1)
            have hk_cast : (k : ℝ) = (⌊(n : ℝ) * u⌋ : ℝ) := by
              dsimp only [k]; rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nn]
            refine ⟨nSquareCell n k (by omega), ⟨⟨?_, ?_⟩, hv⟩, hnotW⟩
            · simp only [coe_nSquareCell]; push_cast; rw [hk_cast]
              exact (div_le_iff₀ hn_pos).mpr (by rw [mul_comm]; exact Int.floor_le _)
            · simp only [coe_nSquareCell]; push_cast; rw [hk_cast]
              exact (lt_div_iff₀ hn_pos).mpr (by rw [mul_comm]; exact Int.lt_floor_add_one _)
        have h_meas_u :
            volume ((Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) \ W) =
              ∑ c : (nSquareTorusRegion n).squares,
                volume ((Ico ((c.1.1 : ℝ) / (n : ℝ)) (((c.1.1 : ℝ) + 1) / (n : ℝ)) ×ˢ
                  Ico (0 : ℝ) 1) \ W) := by
          rw [← h_union_eq, measure_iUnion]
          · exact tsum_fintype _
          · intro c₁ c₂ hne
            rw [Function.onFun, Set.disjoint_left]
            rintro ⟨u, v⟩ ⟨⟨⟨h1l, h1r⟩, _⟩, _⟩ ⟨⟨⟨h2l, h2r⟩, _⟩, _⟩
            have h12 : c₁.1.1 < c₂.1.1 + 1 := by
              exact_mod_cast (by
                linarith [(div_le_iff₀ hn_pos).mp h1l, (lt_div_iff₀ hn_pos).mp h2r] :
                (c₁.1.1 : ℝ) < (c₂.1.1 : ℝ) + 1)
            have h21 : c₂.1.1 < c₁.1.1 + 1 := by
              exact_mod_cast (by
                linarith [(div_le_iff₀ hn_pos).mp h2l, (lt_div_iff₀ hn_pos).mp h1r] :
                (c₂.1.1 : ℝ) < (c₁.1.1 : ℝ) + 1)
            exact hne (Subtype.ext (Prod.ext (by omega)
              ((mem_squares_nSquareTorusRegion_iff.mp c₁.2).2.2.trans
                (mem_squares_nSquareTorusRegion_iff.mp c₂.2).2.2.symm)))
          · exact fun _ ↦ (measurableSet_Ico.prod measurableSet_Ico).diff hW_open.measurableSet
        rw [← Finset.mul_sum, ← h_meas_u]
    _ = (n : ℝ≥0∞) * (1 - volume W) := by
        rw [measure_sdiff hW_sub' hW_open.measurableSet.nullMeasurableSet hW_fin, hvol_sq]

end SingleBarrierRescaling

section WeakAreaTheorem

/-- Any irrational real number failing `Real.HasBoundedPartialQuotients` has unbounded
positive-index continued fraction partial quotients `Dynamics.cfPartQuotNat α k` (`1 ≤ k`). -/
theorem unbounded_cfPartQuotNat_of_not_hasBoundedPartialQuotients {α : ℝ} (hα : Irrational α)
    (hunb : ¬ α.HasBoundedPartialQuotients) (B : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ B < Dynamics.cfPartQuotNat α k := by
  by_contra! hle
  refine hunb (Real.hasBoundedPartialQuotients_iff.mpr ⟨hα, B, fun k ↦ ?_⟩)
  rw [← Dynamics.cfPartQuotNat_succ_eq_partialQuotient hα k]
  exact hle (k + 1) (Nat.le_add_left 1 k)

/-- The decimal Liouville constant `liouvilleNumber 10` has unbounded continued fraction partial
quotients `Dynamics.cfPartQuotNat (liouvilleNumber 10) k` (`1 ≤ k`). -/
theorem unbounded_cfPartQuotNat_liouvilleNumber_ten :
    ∀ B : ℕ, ∃ k : ℕ, 1 ≤ k ∧ B < Dynamics.cfPartQuotNat (liouvilleNumber 10) k :=
  unbounded_cfPartQuotNat_of_not_hasBoundedPartialQuotients
    (liouville_liouvilleNumber (by norm_num : 2 ≤ 10)).irrational
    Real.not_hasBoundedPartialQuotients_liouvilleNumber

/-- **Theorem 2 (Weak Area Theorem, `paper-ids-bcy.tex:1221–1236`)**: for every `ε > 0`, there
exist an irrational slope `α > 0`, a positive integer `n ≥ 1`, and a modified `n`-square torus
`P : DissipativeSystem (nSquareTorusRegion n).squares` with
`P.origami = (nSquareTorusRegion n).toOrigami` such that
`(P.phaseMeasure (P.recurrentSet α)).toReal / n < ε`. -/
theorem thmIDS_2 {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : ℝ) (_ : 0 < α) (_ : Irrational α) (n : ℕ) (_ : 1 ≤ n)
      (P : DissipativeSystem (nSquareTorusRegion n).squares),
      P.origami = (nSquareTorusRegion n).toOrigami ∧
      (P.phaseMeasure (P.recurrentSet α)).toReal / (n : ℝ) < ε := by
  let α₀ : ℝ := liouvilleNumber 10
  have hα₀_irr : Irrational α₀ :=
    (liouville_liouvilleNumber (by norm_num : 2 ≤ 10)).irrational
  have hα₀_pos : 0 < α₀ := by
    have hm : (1 : ℝ) < (10 : ℕ) := by norm_num
    have hsum : LiouvilleNumber.partialSum (10 : ℕ) 0 +
        LiouvilleNumber.remainder (10 : ℕ) 0 = α₀ :=
      LiouvilleNumber.partialSum_add_remainder hm 0
    obtain ⟨p, hp⟩ := LiouvilleNumber.partialSum_eq_rat (by norm_num : 0 < 10) 0
    have hps : 0 ≤ LiouvilleNumber.partialSum (10 : ℕ) 0 := by rw [hp]; positivity
    have hrem : 0 < LiouvilleNumber.remainder (10 : ℕ) 0 := LiouvilleNumber.remainder_pos hm 0
    linarith only [hsum, hps, hrem]
  let M : ℕ := max 10 (Nat.ceil (4 / ε) + 1)
  have hM10 : 10 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_gt : 4 / ε < (M : ℝ) := by
    have h1 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (4 / ε) < M := by
      have : Nat.ceil (4 / ε) + 1 ≤ M := le_max_right _ _
      omega
    exact h1.trans_lt (by exact_mod_cast h2)
  let n : ℕ := M ^ 2
  have hn2 : 2 ≤ n := by
    dsimp only [n]
    have : 10 ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hM10 2
    omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨d, hd1, hdn, a, b, _ha, _hab, _hb, hB, W, hW_open, hW_sub, ⟨t₀, ht₀, hdisj⟩, hvol⟩ :=
    exists_smallAttractor_rationalBarrier hα₀_pos hα₀_irr
      unbounded_cfPartQuotNat_liouvilleNumber_ten hM10
  let P := singleBarrierNSquareSystem n d hn2 hd1 hdn (Ioo a b) hB
  let α : ℝ := α₀ / (n : ℝ)
  have hα_pos : 0 < α := div_pos hα₀_pos hn_pos
  have hα_irr : Irrational α := hα₀_irr.div_natCast (by omega : n ≠ 0)
  have hW_wand : ∀ p ∈ W, ∃ t₀ ≥ 0, ∀ t > t₀,
      Disjoint W ((unitTorusOfNSquare n d hn2 hd1 hdn (Ioo a b) hB).flow α₀ t '' W) :=
    fun _ _ ↦ ⟨t₀, ht₀, hdisj⟩
  have hle_meas : P.phaseMeasure (P.recurrentSet α) ≤ (n : ℝ≥0∞) * (1 - volume W) :=
    phaseMeasure_recurrentSet_singleBarrierNSquare_le hn2 hd1 hdn hB hα₀_pos
      hW_open hW_sub hW_wand
  have hW_sub' : W ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
    hW_sub.trans (Set.prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self)
  have hvol_sq : volume (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      one_mul]
  have hW_le1 : volume W ≤ 1 := by rw [← hvol_sq]; exact measure_mono hW_sub'
  have hne_top : (n : ℝ≥0∞) * (1 - volume W) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hle_real : (P.phaseMeasure (P.recurrentSet α)).toReal ≤
      (1 - (volume W).toReal) * (n : ℝ) := by
    have h1 := ENNReal.toReal_mono hne_top hle_meas
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_sub_of_le hW_le1 ENNReal.one_ne_top, ENNReal.toReal_one, mul_comm] at h1
    exact h1
  have hdiv_le : (P.phaseMeasure (P.recurrentSet α)).toReal / (n : ℝ) ≤ 1 - (volume W).toReal :=
    (div_le_iff₀ hn_pos).mpr hle_real
  have h4M_lt : 4 / (M : ℝ) < ε :=
    (div_lt_iff₀ hM_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hM_gt)
  exact ⟨α, hα_pos, hα_irr, n, hn1, P, rfl,
    hdiv_le.trans_lt (by linarith only [hvol, h4M_lt])⟩

end WeakAreaTheorem

end Papers.arxiv_2404_00078
