module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Gautam Kamath, Argyris Mouzakis,
   Vikrant Singhal, "Not All Learnable Distribution Classes are Privately Learnable",
   arXiv:2402.00267, https://arxiv.org/abs/2402.00267. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00267.Fingerprinting
public import Papers.arxiv_2402_00267.Reductions
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Private Sample Complexity Lower Bounds (Lemma 3.4 and Corollary 3.5)

This module formalizes Lemma 3.4 and Corollary 3.5
(`\label{cor:private_lb_const}`, citing the boosting argument of Theorem 6.1 in
Kamath–Li–Singhal–Ullman, COLT 2019) from Bun, Kamath, Mouzakis, and Singhal,
*Not All Learnable Distribution Classes are Privately Learnable* (`arXiv:2402.00267`), proved
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_00267.privateLBConst`: explicit absolute constant `C₁ = 1 / 2160`.
* `Papers.arxiv_2402_00267.selectCenter`: deterministic `ℓ₁` ball-center aggregator used to boost
  constant success probability `0.9` to `1 - α` across `O(log(1 / α))` batches without losing a
  `log(1 / α)` factor in `δ`.

## Main results

* `private_lb_exp_general`, `private_lb_exp`: Lemma 3.4, showing `n ≥ √d / (32 √2 * √α * ε)` for
  proper `(ε, δ)`-DP
  learners with expected TV error `≤ α`.
* `private_lb_const_general`, `private_lb_const`: Corollary 3.5, showing `n ≥ √d / (392 * log(1
  / α) * √α * ε)` for proper
  `(ε, δ)`-DP learners achieving TV error `≤ α` with probability `≥ 0.9` under `n * δ ≤ 1 / 8`.
-/

public section

namespace Papers.arxiv_2402_00267

open scoped ENNReal BigOperators
open MeasureTheory Cslib.Privacy Cslib.Probability

/-! ### Explicit Constant `C₁` and Lemma 3.4 -/

/-- Absolute constant `C₁ = 1 / 2160` governing the accuracy regime `α ≤ C₁` in Lemma 3.4,
Corollary 3.5, and Theorem 3.7. -/
noncomputable def privateLBConst : ℝ := 1 / 2160

/-- Exact rational value of `privateLBConst`. -/
theorem privateLBConst_eq : privateLBConst = 1 / 2160 := by rfl

/-- `privateLBConst` is strictly positive. -/
theorem privateLBConst_pos : 0 < privateLBConst := by rw [privateLBConst_eq]; norm_num

/-- `privateLBConst` is at most `1 / 2`. -/
theorem privateLBConst_le_half : privateLBConst ≤ 1 / 2 := by rw [privateLBConst_eq]; norm_num

/-- Lemma 3.4, general mixing-weight form (`w ∈ [0, 1/2]`):
every proper `(ε, δ)`-DP learner on `H_{w, d}` with `α ∈ [0, C₁]`, `ε ∈ [0, 1]`,
`n * δ ≤ 1 / 16`, and expected TV error `≤ α` for all `p ∈ [1/3, 2/3]^d` satisfies
`√d / (32 * √2) ≤ n * √α * ε`. -/
theorem private_lb_exp_general {d n : ℕ} (hd : 2 ≤ d)
    {w α ε : ℝ} {δ : ℝ≥0∞} (hw : w ∈ Set.Icc (0 : ℝ) 1) (hw_half : w ≤ 1 / 2)
    (hα0 : 0 ≤ α) (hα_ub : α ≤ privateLBConst)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ_top : δ ≠ ⊤) (hδ : (n : ℝ) * δ.toReal ≤ 1 / 16)
    (M : (Fin n → Sample d) → PMF (PMF (Sample d)))
    (hDP : IsHammingDP M ε δ)
    (hproper : ∀ X, ∀ μ ∈ (M X).support, μ ∈ trapdoorClass w hw d hd)
    (hTV : ∀ (p : Fin d → ℝ) (hp : InMiddleCube d p),
      pmfExpect
        ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
          trapdoorDist w hw (by omega) p hp.inUnitCube)).bind M)
        (fun μ => tvDistPMF μ (trapdoorDist w hw (by omega) p hp.inUnitCube)) ≤ α) :
    Real.sqrt (d : ℝ) / (32 * Real.sqrt 2) ≤ (n : ℝ) * Real.sqrt α * ε := by
  classical
  have hw1 : w < 1 := by linarith
  obtain ⟨hTDP, hTCube, hTAcc⟩ := reduction2_construct hd hw hw1 (α := α) M hDP hproper
  let T : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ) :=
    fun X => (preprocessDataset w hw (by omega) n X).bind fun Y => (M Y).map (extractMean w d)
  let T' : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ) :=
    fun X => (T X).map clampToThirdTwoThirds
  have hT'DP : IsHammingDP T' ε δ := post_processing_det hTDP clampToThirdTwoThirds
  have hT'Range : ∀ X, ∀ r ∈ (T' X).support, InMiddleCube d r := by
    intro X r hr
    rw [PMF.mem_support_map_iff] at hr
    rcases hr with ⟨q, _, rfl⟩
    exact clampToThirdTwoThirds_inMiddleCube q
  have hMSE : ∀ (p : Fin d → ℝ) (hp : InMiddleCube d p),
      pmfExpect ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
        bernoulliProduct p hp.inUnitCube)).bind T') (fun r => l2DistSq r p) ≤
      (Real.sqrt (2 * (d : ℝ) * α)) ^ 2 := by
    intro p hp
    rw [Real.sq_sqrt (by positivity)]
    let μX := Cslib.Probability.PMF.pi (fun _ : Fin n => bernoulliProduct p hp.inUnitCube)
    have hbind : μX.bind T' = (μX.bind T).map clampToThirdTwoThirds := by
      dsimp only [T']; rw [PMF.map_bind]
    rw [hbind]
    have hl1_le : pmfExpect (μX.bind T) (fun q => l1Dist q p) ≤ 2 * (d : ℝ) * α := by
      have h1 := hTAcc p hp.inUnitCube (hTV p hp)
      have hden : 0 < 1 - w := by linarith
      refine h1.trans ?_
      rw [div_le_iff₀ hden]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hα0]
    have hmap_eq :
        pmfExpect ((μX.bind T).map clampToThirdTwoThirds) (fun r => l2DistSq r p) =
          pmfExpect (μX.bind T) (fun q => l2DistSq (clampToThirdTwoThirds q) p) := by
      have hbdd : ∀ r, |if InMiddleCube d r then l2DistSq r p else 0| ≤ (d : ℝ) / 9 := fun r => by
        by_cases hr : InMiddleCube d r
        · rw [ite_eq_left hr, abs_of_nonneg (l2DistSq_nonneg _ _)]
          exact l2DistSq_le_div_nine_of_inMiddleCube hr hp
        · rw [ite_eq_right hr, abs_zero]; positivity
      have hc1 :
          pmfExpect ((μX.bind T).map clampToThirdTwoThirds) (fun r => l2DistSq r p) =
            pmfExpect ((μX.bind T).map clampToThirdTwoThirds)
              (fun r => if InMiddleCube d r then l2DistSq r p else 0) :=
        pmfExpect_congr_support _ fun r hr => by
          rw [PMF.mem_support_map_iff] at hr
          rcases hr with ⟨q, _, rfl⟩
          exact (ite_eq_left (clampToThirdTwoThirds_inMiddleCube q)).symm
      rw [hc1, pmfExpect_map _ clampToThirdTwoThirds hbdd]
      exact pmfExpect_congr_support _ fun q _ => ite_eq_left (clampToThirdTwoThirds_inMiddleCube q)
    rw [hmap_eq]
    have hpt : pmfExpect (μX.bind T) (fun q => l2DistSq (clampToThirdTwoThirds q) p) ≤
        pmfExpect (μX.bind T) (fun q => l1Dist q p) := by
      have hcR : pmfExpect (μX.bind T) (fun q => l1Dist q p) =
          pmfExpect (μX.bind T) (fun q => if q ∈ (μX.bind T).support then l1Dist q p else 0) :=
        pmfExpect_congr_support _ fun q hq => (ite_eq_left hq).symm
      have hcL : pmfExpect (μX.bind T) (fun q => l2DistSq (clampToThirdTwoThirds q) p) =
          pmfExpect (μX.bind T) (fun q =>
            if q ∈ (μX.bind T).support then l2DistSq (clampToThirdTwoThirds q) p else 0) :=
        pmfExpect_congr_support _ fun q hq => (ite_eq_left hq).symm
      rw [hcL, hcR]
      refine pmfExpect_mono (μX.bind T) (Bf := (d : ℝ) / 9) (Bg := (d : ℝ)) (fun q => by
        by_cases hq : q ∈ (μX.bind T).support
        · rw [ite_eq_left hq, abs_of_nonneg (l2DistSq_nonneg _ _)]
          exact l2DistSq_le_div_nine_of_inMiddleCube (clampToThirdTwoThirds_inMiddleCube q) hp
        · rw [ite_eq_right hq, abs_zero]; positivity) (fun q => by
        by_cases hq : q ∈ (μX.bind T).support
        · rw [ite_eq_left hq, abs_of_nonneg (l1Dist_nonneg _ _)]
          rw [PMF.mem_support_bind_iff] at hq
          rcases hq with ⟨X, _, hqX⟩
          exact l1Dist_le_card_of_inUnitCube (hTCube X q hqX) hp.inUnitCube
        · rw [ite_eq_right hq, abs_zero]; positivity) fun q => by
        by_cases hq : q ∈ (μX.bind T).support
        · rw [ite_eq_left hq, ite_eq_left hq]
          have h1 := l2DistSq_le_mul_l1Dist (p := clampToThirdTwoThirds q) (q := p) (M := 1 / 3)
            (fun j => abs_sub_le_third_of_inMiddleCube (clampToThirdTwoThirds_inMiddleCube q) hp j)
          have h2 := l1Dist_clampToThirdTwoThirds_le q p hp
          linarith [l1Dist_nonneg (clampToThirdTwoThirds q) p]
        · rw [ite_eq_right hq, ite_eq_right hq]
    exact hpt.trans hl1_le
  have hα'_ub : (Real.sqrt (2 * (d : ℝ) * α)) ^ 2 ≤ (d : ℝ) / 720 := by
    rw [Real.sq_sqrt (by positivity), privateLBConst_eq] at *
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hfp := fingerprinting_lower_bound_mse (Real.sqrt_nonneg _) hα'_ub hε hδ_top hδ
    T' hT'DP hT'Range hMSE
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsqrt_split : Real.sqrt (2 * (d : ℝ) * α) =
      Real.sqrt 2 * Real.sqrt (d : ℝ) * Real.sqrt α := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity)]
  rw [hsqrt_split] at hfp
  have hmul : Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) / (32 * Real.sqrt 2)) ≤
      Real.sqrt (d : ℝ) * ((n : ℝ) * Real.sqrt α * ε) := by
    have hL : Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) / (32 * Real.sqrt 2)) =
        (d : ℝ) / (32 * Real.sqrt 2) := by
      rw [← mul_div_assoc, Real.mul_self_sqrt hd_pos.le]
    rw [hL, div_le_iff₀ (by positivity)]
    linarith
  exact le_of_mul_le_mul_left hmul hsqd_pos

/-- Lemma 3.4, explicit sample-complexity form for `H_{α/2, d}`:
for `d ≥ 2`, `0 < α ≤ C₁`, `0 < ε ≤ 1`, and `n * δ ≤ 1 / 16`, every proper `(ε, δ)`-DP learner on
`H_{α/2, d}` achieving expected TV error `≤ α` over `[1/3, 2/3]^d` requires
`n ≥ √d / (32 * √2 * √α * ε)`. -/
theorem private_lb_exp {d n : ℕ} (hd : 2 ≤ d)
    {α ε : ℝ} {δ : ℝ≥0∞} (hα0 : 0 < α) (hα_ub : α ≤ privateLBConst)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ_top : δ ≠ ⊤) (hδ : (n : ℝ) * δ.toReal ≤ 1 / 16)
    (M : (Fin n → Sample d) → PMF (PMF (Sample d)))
    (hDP : IsHammingDP M ε δ)
    (hproper : ∀ X, ∀ μ ∈ (M X).support,
      μ ∈ trapdoorClass (α / 2) ⟨by linarith, by linarith [privateLBConst_le_half]⟩ d hd)
    (hTV : ∀ (p : Fin d → ℝ) (hp : InMiddleCube d p),
      pmfExpect
        ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
          trapdoorDist (α / 2) ⟨by linarith, by linarith [privateLBConst_le_half]⟩
            (by omega) p hp.inUnitCube)).bind M)
        (fun μ => tvDistPMF μ
          (trapdoorDist (α / 2) ⟨by linarith, by linarith [privateLBConst_le_half]⟩
            (by omega) p hp.inUnitCube)) ≤ α) :
    Real.sqrt (d : ℝ) / (32 * Real.sqrt 2 * Real.sqrt α * ε) ≤ (n : ℝ) := by
  have hw : α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [privateLBConst_le_half]⟩
  have hgen := private_lb_exp_general hd hw (by linarith [privateLBConst_le_half]) hα0.le hα_ub
    ⟨hε0.le, hε1⟩ hδ_top hδ M hDP hproper hTV
  have hden_pos : 0 < 32 * Real.sqrt 2 * Real.sqrt α * ε := by positivity
  rw [div_le_iff₀ hden_pos]
  have hmul := (mul_le_mul_iff_left₀ (show (0 : ℝ) < 32 * Real.sqrt 2 by positivity)).mpr hgen
  have hcancel :
      Real.sqrt (d : ℝ) / (32 * Real.sqrt 2) * (32 * Real.sqrt 2) = Real.sqrt (d : ℝ) := by
    field_simp
  linarith

/-! ### Non-Dependent Slot Insertion and Finite-Tuple `PMF` Products -/

/-- Non-dependent wrapper around `Fin.insertNth` inserting `x : α` at index `b` of `v`. -/
private def insertSlot {k' : ℕ} {α : Type*} (b : Fin (k' + 1)) (x : α) (v : Fin k' → α) :
    Fin (k' + 1) → α := Fin.insertNth (α := fun _ => α) b x v

private theorem insertSlot_same {k' : ℕ} {α : Type*} (b : Fin (k' + 1)) (x : α) (v : Fin k' → α) :
    insertSlot b x v b = x := Fin.insertNth_apply_same (α := fun _ => α) b x v

private theorem insertSlot_succAbove {k' : ℕ} {α : Type*} (b : Fin (k' + 1)) (x : α)
    (v : Fin k' → α) (j : Fin k') : insertSlot b x v (b.succAbove j) = v j :=
  Fin.insertNth_apply_succAbove (α := fun _ => α) b x v j

private theorem insertSlot_removeNth {k' : ℕ} {α : Type*} (b : Fin (k' + 1))
    (q : Fin (k' + 1) → α) : insertSlot b (q b) (b.removeNth q) = q :=
  Fin.insertNth_self_removeNth (α := fun _ => α) b q

private theorem removeNth_insertSlot {k' : ℕ} {α : Type*} (b : Fin (k' + 1)) (x : α)
    (v : Fin k' → α) : b.removeNth (insertSlot b x v) = v :=
  Fin.removeNth_insertNth (α := fun _ => α) b x v

private theorem inMiddleCube_insertSlot {k' d : ℕ} (b : Fin (k' + 1)) {r_b : Fin d → ℝ}
    {v_other : Fin k' → Fin d → ℝ} (hrb : InMiddleCube d r_b)
    (hv : ∀ j : Fin k', InMiddleCube d (v_other j)) (s : Fin (k' + 1)) :
    InMiddleCube d (insertSlot b r_b v_other s) := by
  by_cases hs : s = b
  · subst hs; rw [insertSlot_same]; exact hrb
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hs
    rw [insertSlot_succAbove]; exact hv j

/-- Independent `k`-fold product of PMFs on an arbitrary (possibly infinite) codomain `α`. -/
private noncomputable def pmfPiFin : ∀ {k : ℕ} {α : Type*}, (Fin k → PMF α) → PMF (Fin k → α)
  | 0, _, _ => PMF.pure Fin.elim0
  | _ + 1, _, f => (f 0).bind fun a => (pmfPiFin fun i => f i.succ).map (Fin.cons a)

/-- Pointwise mass of `pmfPiFin f` is the product of coordinate masses. -/
private theorem pmfPiFin_apply : ∀ {k : ℕ} {α : Type*} (f : Fin k → PMF α) (q : Fin k → α),
    pmfPiFin f q = ∏ i : Fin k, f i (q i)
  | 0, _, _, q => by
      have hq : q = Fin.elim0 := funext fun i => i.elim0
      simp [pmfPiFin, hq]
  | k + 1, _, f, q => by
      classical
      rw [pmfPiFin, PMF.bind_apply, Fin.prod_univ_succ]
      have hterm (a : _) :
          f 0 a * ((pmfPiFin fun i : Fin k => f i.succ).map (Fin.cons a)) q =
            if a = q 0 then f 0 (q 0) * ∏ i : Fin k, f i.succ (q i.succ) else 0 := by
        by_cases ha : a = q 0
        · subst ha
          rw [ite_eq_left rfl]
          congr 1
          rw [PMF.map_apply, tsum_eq_single (fun i : Fin k => q i.succ)]
          · rw [ite_eq_left (by funext i; cases i using Fin.cases <;> rfl), pmfPiFin_apply]
          · intro r hr
            refine ite_eq_right fun heq => hr ?_
            funext i
            have hi := congr_fun heq i.succ
            simpa using hi.symm
        · rw [ite_eq_right ha]
          have h0 : ((pmfPiFin fun i : Fin k => f i.succ).map (Fin.cons a)) q = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff]
            intro r
            refine ite_eq_right fun heq => ha ?_
            have h0 := congr_fun heq 0
            simpa using h0.symm
          rw [h0, mul_zero]
      simp_rw [hterm]
      rw [tsum_eq_single (q 0)]
      · rw [ite_eq_left rfl]
      · intro a ha; exact ite_eq_right ha

/-- Support characterization for `pmfPiFin`. -/
private theorem mem_support_pmfPiFin_iff {k : ℕ} {α : Type*} (f : Fin k → PMF α) (q : Fin k → α) :
    q ∈ (pmfPiFin f).support ↔ ∀ i : Fin k, q i ∈ (f i).support := by
  simp only [PMF.mem_support_iff, pmfPiFin_apply, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_const]

/-- Mapping each coordinate of `pmfPiFin` into a finite type `β` gives `PMF.pi`. -/
private theorem pmfPiFin_map_finite {k : ℕ} {α β : Type*} [Finite β]
    (f : Fin k → PMF α) (g : Fin k → α → β) :
    (pmfPiFin f).map (fun q i => g i (q i)) =
      Cslib.Probability.PMF.pi (fun i => (f i).map (g i)) := by
  induction k with
  | zero =>
    ext y
    have hy : y = Fin.elim0 := funext fun i => i.elim0
    subst hy
    rw [pmfPiFin, Cslib.Probability.PMF.pi_apply, Finset.univ_eq_empty, Finset.prod_empty,
      PMF.map_apply, tsum_eq_single Fin.elim0]
    · have h0 : Fin.elim0 = fun i : Fin 0 => g i (Fin.elim0 i) := funext fun i => i.elim0
      simp [h0, PMF.pure_apply]
    · intro x hx; exfalso; exact hx (funext fun i => i.elim0)
  | succ k ih =>
    rw [pmfPiFin, PMF.map_bind]
    have hstep (a : α) :
        ((pmfPiFin fun i : Fin k => f i.succ).map (Fin.cons a)).map (fun q i => g i (q i)) =
          ((pmfPiFin fun i : Fin k => f i.succ).map (fun r i => g i.succ (r i))).map
            (Fin.cons (g 0 a)) := by
      rw [PMF.map_comp, PMF.map_comp]
      congr 1; funext r i; cases i using Fin.cases <;> rfl
    simp_rw [hstep, ih]
    ext y
    classical
    rw [PMF.bind_apply, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ]
    have hterm (a : α) :
        f 0 a * ((Cslib.Probability.PMF.pi fun i : Fin k => (f i.succ).map (g i.succ)).map
          (Fin.cons (g 0 a))) y =
        (if y 0 = g 0 a then f 0 a else 0) *
          ∏ i : Fin k, ((f i.succ).map (g i.succ)) (y i.succ) := by
      by_cases ha : y 0 = g 0 a
      · rw [ite_eq_left ha]
        congr 1
        rw [PMF.map_apply, tsum_eq_single (fun i : Fin k => y i.succ)]
        · rw [ite_eq_left (by funext i; cases i using Fin.cases <;> simp [ha]),
            Cslib.Probability.PMF.pi_apply]
        · intro r hr
          refine ite_eq_right fun heq => hr ?_
          funext i; have hi := congr_fun heq i.succ; simpa using hi.symm
      · rw [ite_eq_right ha, zero_mul]
        have h0 : ((Cslib.Probability.PMF.pi fun i : Fin k => (f i.succ).map (g i.succ)).map
            (Fin.cons (g 0 a))) y = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro r; refine ite_eq_right fun heq => ha ?_
          have h0 := congr_fun heq 0; simpa using h0
        rw [h0, mul_zero]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, ← PMF.map_apply]

/-- Splitting coordinate `b` out of `pmfPiFin f` via `insertSlot`. -/
private theorem pmfPiFin_split {k' : ℕ} {α : Type*} (f : Fin (k' + 1) → PMF α)
    (b : Fin (k' + 1)) :
    pmfPiFin f =
      (pmfPiFin fun j : Fin k' => f (b.succAbove j)).bind fun q_other =>
        (f b).map fun r_b => insertSlot b r_b q_other := by
  classical
  ext q
  rw [pmfPiFin_apply, PMF.bind_apply, Fin.prod_univ_succAbove _ b]
  have hterm (q_other : Fin k' → α) :
      pmfPiFin (fun j : Fin k' => f (b.succAbove j)) q_other *
          ((f b).map fun r_b => insertSlot b r_b q_other) q =
        if q_other = b.removeNth q then
          (∏ j : Fin k', f (b.succAbove j) (q (b.succAbove j))) * f b (q b)
        else 0 := by
    by_cases hq : q_other = b.removeNth q
    · subst hq
      rw [ite_eq_left rfl, pmfPiFin_apply]
      congr 1
      rw [PMF.map_apply, tsum_eq_single (q b)]
      · rw [ite_eq_left (insertSlot_removeNth b q).symm]
      · intro r hr
        refine ite_eq_right fun heq => hr ?_
        have hb := congr_fun heq b
        rw [insertSlot_same] at hb
        exact hb.symm
    · rw [ite_eq_right hq]
      have h0 : ((f b).map fun r_b => insertSlot b r_b q_other) q = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro r
        refine ite_eq_right fun heq => hq ?_
        funext j
        have hj := congr_fun heq (b.succAbove j)
        rw [insertSlot_succAbove] at hj
        exact hj.symm
      rw [h0, mul_zero]
  simp_rw [hterm]
  rw [tsum_eq_single (b.removeNth q), ite_eq_left rfl, mul_comm]
  intro q_other hq
  exact ite_eq_right hq

/-- Binding a finite product `PMF.pi` into `pmfPiFin` coordinatewise yields the product of binds. -/
private theorem pi_bind_pmfPiFin {k : ℕ} {α β : Type*} [Finite β]
    (μ : Fin k → PMF β) (K : Fin k → β → PMF α) :
    (Cslib.Probability.PMF.pi μ).bind (fun B => pmfPiFin fun b => K b (B b)) =
      pmfPiFin fun b => (μ b).bind (K b) := by
  let _ := Fintype.ofFinite β
  ext q
  rw [PMF.bind_apply, tsum_fintype, pmfPiFin_apply]
  simp_rw [Cslib.Probability.PMF.pi_apply, pmfPiFin_apply, ← Finset.prod_mul_distrib,
    PMF.bind_apply, tsum_fintype]
  exact (Fintype.prod_sum fun b x => μ b x * K b x (q b)).symm

/-- Real expectation of a scaled set indicator under any `PMF`. -/
private theorem pmfExpect_ite_indicator {α : Type*} (ρ : PMF α) (S : Set α)
    [DecidablePred (· ∈ S)] (c : ℝ) :
    pmfExpect ρ (fun x => if x ∈ S then c else 0) = c * (ρ.toOuterMeasure S).toReal := by
  have hscale :
      (fun x => if x ∈ S then c else 0) = fun x => c * (if x ∈ S then (1 : ℝ) else 0) := by
    funext x; split_ifs <;> ring
  rw [hscale, pmfExpect_const_mul]
  congr 1
  rw [pmfExpect_eq_tsum, PMF.toOuterMeasure_apply,
    ENNReal.tsum_toReal_eq fun x => by
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]; exact PMF.apply_ne_top _ _
      · rw [Set.indicator_of_notMem hx]; simp]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx, mul_one, Set.indicator_of_mem hx]
  · rw [ite_eq_right hx, mul_zero, Set.indicator_of_notMem hx, ENNReal.toReal_zero]

/-! ### Deterministic `ℓ₁` Ball-Center Aggregation and Hoeffding Boosting -/

/-- Deterministic `ℓ₁` ball-center aggregator: picks the first index `r ∈ Fin k` whose `ℓ₁` ball of
radius `R` contains strictly more than `k / 2` points among `q 0, ..., q (k - 1)`, and defaults to
the midpoint `1 / 2` otherwise. -/
noncomputable def selectCenter {k d : ℕ} (R : ℝ) (q : Fin k → Fin d → ℝ) : Fin d → ℝ := by
  classical
  exact match (List.finRange k).find? (fun r =>
      decide (k < 2 * (Finset.univ.filter fun s => l1Dist (q s) (q r) ≤ R).card)) with
    | some r => q r
    | none => fun _ => (1 : ℝ) / 2

/-- `selectCenter` preserves membership in `[1/3, 2/3]^d`. -/
theorem selectCenter_inMiddleCube {k d : ℕ} (R : ℝ) {q : Fin k → Fin d → ℝ}
    (hq : ∀ s : Fin k, InMiddleCube d (q s)) :
    InMiddleCube d (selectCenter R q) := by
  classical
  unfold selectCenter
  cases h : (List.finRange k).find? (fun r =>
      decide (k < 2 * (Finset.univ.filter fun s => l1Dist (q s) (q r) ≤ R).card)) with
  | some r => exact hq r
  | none => intro _; norm_num

/-- Pigeonhole accuracy guarantee for `selectCenter`: if strictly more than half of the points `q s`
lie within `ℓ₁` distance `r` of `p`, then `selectCenter (2 * r) q` lies within `3 * r` of `p`. -/
theorem l1Dist_selectCenter_le_of_majority {k d : ℕ} {r : ℝ} {q : Fin k → Fin d → ℝ}
    {p : Fin d → ℝ}
    (hmaj : k < 2 * (Finset.univ.filter fun s : Fin k => l1Dist (q s) p ≤ r).card) :
    l1Dist (selectCenter (2 * r) q) p ≤ 3 * r := by
  classical
  let G : Finset (Fin k) := Finset.univ.filter fun s => l1Dist (q s) p ≤ r
  have hG_maj : k < 2 * G.card := hmaj
  have hG_pos : 0 < G.card := by omega
  obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp hG_pos
  have hr₀_dist : l1Dist (q r₀) p ≤ r := (Finset.mem_filter.mp hr₀).2
  have hG_sub_ball : G ⊆ Finset.univ.filter fun s => l1Dist (q s) (q r₀) ≤ 2 * r := by
    intro s hs
    have hs_dist : l1Dist (q s) p ≤ r := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
    have htri := l1Dist_triangle (q s) p (q r₀)
    rw [l1Dist_comm p (q r₀)] at htri
    linarith
  have hr₀_ok :
      decide (k < 2 * (Finset.univ.filter fun s => l1Dist (q s) (q r₀) ≤ 2 * r).card) = true := by
    rw [decide_eq_true_eq]
    exact lt_of_lt_of_le hG_maj (Nat.mul_le_mul_left 2 (Finset.card_le_card hG_sub_ball))
  unfold selectCenter
  cases hfind : (List.finRange k).find? (fun u =>
      decide (k < 2 * (Finset.univ.filter fun s => l1Dist (q s) (q u) ≤ 2 * r).card)) with
  | none =>
    exfalso
    exact (List.find?_eq_none.mp hfind r₀ (List.mem_finRange r₀)) hr₀_ok
  | some rStar =>
    dsimp only
    have hrStar_dec :
        decide (k < 2 * (Finset.univ.filter fun s => l1Dist (q s) (q rStar) ≤ 2 * r).card) = true :=
      List.find?_some (p := fun u =>
        decide (k < 2 * (Finset.univ.filter fun s => l1Dist (q s) (q u) ≤ 2 * r).card)) hfind
    let B : Finset (Fin k) := Finset.univ.filter fun s => l1Dist (q s) (q rStar) ≤ 2 * r
    have hB_maj : k < 2 * B.card := of_decide_eq_true hrStar_dec
    have hcard_union : (G ∪ B).card ≤ k := by
      calc (G ∪ B).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
    have hinter_pos : 0 < (G ∩ B).card := by
      have hinc := Finset.card_union_add_card_inter G B
      omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hinter_pos
    have hsG : l1Dist (q s) p ≤ r := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).1).2
    have hsB : l1Dist (q s) (q rStar) ≤ 2 * r := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2
    have htri := l1Dist_triangle (q rStar) (q s) p
    rw [l1Dist_comm (q rStar) (q s)] at htri
    linarith

/-- One-corrupted-batch robustness: if strictly more than `(k' + 1) / 2` of the other `k'` batch
estimates `q_other` lie within `r` of `p`, then `selectCenter (2 * r)` returns a point within
`3 * r` of `p` regardless of the value `r_b` inserted at slot `b`. -/
private theorem l1Dist_selectCenter_insertSlot_le {k' d : ℕ} {r : ℝ}
    {q_other : Fin k' → Fin d → ℝ} {p : Fin d → ℝ} (b : Fin (k' + 1)) (r_b : Fin d → ℝ)
    (hmaj : k' + 1 < 2 * (Finset.univ.filter fun j : Fin k' => l1Dist (q_other j) p ≤ r).card) :
    l1Dist (selectCenter (2 * r) (insertSlot b r_b q_other)) p ≤ 3 * r := by
  classical
  refine l1Dist_selectCenter_le_of_majority (lt_of_lt_of_le hmaj (Nat.mul_le_mul_left 2 ?_))
  let S₀ : Finset (Fin k') := Finset.univ.filter fun j => l1Dist (q_other j) p ≤ r
  have hsub : S₀.image b.succAbove ⊆
      Finset.univ.filter fun s : Fin (k' + 1) =>
        l1Dist (insertSlot b r_b q_other s) p ≤ r := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [insertSlot_succAbove]
    exact (Finset.mem_filter.mp hj).2
  calc
    S₀.card = (S₀.image b.succAbove).card :=
      (Finset.card_image_of_injective S₀ b.succAbove_right_injective).symm
    _ ≤ (Finset.univ.filter fun s : Fin (k' + 1) =>
          l1Dist (insertSlot b r_b q_other s) p ≤ r).card := Finset.card_le_card hsub

/-! ### Elementary Numerical Inequalities and Hoeffding Tail Bound -/

private theorem seven_lt_log_inv_of_le_const {α : ℝ} (hα0 : 0 < α) (hα_ub : α ≤ privateLBConst) :
    (7 : ℝ) < Real.log (1 / α) := by
  rw [privateLBConst_eq] at hα_ub
  have h1 : (2160 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  have hexp7 : Real.exp 7 < 2160 := by
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < 2160 := by norm_num
  rw [Real.lt_log_iff_exp_lt (div_pos one_pos hα0)]
  exact lt_of_lt_of_le hexp7 h1

private theorem log_inv_mul_le_of_le_const {α : ℝ} (hα0 : 0 < α) (hα_ub : α ≤ privateLBConst) :
    266 * α * Real.log (1 / α) ≤ 1 := by
  rw [privateLBConst_eq] at hα_ub
  have hlog2160 : Real.log 2160 < 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc (2160 : ℝ) < (2.718 : ℝ) ^ 8 := by norm_num
      _ < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hy_pos : 0 < (1 / α) / 2160 := by positivity
  have hsplit : Real.log (1 / α) = Real.log ((1 / α) / 2160) + Real.log 2160 := by
    rw [← Real.log_mul hy_pos.ne' (by norm_num)]
    congr 1; field_simp
  have hle1 : Real.log ((1 / α) / 2160) ≤ (1 / α) / 2160 - 1 :=
    Real.log_le_sub_one_of_pos hy_pos
  have hlog_ub : Real.log (1 / α) ≤ (1 / α) / 2160 + 7 := by linarith
  have hα_cancel : 266 * α * ((1 / α) / 2160 + 7) = 266 / 2160 + 1862 * α := by
    field_simp; ring
  have hmul : 266 * α * Real.log (1 / α) ≤ 266 * α * ((1 / α) / 2160 + 7) :=
    mul_le_mul_of_nonneg_left hlog_ub (by positivity)
  linarith

/-- Under `k' = ⌈6 log(1 / α)⌉` independent draws from `μ` with `Pr[l1Dist r p ≤ r₀] ≥ 9 / 10`,
the probability that at most `(k' + 1) / 2` draws succeed is at most `α`. -/
private theorem pmfPiFin_not_majority_le {d : ℕ} {α r₀ : ℝ}
    (hα0 : 0 < α) (hα_ub : α ≤ privateLBConst)
    (μ : PMF (Fin d → ℝ)) (p : Fin d → ℝ)
    (hsucc : (9 / 10 : ℝ) ≤ (μ.toOuterMeasure {r | l1Dist r p ≤ r₀}).toReal) :
    let k' : ℕ := Nat.ceil (6 * Real.log (1 / α))
    ((pmfPiFin fun _ : Fin k' => μ).toOuterMeasure
      {q | ¬ (k' + 1 < 2 * (Finset.univ.filter fun j : Fin k' =>
        l1Dist (q j) p ≤ r₀).card)}).toReal ≤ α := by
  classical
  intro k'
  have hlog7 : (7 : ℝ) < Real.log (1 / α) := seven_lt_log_inv_of_le_const hα0 hα_ub
  have hk'_ge : 6 * Real.log (1 / α) ≤ (k' : ℝ) := Nat.le_ceil _
  have hk'_ge5 : (5 : ℝ) ≤ (k' : ℝ) := by linarith
  let ind (r : Fin d → ℝ) : Bool := decide (l1Dist r p ≤ r₀)
  let μB : PMF Bool := μ.map ind
  let πB : PMF (Fin k' → Bool) := Cslib.Probability.PMF.pi fun _ : Fin k' => μB
  have hmap : (pmfPiFin fun _ : Fin k' => μ).map (fun q j => ind (q j)) = πB :=
    pmfPiFin_map_finite (fun _ : Fin k' => μ) (fun _ => ind)
  have hpre :
      {q : Fin k' → Fin d → ℝ |
        ¬ (k' + 1 < 2 * (Finset.univ.filter fun j : Fin k' => l1Dist (q j) p ≤ r₀).card)} =
      (fun q j => ind (q j)) ⁻¹'
        {b : Fin k' → Bool |
          ¬ (k' + 1 < 2 * (Finset.univ.filter fun j : Fin k' => b j = true).card)} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ind, decide_eq_true_eq]
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
  have hμB_true : (9 / 10 : ℝ) ≤ (μB true).toReal := by
    have heq : (μB true) = μ.toOuterMeasure {r | l1Dist r p ≤ r₀} := by
      dsimp only [μB]
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 1; ext r; simp [ind]
    rw [heq]; exact hsucc
  have hsub :
      {b : Fin k' → Bool |
        ¬ (k' + 1 < 2 * (Finset.univ.filter fun j : Fin k' => b j = true).card)} ⊆
      {b : Fin k' → Bool |
        (∑ j : Fin k', if b j then (1 : ℝ) else 0) ≤
          (∑ _j : Fin k', ∑ c : Bool, (μB c).toReal * (if c then (1 : ℝ) else 0)) -
            (Fintype.card (Fin k') : ℝ) * (3 / 10 : ℝ)} := by
    intro b hb
    simp only [Set.mem_ofPred_eq, not_lt] at hb ⊢
    have hsum_b : (∑ j : Fin k', if b j then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun j : Fin k' => b j = true).card : ℝ) := by
      simp [Finset.sum_boole]
    have hmean_b :
        (∑ _j : Fin k', ∑ c : Bool, (μB c).toReal * (if c then (1 : ℝ) else 0)) =
          (k' : ℝ) * (μB true).toReal := by
      have h1 : (∑ c : Bool, (μB c).toReal * (if c then (1 : ℝ) else 0)) = (μB true).toReal := by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_b, hmean_b, Fintype.card_fin]
    have hcard_le : (2 : ℝ) * ((Finset.univ.filter fun j : Fin k' => b j = true).card : ℝ) ≤
        (k' : ℝ) + 1 := by exact_mod_cast hb
    nlinarith
  have hmono :
      (πB.toOuterMeasure {b |
          ¬ (k' + 1 < 2 * (Finset.univ.filter fun j : Fin k' => b j = true).card)}).toReal ≤
        (πB.toOuterMeasure {b |
          (∑ j : Fin k', if b j then (1 : ℝ) else 0) ≤
            (∑ _j : Fin k', ∑ c : Bool, (μB c).toReal * (if c then (1 : ℝ) else 0)) -
              (Fintype.card (Fin k') : ℝ) * (3 / 10 : ℝ)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (fun _ : Fin k' => μB) (fun _ c => if c then (1 : ℝ) else 0)
    (fun _ c _ => by cases c <;> norm_num) (γ := 3 / 10) (by norm_num)
  refine (hmono.trans hhoeff).trans ?_
  rw [Fintype.card_fin]
  calc
    Real.exp (-2 * (k' : ℝ) * (3 / 10 : ℝ) ^ 2)
        ≤ Real.exp (-Real.log (1 / α)) := Real.exp_le_exp.mpr (by linarith)
    _ = α := by rw [Real.exp_neg, Real.exp_log (div_pos one_pos hα0), inv_div, div_one]

/-! ### Batch Decomposition and Boosted Mechanism Bounds -/

/-- Extracts the `b`-th batch of `n` samples from a flattened `k * n`-sample dataset. -/
private def batchSlice {k n d : ℕ} (X : Fin (k * n) → Fin d → Bool) (b : Fin k) :
    Fin n → Fin d → Bool :=
  fun i => X (finProdFinEquiv (b, i))

/-- Boosted `k`-batch estimator applying `T` to each batch and aggregating via `selectCenter R`. -/
private noncomputable def boostMech {k n d : ℕ} (R : ℝ)
    (T : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (X : Fin (k * n) → Fin d → Bool) : PMF (Fin d → ℝ) :=
  (pmfPiFin fun b : Fin k => T (batchSlice X b)).map (selectCenter R)

/-- Pushing `P^{⊗ (k * n)}` through `batchSlice` produces `(P^{⊗ n})^{⊗ k}`. -/
private theorem pi_map_batchSlice {k n d : ℕ} (P : PMF (Fin d → Bool)) :
    (Cslib.Probability.PMF.pi fun _ : Fin (k * n) => P).map (batchSlice (k := k) (n := n)) =
      Cslib.Probability.PMF.pi fun _ : Fin k => Cslib.Probability.PMF.pi fun _ : Fin n => P := by
  let e : (Fin (k * n) → Fin d → Bool) ≃ (Fin k → Fin n → Fin d → Bool) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  have he_eq : (batchSlice (k := k) (n := n) (d := d)) = e := by funext X b i; rfl
  ext B
  rw [he_eq, PMF.map_apply, tsum_eq_single (e.symm B)]
  · rw [ite_eq_left (e.apply_symm_apply B).symm, Cslib.Probability.PMF.pi_apply,
      Cslib.Probability.PMF.pi_apply]
    simp_rw [Cslib.Probability.PMF.pi_apply]
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  · intro X hX
    exact ite_eq_right fun heq => hX (e.injective (by simpa [e.apply_symm_apply] using heq.symm))

/-- The output law of `boostMech R T` on `P^{⊗ (k * n)}` equals `selectCenter R` applied to `k`
independent draws from `P^{⊗ n}.bind T`. -/
private theorem pi_bind_boostMech {k n d : ℕ} (R : ℝ) (P : PMF (Fin d → Bool))
    (T : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)) :
    (Cslib.Probability.PMF.pi fun _ : Fin (k * n) => P).bind (boostMech R T) =
      (pmfPiFin fun _ : Fin k => (Cslib.Probability.PMF.pi fun _ : Fin n => P).bind T).map
        (selectCenter R) := by
  unfold boostMech
  rw [← PMF.map_bind]
  congr 1
  have hcomp :
      (Cslib.Probability.PMF.pi fun _ : Fin (k * n) => P).bind
        (fun X => pmfPiFin fun b : Fin k => T (batchSlice X b)) =
      ((Cslib.Probability.PMF.pi fun _ : Fin (k * n) => P).map
        (batchSlice (k := k) (n := n))).bind (fun B => pmfPiFin fun b : Fin k => T (B b)) := by
    rw [PMF.bind_map]; rfl
  rw [hcomp, pi_map_batchSlice, pi_bind_pmfPiFin]

/-- The marginal law of the other `k'` batch outputs (excluding batch `b`) under `P^{⊗ ((k'+1)*n)}`
is `pmfPiFin` of `k'` independent draws from `P^{⊗ n}.bind T`. -/
private theorem pi_bind_otherBatches {k' n d : ℕ} (P : PMF (Fin d → Bool))
    (T : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ)) (b : Fin (k' + 1)) :
    (Cslib.Probability.PMF.pi fun _ : Fin ((k' + 1) * n) => P).bind
        (fun X => pmfPiFin fun j : Fin k' => T (batchSlice X (b.succAbove j))) =
      pmfPiFin fun _ : Fin k' => (Cslib.Probability.PMF.pi fun _ : Fin n => P).bind T := by
  let μB := Cslib.Probability.PMF.pi fun _ : Fin n => P
  have hcomp :
      (Cslib.Probability.PMF.pi fun _ : Fin ((k' + 1) * n) => P).bind
        (fun X => pmfPiFin fun j : Fin k' => T (batchSlice X (b.succAbove j))) =
      ((Cslib.Probability.PMF.pi fun _ : Fin ((k' + 1) * n) => P).map
        (batchSlice (k := k' + 1) (n := n))).bind
        (fun B => pmfPiFin fun j : Fin k' => T (B (b.succAbove j))) := by
    rw [PMF.bind_map]; rfl
  rw [hcomp, pi_map_batchSlice]
  have hproj :
      (Cslib.Probability.PMF.pi fun _ : Fin (k' + 1) => μB).map
        (fun (B : Fin (k' + 1) → Fin n → Fin d → Bool) (j : Fin k') => B (b.succAbove j)) =
      Cslib.Probability.PMF.pi fun _ : Fin k' => μB := by
    ext B'
    rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
    let splitEquiv : (Fin (k' + 1) → Fin n → Fin d → Bool) ≃
        (Fin n → Fin d → Bool) × (Fin k' → Fin n → Fin d → Bool) :=
      { toFun := fun B => (B b, b.removeNth B)
        invFun := fun p => insertSlot b p.1 p.2
        left_inv := fun B => insertSlot_removeNth b B
        right_inv := fun ⟨x, y⟩ => Prod.ext (insertSlot_same b x y) (removeNth_insertSlot b x y) }
    have hsum_eq :
        (∑ B : Fin (k' + 1) → Fin n → Fin d → Bool,
            if B' = (fun j => B (b.succAbove j)) then
              (Cslib.Probability.PMF.pi fun _ : Fin (k' + 1) => μB) B else 0) =
        ∑ p : (Fin n → Fin d → Bool) × (Fin k' → Fin n → Fin d → Bool),
          if B' = p.2 then μB p.1 * ∏ j : Fin k', μB (p.2 j) else 0 := by
      refine Fintype.sum_equiv splitEquiv _ _ fun B => ?_
      simp only [splitEquiv, Equiv.coe_fn_mk]
      by_cases hB : B' = fun j => B (b.succAbove j)
      · rw [ite_eq_left hB, ite_eq_left (show B' = b.removeNth B from hB),
          Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succAbove _ b]
        rfl
      · rw [ite_eq_right hB, ite_eq_right (show B' ≠ b.removeNth B from hB)]
    trans (∑ p : (Fin n → Fin d → Bool) × (Fin k' → Fin n → Fin d → Bool),
      if B' = p.2 then μB p.1 * ∏ j : Fin k', μB (p.2 j) else 0)
    · convert hsum_eq
    rw [Fintype.sum_prod_type]
    have hinner (x : Fin n → Fin d → Bool) :
        ∑ y : Fin k' → Fin n → Fin d → Bool,
            (if B' = y then μB x * ∏ j : Fin k', μB (y j) else 0) =
          μB x * ∏ j : Fin k', μB (B' j) := by
      rw [Finset.sum_eq_single B']
      · rw [ite_eq_left rfl]
      · intro y _ hy; exact ite_eq_right hy.symm
      · intro h; exact absurd (Finset.mem_univ B') h
    simp_rw [hinner]
    rw [← Finset.sum_mul, show ∑ x, μB x = 1 from by simpa [tsum_fintype] using μB.tsum_coe,
      one_mul]
  have hbind2 :
      (Cslib.Probability.PMF.pi fun _ : Fin (k' + 1) => μB).bind
        (fun B => pmfPiFin fun j : Fin k' => T (B (b.succAbove j))) =
      ((Cslib.Probability.PMF.pi fun _ : Fin (k' + 1) => μB).map
        (fun B j => B (b.succAbove j))).bind (fun B' => pmfPiFin fun j : Fin k' => T (B' j)) := by
    rw [PMF.bind_map]; rfl
  rw [hbind2, hproj, pi_bind_pmfPiFin]

/-- Range guarantee for `boostMech R T`. -/
private theorem boostMech_inMiddleCube {k n d : ℕ} (R : ℝ)
    (T : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hTRange : ∀ X, ∀ r ∈ (T X).support, InMiddleCube d r)
    (X : Fin (k * n) → Fin d → Bool) (r : Fin d → ℝ) (hr : r ∈ (boostMech R T X).support) :
    InMiddleCube d r := by
  unfold boostMech at hr
  rw [PMF.mem_support_map_iff] at hr
  rcases hr with ⟨q, hq, rfl⟩
  rw [mem_support_pmfPiFin_iff] at hq
  exact selectCenter_inMiddleCube R fun b => hTRange (batchSlice X b) (q b) (hq b)

/-- MSE upper bound `fpExpectedMSE (boostMech (4 d α) T) p ≤ 3 d α` for the boosted mechanism. -/
private theorem boostMech_mse_le {d n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα_ub : α ≤ privateLBConst)
    (T : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hTRange : ∀ X, ∀ r ∈ (T X).support, InMiddleCube d r)
    (hTProb : ∀ (p : Fin d → ℝ) (hp : InMiddleCube d p),
      (9 / 10 : ℝ) ≤
        (((Cslib.Probability.PMF.pi (fun _ : Fin n =>
          bernoulliProduct p hp.inUnitCube)).bind T).toOuterMeasure
          {r | l1Dist r p ≤ 2 * (d : ℝ) * α}).toReal)
    (p : Fin d → ℝ) :
    let k' : ℕ := Nat.ceil (6 * Real.log (1 / α))
    fpExpectedMSE (boostMech (k := k' + 1) (4 * (d : ℝ) * α) T) p ≤ 3 * (d : ℝ) * α := by
  classical
  intro k'
  let k : ℕ := k' + 1
  let R : ℝ := 4 * (d : ℝ) * α
  let Mk := boostMech (k := k) R T
  set q := clampToThirdTwoThirds p
  have hq := clampToThirdTwoThirds_inMiddleCube p
  rw [← fpExpectedMSE_clampToThirdTwoThirds Mk p, fpExpectedMSE_of_inMiddleCube Mk hq]
  let P := bernoulliProduct q hq.inUnitCube
  let μB := Cslib.Probability.PMF.pi fun _ : Fin n => P
  let μT := μB.bind T
  have hμT_supp : ∀ r ∈ μT.support, InMiddleCube d r := fun r hr => by
    rw [PMF.mem_support_bind_iff] at hr
    rcases hr with ⟨Y, _, hYr⟩
    exact hTRange Y r hYr
  dsimp only [Mk]
  rw [pi_bind_boostMech R P T]
  let ρAll := pmfPiFin fun _ : Fin k => μT
  have hbdd_l2 : ∀ r, |if InMiddleCube d r then l2DistSq r q else 0| ≤ (d : ℝ) / 9 := fun r => by
    by_cases hr : InMiddleCube d r
    · rw [ite_eq_left hr, abs_of_nonneg (l2DistSq_nonneg _ _)]
      exact l2DistSq_le_div_nine_of_inMiddleCube hr hq
    · rw [ite_eq_right hr, abs_zero]; positivity
  have hmap_eq :
      pmfExpect (ρAll.map (selectCenter R)) (fun r => l2DistSq r q) =
        pmfExpect ρAll (fun v => l2DistSq (selectCenter R v) q) := by
    have hc1 :
        pmfExpect (ρAll.map (selectCenter R)) (fun r => l2DistSq r q) =
          pmfExpect (ρAll.map (selectCenter R))
            (fun r => if InMiddleCube d r then l2DistSq r q else 0) :=
      pmfExpect_congr_support _ fun r hr => by
        rw [PMF.mem_support_map_iff] at hr
        rcases hr with ⟨v, hv, rfl⟩
        rw [mem_support_pmfPiFin_iff] at hv
        exact (ite_eq_left (selectCenter_inMiddleCube R fun b => hμT_supp _ (hv b))).symm
    rw [hc1, pmfExpect_map _ (selectCenter R) hbdd_l2]
    refine pmfExpect_congr_support ρAll fun v hv => ?_
    rw [mem_support_pmfPiFin_iff] at hv
    exact ite_eq_left (selectCenter_inMiddleCube R fun b => hμT_supp _ (hv b))
  rw [hmap_eq]
  let b0 : Fin k := ⟨0, Nat.succ_pos k'⟩
  let ρOther := pmfPiFin fun _ : Fin k' => μT
  let badOther : Set (Fin k' → Fin d → ℝ) :=
    {v_other | ¬ (k' + 1 < 2 * (Finset.univ.filter fun j : Fin k' =>
      l1Dist (v_other j) q ≤ 2 * (d : ℝ) * α).card)}
  have hvM_of_supp (v_other : Fin k' → Fin d → ℝ) (hv_other : v_other ∈ ρOther.support)
      (v : Fin k → Fin d → ℝ)
      (hv : v ∈ (μT.map fun r_b => insertSlot b0 r_b v_other).support) :
      InMiddleCube d (selectCenter R v) := by
    rw [PMF.mem_support_map_iff] at hv; rcases hv with ⟨r_b, hr_b, rfl⟩
    rw [mem_support_pmfPiFin_iff] at hv_other
    exact selectCenter_inMiddleCube R
      (inMiddleCube_insertSlot b0 (hμT_supp r_b hr_b) fun j => hμT_supp _ (hv_other j))
  have hinner_le9 (v_other : Fin k' → Fin d → ℝ) (hv : v_other ∈ ρOther.support) :
      pmfExpect (μT.map fun r_b => insertSlot b0 r_b v_other)
        (fun v => l2DistSq (selectCenter R v) q) ≤ (d : ℝ) / 9 := by
    have hc := pmfExpect_congr_support (μT.map fun r_b => insertSlot b0 r_b v_other)
      (g := fun v => if InMiddleCube d (selectCenter R v) then
        l2DistSq (selectCenter R v) q else 0)
      fun v hv' => (ite_eq_left (hvM_of_supp v_other hv v hv')).symm
    rw [hc]
    exact pmfExpect_le_const _ (B := (d : ℝ) / 9) (fun v => by
      by_cases hM : InMiddleCube d (selectCenter R v)
      · rw [ite_eq_left hM, abs_of_nonneg (l2DistSq_nonneg _ _)]
        exact l2DistSq_le_div_nine_of_inMiddleCube hM hq
      · rw [ite_eq_right hM, abs_zero]; positivity) (fun v => by
      by_cases hM : InMiddleCube d (selectCenter R v)
      · rw [ite_eq_left hM]
        exact l2DistSq_le_div_nine_of_inMiddleCube hM hq
      · rw [ite_eq_right hM]; positivity)
  have hsplit_law : ρAll = ρOther.bind fun v_other =>
      μT.map fun r_b => insertSlot b0 r_b v_other :=
    pmfPiFin_split (fun _ : Fin k => μT) b0
  rw [hsplit_law, pmfExpect_bind_of_support_bdd ρOther _ (B := (d : ℝ) / 9) (by positivity)
    (fun v_other hv_other v hv => by
      rw [abs_of_nonneg (l2DistSq_nonneg _ _)]
      exact l2DistSq_le_div_nine_of_inMiddleCube (hvM_of_supp v_other hv_other v hv) hq)]
  have hcL :
      pmfExpect ρOther (fun v_other =>
        pmfExpect (μT.map fun r_b => insertSlot b0 r_b v_other)
          (fun v => l2DistSq (selectCenter R v) q)) =
      pmfExpect ρOther (fun v_other =>
        if v_other ∈ ρOther.support then
          pmfExpect (μT.map fun r_b => insertSlot b0 r_b v_other)
            (fun v => l2DistSq (selectCenter R v) q)
        else 0) := pmfExpect_congr_support ρOther fun v hv => (ite_eq_left hv).symm
  have hpoint :
      pmfExpect ρOther (fun v_other =>
          pmfExpect (μT.map fun r_b => insertSlot b0 r_b v_other)
            (fun v => l2DistSq (selectCenter R v) q)) ≤
        pmfExpect ρOther (fun v_other =>
          2 * (d : ℝ) * α + if v_other ∈ badOther then (d : ℝ) / 9 else 0) := by
    rw [hcL]
    refine pmfExpect_mono ρOther (Bf := (d : ℝ) / 9) (Bg := 2 * (d : ℝ) * α + (d : ℝ) / 9)
      (fun v_other => by
        by_cases hv : v_other ∈ ρOther.support
        · rw [ite_eq_left hv, abs_of_nonneg (pmfExpect_nonneg _ fun _ => l2DistSq_nonneg _ _)]
          exact hinner_le9 v_other hv
        · rw [ite_eq_right hv, abs_zero]; positivity)
      (fun v_other => by
        rw [abs_of_nonneg (by split_ifs <;> positivity)]
        split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) d])
      fun v_other => by
        by_cases hv : v_other ∈ ρOther.support
        · rw [ite_eq_left hv]
          by_cases hbad : v_other ∈ badOther
          · rw [ite_eq_left hbad]
            have h9 := hinner_le9 v_other hv
            linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hα0.le]
          · rw [ite_eq_right hbad, add_zero]
            have hmaj : k' + 1 < 2 * (Finset.univ.filter fun j : Fin k' =>
                l1Dist (v_other j) q ≤ 2 * (d : ℝ) * α).card := by
              simpa [badOther] using hbad
            have hc_in := pmfExpect_congr_support (μT.map fun r_b => insertSlot b0 r_b v_other)
              (g := fun v => if v ∈ (μT.map fun r_b => insertSlot b0 r_b v_other).support then
                l2DistSq (selectCenter R v) q else 0)
              fun _ hv' => (ite_eq_left hv').symm
            rw [hc_in]
            have hbound_good : ∀ v,
                (if v ∈ (μT.map fun r_b => insertSlot b0 r_b v_other).support then
                  l2DistSq (selectCenter R v) q else 0) ≤ 2 * (d : ℝ) * α := fun v => by
              by_cases hv' : v ∈ (μT.map fun r_b => insertSlot b0 r_b v_other).support
              · rw [ite_eq_left hv']
                have hM := hvM_of_supp v_other hv v hv'
                rw [PMF.mem_support_map_iff] at hv'; rcases hv' with ⟨r_b, _, rfl⟩
                have hl1 : l1Dist (selectCenter R (insertSlot b0 r_b v_other)) q ≤
                    3 * (2 * (d : ℝ) * α) := by
                  rw [show R = 2 * (2 * (d : ℝ) * α) by dsimp only [R]; ring]
                  exact l1Dist_selectCenter_insertSlot_le b0 r_b hmaj
                have hl2 := l2DistSq_le_mul_l1Dist
                  (p := selectCenter R (insertSlot b0 r_b v_other)) (q := q) (M := 1 / 3)
                  (fun j => abs_sub_le_third_of_inMiddleCube hM hq j)
                linarith
              · rw [ite_eq_right hv']; positivity
            exact pmfExpect_le_const _ (B := 2 * (d : ℝ) * α) (fun v => by
              rw [abs_of_nonneg (by split_ifs <;> [exact l2DistSq_nonneg _ _; exact le_rfl])]
              exact hbound_good v) hbound_good
        · rw [ite_eq_right hv]; split_ifs <;> positivity
  refine hpoint.trans ?_
  rw [pmfExpect_add ρOther (Bf := 2 * (d : ℝ) * α) (Bg := (d : ℝ) / 9)
    (fun _ => by rw [abs_of_nonneg (by positivity)])
    (fun v => by split_ifs <;> [rw [abs_of_nonneg (by positivity)]; rw [abs_zero]]; positivity),
    pmfExpect_const, pmfExpect_ite_indicator]
  have htail := pmfPiFin_not_majority_le hα0 hα_ub μT q (hTProb q hq)
  have h9 : ((d : ℝ) / 9) * (ρOther.toOuterMeasure badOther).toReal ≤ ((d : ℝ) / 9) * α :=
    mul_le_mul_of_nonneg_left htail (by positivity)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hα0.le]

/-- Per-sample DP correlation upper bound for the boosted mechanism `boostMech (4 d α) T`. -/
private theorem boostMech_sample_score_ub {d n : ℕ} {α ε : ℝ} {δ : ℝ≥0∞}
    (hα0 : 0 < α) (hα_ub : α ≤ privateLBConst)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ_top : δ ≠ ⊤)
    (T : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ))
    (hTDP : IsHammingDP T ε δ)
    (hTRange : ∀ X, ∀ r ∈ (T X).support, InMiddleCube d r)
    (hTProb : ∀ (p : Fin d → ℝ) (hp : InMiddleCube d p),
      (9 / 10 : ℝ) ≤
        (((Cslib.Probability.PMF.pi (fun _ : Fin n =>
          bernoulliProduct p hp.inUnitCube)).bind T).toOuterMeasure
          {r | l1Dist r p ≤ 2 * (d : ℝ) * α}).toReal)
    {q : Fin d → ℝ} (hq : InMiddleCube d q)
    (idx : Fin ((Nat.ceil (6 * Real.log (1 / α)) + 1) * n)) :
    let k' : ℕ := Nat.ceil (6 * Real.log (1 / α))
    let Mk := boostMech (k := k' + 1) (4 * (d : ℝ) * α) T
    pmfExpect
        (Cslib.Probability.PMF.pi fun _ : Fin ((k' + 1) * n) => bernoulliProduct q hq.inUnitCube)
        (fun X => pmfExpect (Mk X) (fun r => fpScore q (X idx) r)) ≤
      4 * Real.sqrt (3 * (d : ℝ) * α) * ε + 38 * (d : ℝ) * α * δ.toReal := by
  classical
  intro k' Mk
  let k : ℕ := k' + 1
  let R : ℝ := 4 * (d : ℝ) * α
  let P := bernoulliProduct q hq.inUnitCube
  let μAll := Cslib.Probability.PMF.pi fun _ : Fin (k * n) => P
  let μB := Cslib.Probability.PMF.pi fun _ : Fin n => P
  let μT := μB.bind T
  let bi := finProdFinEquiv.symm idx
  let b : Fin k := bi.1
  let i : Fin n := bi.2
  have hbi : finProdFinEquiv (b, i) = idx := finProdFinEquiv.apply_symm_apply idx
  let badOther : Set (Fin k' → Fin d → ℝ) :=
    {v_other | ¬ (k' + 1 < 2 * (Finset.univ.filter fun j : Fin k' =>
      l1Dist (v_other j) q ≤ 2 * (d : ℝ) * α).card)}
  let Bfun (v_other : Fin k' → Fin d → ℝ) : ℝ :=
    if v_other ∈ badOther then (d : ℝ) else 18 * (d : ℝ) * α
  have hBfun_nonneg (v : Fin k' → Fin d → ℝ) : 0 ≤ Bfun v := by
    dsimp only [Bfun]; split_ifs <;> positivity
  have hBfun_le (v : Fin k' → Fin d → ℝ) : Bfun v ≤ (d : ℝ) := by
    dsimp only [Bfun]; split_ifs
    · exact le_rfl
    · rw [privateLBConst_eq] at hα_ub; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  let ρOtherX (X : Fin (k * n) → Fin d → Bool) : PMF (Fin k' → Fin d → ℝ) :=
    pmfPiFin fun j : Fin k' => T (batchSlice X (b.succAbove j))
  have hbatch_upd_same (X : Fin (k * n) → Fin d → Bool) (x' : Fin d → Bool) :
      batchSlice (Function.update X idx x') b = Function.update (batchSlice X b) i x' := by
    funext i'; unfold batchSlice
    by_cases hi : i' = i
    · subst hi; rw [hbi, Function.update_self, Function.update_self]
    · have hne : finProdFinEquiv (b, i') ≠ idx := by
        rw [← hbi]; intro h; exact hi (congrArg Prod.snd (finProdFinEquiv.injective h))
      rw [Function.update_of_ne hne, Function.update_of_ne hi]
  have hbatch_upd_other (X : Fin (k * n) → Fin d → Bool) (x' : Fin d → Bool) (j : Fin k') :
      batchSlice (Function.update X idx x') (b.succAbove j) = batchSlice X (b.succAbove j) := by
    funext i'; unfold batchSlice
    have hne : finProdFinEquiv (b.succAbove j, i') ≠ idx := by
      rw [← hbi]; intro h
      exact Fin.succAbove_ne b j (congrArg Prod.fst (finProdFinEquiv.injective h))
    rw [Function.update_of_ne hne]
  have hMk_split (X : Fin (k * n) → Fin d → Bool) :
      Mk X = (ρOtherX X).bind fun v_other =>
        (T (batchSlice X b)).map fun r_b => selectCenter R (insertSlot b r_b v_other) := by
    dsimp only [Mk, boostMech, ρOtherX]
    rw [pmfPiFin_split (fun s : Fin k => T (batchSlice X s)) b, PMF.map_bind]
    congr 1; funext v_other; rw [PMF.map_comp]; rfl
  have hMk_upd_split (X : Fin (k * n) → Fin d → Bool) (x' : Fin d → Bool) :
      Mk (Function.update X idx x') = (ρOtherX X).bind fun v_other =>
        (T (Function.update (batchSlice X b) i x')).map
          fun r_b => selectCenter R (insertSlot b r_b v_other) := by
    rw [hMk_split (Function.update X idx x'), hbatch_upd_same]
    have hρ_eq : ρOtherX (Function.update X idx x') = ρOtherX X := by
      dsimp only [ρOtherX]; congr 1; funext j; rw [hbatch_upd_other]
    rw [hρ_eq]
  have hsupp_inM (X : Fin (k * n) → Fin d → Bool) (Y : Fin n → Fin d → Bool)
      (v_other : Fin k' → Fin d → ℝ) (hv : v_other ∈ (ρOtherX X).support)
      (r : Fin d → ℝ)
      (hr : r ∈ ((T Y).map fun r_b => selectCenter R (insertSlot b r_b v_other)).support) :
      InMiddleCube d r := by
    rw [PMF.mem_support_map_iff] at hr; rcases hr with ⟨r_b, hr_b, rfl⟩
    rw [mem_support_pmfPiFin_iff] at hv
    exact selectCenter_inMiddleCube R
      (inMiddleCube_insertSlot b (hTRange Y r_b hr_b) fun j => hTRange _ (v_other j) (hv j))
  have hstep (X : Fin (k * n) → Fin d → Bool) (x' : Fin d → Bool) :
      pmfExpect (Mk X) (fun r => fpScore q (X idx) r) ≤
        Real.exp ε * pmfExpect (Mk (Function.update X idx x'))
            (fun r => max (fpScore q (X idx) r) 0) -
          Real.exp (-ε) * pmfExpect (Mk (Function.update X idx x'))
            (fun r => max (-fpScore q (X idx) r) 0) +
          (1 + Real.exp (-ε)) * pmfExpect (ρOtherX X) Bfun * δ.toReal := by
    let μ₁ (v_other : Fin k' → Fin d → ℝ) : PMF (Fin d → ℝ) :=
      (T (batchSlice X b)).map fun r_b => selectCenter R (insertSlot b r_b v_other)
    let ν₁ (v_other : Fin k' → Fin d → ℝ) : PMF (Fin d → ℝ) :=
      (T (Function.update (batchSlice X b) i x')).map
        fun r_b => selectCenter R (insertSlot b r_b v_other)
    have hcond (v_other : Fin k' → Fin d → ℝ) (hv : v_other ∈ (ρOtherX X).support) :
        pmfExpect (μ₁ v_other) (fun r => fpScore q (X idx) r) ≤
          Real.exp ε * pmfExpect (ν₁ v_other) (fun r => max (fpScore q (X idx) r) 0) -
            Real.exp (-ε) * pmfExpect (ν₁ v_other) (fun r => max (-fpScore q (X idx) r) 0) +
            (1 + Real.exp (-ε)) * Bfun v_other * δ.toReal := by
      have hadj : HammingAdjacent (batchSlice X b) (Function.update (batchSlice X b) i x') :=
        hammingAdjacent_update (batchSlice X b) i x'
      have hpostDP := post_processing_det hTDP
        (fun r_b => selectCenter R (insertSlot b r_b v_other))
      have hsupp_bdd (Y : Fin n → Fin d → Bool) (r : Fin d → ℝ)
          (hr : r ∈ ((T Y).map fun r_b => selectCenter R (insertSlot b r_b v_other)).support) :
          |fpScore q (X idx) r| ≤ Bfun v_other := by
        by_cases hbad : v_other ∈ badOther
        · dsimp only [Bfun]; rw [ite_eq_left hbad]
          exact abs_fpScore_le_card hq (hsupp_inM X Y v_other hv r hr) (X idx)
        · dsimp only [Bfun]; rw [ite_eq_right hbad]
          rw [PMF.mem_support_map_iff] at hr; rcases hr with ⟨r_b, _, rfl⟩
          have hmaj : k' + 1 < 2 * (Finset.univ.filter fun j : Fin k' =>
              l1Dist (v_other j) q ≤ 2 * (d : ℝ) * α).card := by simpa [badOther] using hbad
          have hl1 : l1Dist (selectCenter R (insertSlot b r_b v_other)) q ≤
              3 * (2 * (d : ℝ) * α) := by
            rw [show R = 2 * (2 * (d : ℝ) * α) by dsimp only [R]; ring]
            exact l1Dist_selectCenter_insertSlot_le b r_b hmaj
          have h3 := abs_fpScore_le_three_mul_l1Dist hq (X idx)
            (selectCenter R (insertSlot b r_b v_other))
          linarith
      exact dp_expect_sub_le_of_support_bdd hδ_top (hpostDP hadj) (hpostDP hadj.symm)
        (hBfun_nonneg v_other) (hsupp_bdd (batchSlice X b))
        (hsupp_bdd (Function.update (batchSlice X b) i x'))
    have hMkL : pmfExpect (Mk X) (fun r => fpScore q (X idx) r) =
        pmfExpect (ρOtherX X) (fun v_other =>
          pmfExpect (μ₁ v_other) (fun r => fpScore q (X idx) r)) := by
      rw [hMk_split]
      exact pmfExpect_bind_of_support_bdd (ρOtherX X) μ₁ (B := (d : ℝ)) (Nat.cast_nonneg d)
        (fun v hv r hr => abs_fpScore_le_card hq (hsupp_inM X _ v hv r hr) (X idx))
    have hMkP : pmfExpect (Mk (Function.update X idx x'))
          (fun r => max (fpScore q (X idx) r) 0) =
        pmfExpect (ρOtherX X) (fun v_other =>
          pmfExpect (ν₁ v_other) (fun r => max (fpScore q (X idx) r) 0)) := by
      rw [hMk_upd_split]
      exact pmfExpect_bind_of_support_bdd (ρOtherX X) ν₁ (B := (d : ℝ)) (Nat.cast_nonneg d)
        (fun v hv r hr => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le ((le_abs_self _).trans
            (abs_fpScore_le_card hq (hsupp_inM X _ v hv r hr) (X idx))) (Nat.cast_nonneg d))
    have hMkN : pmfExpect (Mk (Function.update X idx x'))
          (fun r => max (-fpScore q (X idx) r) 0) =
        pmfExpect (ρOtherX X) (fun v_other =>
          pmfExpect (ν₁ v_other) (fun r => max (-fpScore q (X idx) r) 0)) := by
      rw [hMk_upd_split]
      exact pmfExpect_bind_of_support_bdd (ρOtherX X) ν₁ (B := (d : ℝ)) (Nat.cast_nonneg d)
        (fun v hv r hr => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le ((neg_le_abs _).trans
            (abs_fpScore_le_card hq (hsupp_inM X _ v hv r hr) (X idx))) (Nat.cast_nonneg d))
    rw [hMkL, hMkP, hMkN]
    have hpos_bdd : ∀ v_other,
        |if v_other ∈ (ρOtherX X).support then
          pmfExpect (ν₁ v_other) (fun r => max (fpScore q (X idx) r) 0) else 0| ≤ (d : ℝ) := by
      intro v_other
      by_cases hv : v_other ∈ (ρOtherX X).support
      · rw [ite_eq_left hv, abs_of_nonneg (pmfExpect_nonneg _ fun _ => le_max_right _ _)]
        rw [pmfExpect_congr_support (ν₁ v_other)
          (g := fun r => if r ∈ (ν₁ v_other).support then max (fpScore q (X idx) r) 0 else 0)
          fun r hr => (ite_eq_left hr).symm]
        have hb : ∀ r, |if r ∈ (ν₁ v_other).support then max (fpScore q (X idx) r) 0 else 0| ≤
            (d : ℝ) := fun r => by
          by_cases hr : r ∈ (ν₁ v_other).support
          · rw [ite_eq_left hr, abs_of_nonneg (le_max_right _ _)]
            exact max_le ((le_abs_self _).trans
              (abs_fpScore_le_card hq (hsupp_inM X _ v_other hv r hr) (X idx))) (Nat.cast_nonneg d)
          · rw [ite_eq_right hr, abs_zero]; positivity
        exact pmfExpect_le_const _ hb fun r => (le_abs_self _).trans (hb r)
      · rw [ite_eq_right hv, abs_zero]; positivity
    have hneg_bdd : ∀ v_other,
        |if v_other ∈ (ρOtherX X).support then
          pmfExpect (ν₁ v_other) (fun r => max (-fpScore q (X idx) r) 0) else 0| ≤ (d : ℝ) := by
      intro v_other
      by_cases hv : v_other ∈ (ρOtherX X).support
      · rw [ite_eq_left hv, abs_of_nonneg (pmfExpect_nonneg _ fun _ => le_max_right _ _)]
        rw [pmfExpect_congr_support (ν₁ v_other)
          (g := fun r => if r ∈ (ν₁ v_other).support then max (-fpScore q (X idx) r) 0 else 0)
          fun r hr => (ite_eq_left hr).symm]
        have hb : ∀ r, |if r ∈ (ν₁ v_other).support then max (-fpScore q (X idx) r) 0 else 0| ≤
            (d : ℝ) := fun r => by
          by_cases hr : r ∈ (ν₁ v_other).support
          · rw [ite_eq_left hr, abs_of_nonneg (le_max_right _ _)]
            exact max_le ((neg_le_abs _).trans
              (abs_fpScore_le_card hq (hsupp_inM X _ v_other hv r hr) (X idx))) (Nat.cast_nonneg d)
          · rw [ite_eq_right hr, abs_zero]; positivity
        exact pmfExpect_le_const _ hb fun r => (le_abs_self _).trans (hb r)
      · rw [ite_eq_right hv, abs_zero]; positivity
    have hL_bdd : ∀ v_other,
        |if v_other ∈ (ρOtherX X).support then
          pmfExpect (μ₁ v_other) (fun r => fpScore q (X idx) r) else 0| ≤ (d : ℝ) := by
      intro v_other
      by_cases hv : v_other ∈ (ρOtherX X).support
      · rw [ite_eq_left hv]
        rw [pmfExpect_congr_support (μ₁ v_other)
          (g := fun r => if r ∈ (μ₁ v_other).support then fpScore q (X idx) r else 0)
          fun r hr => (ite_eq_left hr).symm]
        have hb : ∀ r, |if r ∈ (μ₁ v_other).support then fpScore q (X idx) r else 0| ≤ (d : ℝ) :=
          fun r => by
            by_cases hr : r ∈ (μ₁ v_other).support
            · rw [ite_eq_left hr]
              exact abs_fpScore_le_card hq (hsupp_inM X _ v_other hv r hr) (X idx)
            · rw [ite_eq_right hr, abs_zero]; positivity
        exact (abs_pmfExpect_le _ hb).trans
          (pmfExpect_le_const _ (fun r => by simpa [abs_abs] using hb r) hb)
      · rw [ite_eq_right hv, abs_zero]; positivity
    have hB_bdd : ∀ v_other,
        |(1 + Real.exp (-ε)) * δ.toReal * Bfun v_other| ≤
          (1 + Real.exp (-ε)) * δ.toReal * (d : ℝ) := fun v_other => by
      have hc0 : 0 ≤ (1 + Real.exp (-ε)) * δ.toReal := by positivity
      rw [abs_of_nonneg (mul_nonneg hc0 (hBfun_nonneg v_other))]
      exact mul_le_mul_of_nonneg_left (hBfun_le v_other) hc0
    rw [pmfExpect_congr_support (ρOtherX X)
          (g := fun v => if v ∈ (ρOtherX X).support then
            pmfExpect (μ₁ v) (fun r => fpScore q (X idx) r) else 0)
          fun _ hv => (ite_eq_left hv).symm,
        pmfExpect_congr_support (ρOtherX X)
          (g := fun v => if v ∈ (ρOtherX X).support then
            pmfExpect (ν₁ v) (fun r => max (fpScore q (X idx) r) 0) else 0)
          fun _ hv => (ite_eq_left hv).symm,
        pmfExpect_congr_support (ρOtherX X)
          (g := fun v => if v ∈ (ρOtherX X).support then
            pmfExpect (ν₁ v) (fun r => max (-fpScore q (X idx) r) 0) else 0)
          fun _ hv => (ite_eq_left hv).symm,
        show (1 + Real.exp (-ε)) * pmfExpect (ρOtherX X) Bfun * δ.toReal =
          ((1 + Real.exp (-ε)) * δ.toReal) * pmfExpect (ρOtherX X) Bfun by ring,
        ← pmfExpect_const_mul (ρOtherX X), ← pmfExpect_const_mul (ρOtherX X),
        ← pmfExpect_const_mul (ρOtherX X),
        ← pmfExpect_sub (ρOtherX X) (Bf := Real.exp ε * (d : ℝ)) (Bg := Real.exp (-ε) * (d : ℝ))
          (fun v => by
            rw [abs_mul, abs_of_pos (Real.exp_pos ε)]
            exact mul_le_mul_of_nonneg_left (hpos_bdd v) (Real.exp_pos ε).le)
          (fun v => by
            rw [abs_mul, abs_of_pos (Real.exp_pos (-ε))]
            exact mul_le_mul_of_nonneg_left (hneg_bdd v) (Real.exp_pos (-ε)).le),
        ← pmfExpect_add (ρOtherX X)
          (Bf := Real.exp ε * (d : ℝ) + Real.exp (-ε) * (d : ℝ))
          (Bg := (1 + Real.exp (-ε)) * δ.toReal * (d : ℝ))
          (fun v => by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_pos (Real.exp_pos ε)]
              exact mul_le_mul_of_nonneg_left (hpos_bdd v) (Real.exp_pos ε).le
            · rw [abs_mul, abs_of_pos (Real.exp_pos (-ε))]
              exact mul_le_mul_of_nonneg_left (hneg_bdd v) (Real.exp_pos (-ε)).le) hB_bdd]
    refine pmfExpect_mono (ρOtherX X) (Bf := (d : ℝ))
      (Bg := Real.exp ε * (d : ℝ) + Real.exp (-ε) * (d : ℝ) +
        (1 + Real.exp (-ε)) * δ.toReal * (d : ℝ))
      hL_bdd (fun v => by
        refine (abs_add_le _ _).trans (add_le_add ?_ (hB_bdd v))
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (Real.exp_pos ε)]
          exact mul_le_mul_of_nonneg_left (hpos_bdd v) (Real.exp_pos ε).le
        · rw [abs_mul, abs_of_pos (Real.exp_pos (-ε))]
          exact mul_le_mul_of_nonneg_left (hneg_bdd v) (Real.exp_pos (-ε)).le)
      fun v_other => by
        by_cases hv : v_other ∈ (ρOtherX X).support
        · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv]
          have hc := hcond v_other hv; linarith
        · rw [ite_eq_right hv, ite_eq_right hv, ite_eq_right hv]
          have h0 : 0 ≤ (1 + Real.exp (-ε)) * δ.toReal * Bfun v_other :=
            mul_nonneg (by positivity) (hBfun_nonneg v_other)
          linarith
  have havg :
      pmfExpect μAll (fun X => pmfExpect (Mk X) (fun r => fpScore q (X idx) r)) ≤
        Real.exp ε * (∑ Y : Fin (k * n) → Fin d → Bool, (μAll Y).toReal *
          (∑ y' : Fin d → Bool, (P y').toReal *
            pmfExpect (Mk Y) (fun r => max (fpScore q y' r) 0))) -
        Real.exp (-ε) * (∑ Y : Fin (k * n) → Fin d → Bool, (μAll Y).toReal *
          (∑ y' : Fin d → Bool, (P y').toReal *
            pmfExpect (Mk Y) (fun r => max (-fpScore q y' r) 0))) +
        (1 + Real.exp (-ε)) * δ.toReal *
          pmfExpect μAll (fun X => pmfExpect (ρOtherX X) Bfun) := by
    rw [pmfExpect_eq_sum]
    have hL :
        ∑ X : Fin (k * n) → Fin d → Bool, (μAll X).toReal *
            pmfExpect (Mk X) (fun r => fpScore q (X idx) r) =
          ∑ X : Fin (k * n) → Fin d → Bool, (μAll X).toReal *
            ∑ x' : Fin d → Bool, (P x').toReal *
              pmfExpect (Mk X) (fun r => fpScore q (X idx) r) := by
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    rw [hL]
    calc
      ∑ X : Fin (k * n) → Fin d → Bool, (μAll X).toReal *
          ∑ x' : Fin d → Bool, (P x').toReal *
            pmfExpect (Mk X) (fun r => fpScore q (X idx) r)
          ≤ ∑ X : Fin (k * n) → Fin d → Bool, (μAll X).toReal *
              ∑ x' : Fin d → Bool, (P x').toReal *
                (Real.exp ε * pmfExpect (Mk (Function.update X idx x'))
                    (fun r => max (fpScore q (X idx) r) 0) -
                  Real.exp (-ε) * pmfExpect (Mk (Function.update X idx x'))
                    (fun r => max (-fpScore q (X idx) r) 0) +
                  (1 + Real.exp (-ε)) * pmfExpect (ρOtherX X) Bfun * δ.toReal) :=
            Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hstep X x')
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      _ = Real.exp ε * (∑ X : Fin (k * n) → Fin d → Bool, (μAll X).toReal *
              ∑ x' : Fin d → Bool, (P x').toReal *
                pmfExpect (Mk (Function.update X idx x'))
                  (fun r => max (fpScore q (X idx) r) 0)) -
          Real.exp (-ε) * (∑ X : Fin (k * n) → Fin d → Bool, (μAll X).toReal *
              ∑ x' : Fin d → Bool, (P x').toReal *
                pmfExpect (Mk (Function.update X idx x'))
                  (fun r => max (-fpScore q (X idx) r) 0)) +
          (1 + Real.exp (-ε)) * δ.toReal *
            pmfExpect μAll (fun X => pmfExpect (ρOtherX X) Bfun) := by
            rw [pmfExpect_eq_sum]
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul, Finset.mul_sum]
            have hpull (c : ℝ) (G : (Fin (k * n) → Fin d → Bool) → (Fin d → Bool) → ℝ) :
                ∑ X : Fin (k * n) → Fin d → Bool, ∑ x' : Fin d → Bool,
                    (μAll X).toReal * ((P x').toReal * (c * G X x')) =
                  ∑ X : Fin (k * n) → Fin d → Bool, ∑ x' : Fin d → Bool,
                    c * ((μAll X).toReal * ((P x').toReal * G X x')) :=
              Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun x' _ => by ring
            have hpullB :
                ∑ X : Fin (k * n) → Fin d → Bool,
                    (μAll X).toReal *
                      ((1 + Real.exp (-ε)) * pmfExpect (ρOtherX X) Bfun * δ.toReal) =
                  ∑ X : Fin (k * n) → Fin d → Bool,
                    (1 + Real.exp (-ε)) * δ.toReal *
                      ((μAll X).toReal * pmfExpect (ρOtherX X) Bfun) :=
              Finset.sum_congr rfl fun X _ => by ring
            rw [hpull, hpull, hpullB]
      _ = _ := by
            rw [pi_resample_swap_expect P idx (fun Y y' =>
                  pmfExpect (Mk Y) (fun r => max (fpScore q y' r) 0)),
                pi_resample_swap_expect P idx (fun Y y' =>
                  pmfExpect (Mk Y) (fun r => max (-fpScore q y' r) 0))]
  have hMkRange := boostMech_inMiddleCube (k := k) R T hTRange
  rw [sum_pi_mul_sum_pmfExpect_fpScore Mk hMkRange hq (fun x => max x 0) (fun x hx => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans hx) (Nat.cast_nonneg d)),
      sum_pi_mul_sum_pmfExpect_fpScore Mk hMkRange hq (fun x => max (-x) 0) (fun x hx => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((neg_le_abs _).trans hx) (Nat.cast_nonneg d))] at havg
  have hmain := fpScore_indep_pos_neg_bound hq hε (μAll.bind Mk) fun r hr => by
    rw [PMF.mem_support_bind_iff] at hr; rcases hr with ⟨Y, _, hYr⟩; exact hMkRange Y r hYr
  rw [← fpExpectedMSE_of_inMiddleCube Mk hq] at hmain
  have hsqrt_le : Real.sqrt (fpExpectedMSE Mk q) ≤ Real.sqrt (3 * (d : ℝ) * α) :=
    Real.sqrt_le_sqrt (boostMech_mse_le hα0 hα_ub T hTRange hTProb q)
  have hB_exp : pmfExpect μAll (fun X => pmfExpect (ρOtherX X) Bfun) ≤ 19 * (d : ℝ) * α := by
    rw [← pmfExpect_bind_of_support_bdd μAll ρOtherX (B := (d : ℝ)) (Nat.cast_nonneg d)
      (fun _ _ v _ => by rw [abs_of_nonneg (hBfun_nonneg v)]; exact hBfun_le v)]
    rw [pi_bind_otherBatches P T b]
    let ρO := pmfPiFin fun _ : Fin k' => μT
    have hle_sum : pmfExpect ρO Bfun ≤
        pmfExpect ρO (fun v => 18 * (d : ℝ) * α + if v ∈ badOther then (d : ℝ) else 0) :=
      pmfExpect_mono ρO (Bf := (d : ℝ)) (Bg := 18 * (d : ℝ) * α + (d : ℝ))
        (fun v => by rw [abs_of_nonneg (hBfun_nonneg v)]; exact hBfun_le v)
        (fun v => by
          rw [abs_of_nonneg (by split_ifs <;> positivity)]
          split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) d])
        (fun v => by
          dsimp only [Bfun]
          split_ifs <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hα0.le])
    refine hle_sum.trans ?_
    rw [pmfExpect_add ρO (Bf := 18 * (d : ℝ) * α) (Bg := (d : ℝ))
      (fun _ => by rw [abs_of_nonneg (by positivity)])
      (fun v => by by_cases hv : v ∈ badOther <;> simp [hv]),
      pmfExpect_const, pmfExpect_ite_indicator]
    have htail := pmfPiFin_not_majority_le hα0 hα_ub μT q (hTProb q hq)
    have hmul_d : (d : ℝ) * (ρO.toOuterMeasure badOther).toReal ≤ (d : ℝ) * α :=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg d)
    linarith
  have hexp_neg_le : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hε.1])
  have hterm2 :
      (1 + Real.exp (-ε)) * δ.toReal * pmfExpect μAll (fun X => pmfExpect (ρOtherX X) Bfun) ≤
        38 * (d : ℝ) * α * δ.toReal := by
    have h1 : (1 + Real.exp (-ε)) * δ.toReal *
          pmfExpect μAll (fun X => pmfExpect (ρOtherX X) Bfun) ≤
        (1 + Real.exp (-ε)) * δ.toReal * (19 * (d : ℝ) * α) :=
      mul_le_mul_of_nonneg_left hB_exp (by positivity)
    have h2 : (1 + Real.exp (-ε)) * δ.toReal * (19 * (d : ℝ) * α) ≤
        2 * δ.toReal * (19 * (d : ℝ) * α) := by
      have hdαδ : 0 ≤ δ.toReal * (19 * (d : ℝ) * α) := by positivity
      nlinarith
    linarith
  nlinarith [hε.1]

/-! ### Corollary 3.5 -/

/-- Corollary 3.5, general mixing-weight form (`w ∈ [0, 1/2]`):
every proper `(ε, δ)`-DP learner on `H_{w, d}` with `0 < α ≤ C₁`, `ε ∈ [0, 1]`, `n * δ ≤ 1 / 8`,
and `Pr[d_TV(M(X), D_{w,d,p}) ≤ α] ≥ 9 / 10` for all `p ∈ [1/3, 2/3]^d` satisfies
`√d / 392 ≤ n * log(1 / α) * √α * ε`. -/
theorem private_lb_const_general {d n : ℕ} (hd : 2 ≤ d)
    {w α ε : ℝ} {δ : ℝ≥0∞} (hw : w ∈ Set.Icc (0 : ℝ) 1) (hw_half : w ≤ 1 / 2)
    (hα0 : 0 < α) (hα_ub : α ≤ privateLBConst)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ_top : δ ≠ ⊤) (hδ : (n : ℝ) * δ.toReal ≤ 1 / 8)
    (M : (Fin n → Sample d) → PMF (PMF (Sample d)))
    (hDP : IsHammingDP M ε δ)
    (hproper : ∀ X, ∀ μ ∈ (M X).support, μ ∈ trapdoorClass w hw d hd)
    (hProb : ∀ (p : Fin d → ℝ) (hp : InMiddleCube d p),
      ENNReal.ofReal (9 / 10) ≤
        ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
          trapdoorDist w hw (by omega) p hp.inUnitCube)).bind M).toOuterMeasure
          {μ | tvDistPMF μ (trapdoorDist w hw (by omega) p hp.inUnitCube) ≤ α}) :
    Real.sqrt (d : ℝ) / 392 ≤ (n : ℝ) * Real.log (1 / α) * Real.sqrt α * ε := by
  classical
  have hw1 : w < 1 := by linarith
  obtain ⟨hT0DP, _, _⟩ := reduction2_construct hd hw hw1 (α := α) M hDP hproper
  let T0 : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ) :=
    fun X => (preprocessDataset w hw (by omega) n X).bind fun Y => (M Y).map (extractMean w d)
  let T : (Fin n → Fin d → Bool) → PMF (Fin d → ℝ) :=
    fun X => (T0 X).map clampToThirdTwoThirds
  have hTDP : IsHammingDP T ε δ := post_processing_det hT0DP clampToThirdTwoThirds
  have hTRange : ∀ X, ∀ r ∈ (T X).support, InMiddleCube d r := by
    intro X r hr
    rw [PMF.mem_support_map_iff] at hr
    rcases hr with ⟨q, _, rfl⟩
    exact clampToThirdTwoThirds_inMiddleCube q
  have hTProb : ∀ (p : Fin d → ℝ) (hp : InMiddleCube d p),
      (9 / 10 : ℝ) ≤
        (((Cslib.Probability.PMF.pi (fun _ : Fin n =>
          bernoulliProduct p hp.inUnitCube)).bind T).toOuterMeasure
          {r | l1Dist r p ≤ 2 * (d : ℝ) * α}).toReal := by
    intro p hp
    have hred1 := reduction1_prob hd hw hw_half M hproper p hp.inUnitCube (hProb p hp)
    let μX := Cslib.Probability.PMF.pi fun _ : Fin n => bernoulliProduct p hp.inUnitCube
    have hlaw : μX.bind T =
        ((Cslib.Probability.PMF.pi fun _ : Fin n =>
          trapdoorDist w hw (by omega) p hp.inUnitCube).bind
          (fun Y => (M Y).map (extractMean w d))).map clampToThirdTwoThirds := by
      dsimp only [T, T0, μX]
      rw [← PMF.map_bind, ← PMF.bind_bind, pi_bernoulliProduct_bind_preprocessDataset]
    have hENN : ENNReal.ofReal (9 / 10) ≤
        (μX.bind T).toOuterMeasure {r | l1Dist r p ≤ 2 * (d : ℝ) * α} := by
      rw [hlaw, PMF.toOuterMeasure_map_apply]
      refine hred1.trans (MeasureTheory.measure_mono fun q hq => ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hq ⊢
      exact (l1Dist_clampToThirdTwoThirds_le q p hp).trans hq
    have hreal := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hENN
    rwa [ENNReal.toReal_ofReal (by norm_num)] at hreal
  let k' : ℕ := Nat.ceil (6 * Real.log (1 / α))
  let k : ℕ := k' + 1
  let R : ℝ := 4 * (d : ℝ) * α
  let Mk : (Fin (k * n) → Fin d → Bool) → PMF (Fin d → ℝ) := boostMech R T
  have hMkRange := boostMech_inMiddleCube (k := k) R T hTRange
  have hlog7 : (7 : ℝ) < Real.log (1 / α) := seven_lt_log_inv_of_le_const hα0 hα_ub
  have hk_lt : (k : ℝ) < 7 * Real.log (1 / α) := by
    have hceil : (k' : ℝ) < 6 * Real.log (1 / α) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hk_eq : (k : ℝ) = (k' : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have hMSE_Mk : ∀ p : Fin d → ℝ, fpExpectedMSE Mk p ≤ 3 * (d : ℝ) * α :=
    boostMech_mse_le hα0 hα_ub T hTRange hTProb
  have hScore_Mk : ∀ p : Fin d → ℝ,
      fpExpectedScore Mk p ≤
        (k : ℝ) * (n : ℝ) *
          (4 * Real.sqrt (3 * (d : ℝ) * α) * ε + 38 * (d : ℝ) * α * δ.toReal) := by
    intro p
    set q := clampToThirdTwoThirds p
    have hq := clampToThirdTwoThirds_inMiddleCube p
    rw [← fpExpectedScore_clampToThirdTwoThirds Mk p, fpExpectedScore_of_inMiddleCube Mk hq]
    let μAll := Cslib.Probability.PMF.pi fun _ : Fin (k * n) => bernoulliProduct q hq.inUnitCube
    have hsum_idx :
        pmfExpect μAll (fun X => pmfExpect (Mk X) (fun r => fpTotalScore q X r)) =
          ∑ idx : Fin (k * n),
            pmfExpect μAll (fun X => pmfExpect (Mk X) (fun r => fpScore q (X idx) r)) := by
      have hinner (X : Fin (k * n) → Fin d → Bool) :
          pmfExpect (Mk X) (fun r => fpTotalScore q X r) =
            ∑ idx : Fin (k * n), pmfExpect (Mk X) (fun r => fpScore q (X idx) r) := by
        simp_rw [fpTotalScore_eq_sum]
        rw [pmfExpect_congr_support (Mk X)
            (g := fun r => ∑ idx : Fin (k * n),
              if r ∈ (Mk X).support then fpScore q (X idx) r else 0)
            fun r hr => Finset.sum_congr rfl fun _ _ => (ite_eq_left hr).symm,
          pmfExpect_finset_sum (B := (d : ℝ)) _ _ _ (fun idx _ r => by
            by_cases hr : r ∈ (Mk X).support
            · rw [ite_eq_left hr]; exact abs_fpScore_le_card hq (hMkRange X r hr) (X idx)
            · rw [ite_eq_right hr, abs_zero]; positivity)]
        exact Finset.sum_congr rfl fun _ _ =>
          pmfExpect_congr_support (Mk X) fun r hr => ite_eq_left hr
      simp_rw [hinner, pmfExpect_eq_sum, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_idx]
    calc
      ∑ idx : Fin (k * n),
          pmfExpect μAll (fun X => pmfExpect (Mk X) (fun r => fpScore q (X idx) r))
          ≤ ∑ _idx : Fin (k * n),
              (4 * Real.sqrt (3 * (d : ℝ) * α) * ε + 38 * (d : ℝ) * α * δ.toReal) :=
            Finset.sum_le_sum fun idx _ =>
              boostMech_sample_score_ub hα0 hα_ub hε hδ_top T hTDP hTRange hTProb hq idx
      _ = (k : ℝ) * (n : ℝ) *
            (4 * Real.sqrt (3 * (d : ℝ) * α) * ε + 38 * (d : ℝ) * α * δ.toReal) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul]
  have hLB := fingerprinting_correlation_lb Mk hMkRange
  have hIntMSE : ∫ p, fpExpectedMSE Mk p ∂priorPi d ≤ 3 * (d : ℝ) * α := by
    have h := MeasureTheory.integral_mono (integrable_fpExpectedMSE Mk hMkRange)
      (integrable_const _) hMSE_Mk
    simpa [integral_const, probReal_univ] using h
  have hIntScore :
      ∫ p, fpExpectedScore Mk p ∂priorPi d ≤
        (k : ℝ) * (n : ℝ) *
          (4 * Real.sqrt (3 * (d : ℝ) * α) * ε + 38 * (d : ℝ) * α * δ.toReal) := by
    have h := MeasureTheory.integral_mono (integrable_fpExpectedScore Mk hMkRange)
      (integrable_const _) hScore_Mk
    simpa [integral_const, probReal_univ] using h
  have h540 : 180 * (3 * (d : ℝ) * α) ≤ (d : ℝ) / 4 := by
    rw [privateLBConst_eq] at hα_ub; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have h38k : 38 * (k : ℝ) * α ≤ 1 := by
    have h266 := log_inv_mul_le_of_le_const hα0 hα_ub
    have hmul : 38 * (k : ℝ) * α ≤ 38 * (7 * Real.log (1 / α)) * α := by nlinarith
    linarith
  have hδ_term : (k : ℝ) * (n : ℝ) * (38 * (d : ℝ) * α * δ.toReal) ≤ (d : ℝ) / 8 := by
    have hrew : (k : ℝ) * (n : ℝ) * (38 * (d : ℝ) * α * δ.toReal) =
        (38 * (k : ℝ) * α) * ((n : ℝ) * δ.toReal) * (d : ℝ) := by ring
    rw [hrew]
    have h1 : (38 * (k : ℝ) * α) * ((n : ℝ) * δ.toReal) ≤ 1 * (1 / 8 : ℝ) :=
      mul_le_mul h38k hδ (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg) zero_le_one
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hsqrt4 : 4 * Real.sqrt (3 * (d : ℝ) * α) ≤ 7 * Real.sqrt (d : ℝ) * Real.sqrt α := by
    have hsplit : Real.sqrt (3 * (d : ℝ) * α) =
        Real.sqrt 3 * Real.sqrt (d : ℝ) * Real.sqrt α := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity)]
    rw [hsplit]
    have h43 : 4 * Real.sqrt 3 ≤ 7 := by
      have : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_iff]; norm_num
      linarith
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (Real.sqrt_nonneg α)]
  have hmain_d : (d : ℝ) / 8 ≤
      49 * Real.log (1 / α) * (n : ℝ) * Real.sqrt (d : ℝ) * Real.sqrt α * ε := by
    have hstep1 : (d : ℝ) / 8 ≤ (k : ℝ) * (n : ℝ) * (4 * Real.sqrt (3 * (d : ℝ) * α) * ε) := by
      linarith
    have hstep2 : (k : ℝ) * (n : ℝ) * (4 * Real.sqrt (3 * (d : ℝ) * α) * ε) ≤
        (7 * Real.log (1 / α)) * (n : ℝ) * (7 * Real.sqrt (d : ℝ) * Real.sqrt α * ε) := by
      have h1 : (k : ℝ) * (n : ℝ) ≤ (7 * Real.log (1 / α)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hk_lt.le (Nat.cast_nonneg n)
      have h2 : 4 * Real.sqrt (3 * (d : ℝ) * α) * ε ≤
          7 * Real.sqrt (d : ℝ) * Real.sqrt α * ε :=
        mul_le_mul_of_nonneg_right hsqrt4 hε.1
      have h20 : 0 ≤ 4 * Real.sqrt (3 * (d : ℝ) * α) * ε :=
        mul_nonneg (by positivity) hε.1
      have h10 : 0 ≤ (7 * Real.log (1 / α)) * (n : ℝ) :=
        mul_nonneg (by linarith) (Nat.cast_nonneg n)
      exact mul_le_mul h1 h2 h20 h10
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hmul : Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) / 392) ≤
      Real.sqrt (d : ℝ) * ((n : ℝ) * Real.log (1 / α) * Real.sqrt α * ε) := by
    have hL : Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) / 392) = (d : ℝ) / 392 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt hd_pos.le]
    rw [hL]
    linarith
  exact le_of_mul_le_mul_left hmul hsqd_pos

/-- Corollary 3.5, explicit form for `H_{α/2, d}`:
for `d ≥ 2`, `0 < α ≤ C₁`, `0 < ε ≤ 1`, and `n * δ ≤ 1 / 8`, every proper `(ε, δ)`-DP learner on
`H_{α/2, d}` achieving TV error `≤ α` with probability `≥ 0.9` over `[1/3, 2/3]^d` requires
`n ≥ √d / (392 * log(1 / α) * √α * ε)`. -/
theorem private_lb_const {d n : ℕ} (hd : 2 ≤ d)
    {α ε : ℝ} {δ : ℝ≥0∞} (hα0 : 0 < α) (hα_ub : α ≤ privateLBConst)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ_top : δ ≠ ⊤) (hδ : (n : ℝ) * δ.toReal ≤ 1 / 8)
    (M : (Fin n → Sample d) → PMF (PMF (Sample d)))
    (hDP : IsHammingDP M ε δ)
    (hproper : ∀ X, ∀ μ ∈ (M X).support,
      μ ∈ trapdoorClass (α / 2) ⟨by linarith, by linarith [privateLBConst_le_half]⟩ d hd)
    (hProb : ∀ (p : Fin d → ℝ) (hp : InMiddleCube d p),
      ENNReal.ofReal (9 / 10) ≤
        ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
          trapdoorDist (α / 2) ⟨by linarith, by linarith [privateLBConst_le_half]⟩
            (by omega) p hp.inUnitCube)).bind M).toOuterMeasure
          {μ | tvDistPMF μ
            (trapdoorDist (α / 2) ⟨by linarith, by linarith [privateLBConst_le_half]⟩
              (by omega) p hp.inUnitCube) ≤ α}) :
    Real.sqrt (d : ℝ) / (392 * Real.log (1 / α) * Real.sqrt α * ε) ≤ (n : ℝ) := by
  have hw : α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [privateLBConst_le_half]⟩
  have hgen := private_lb_const_general hd hw (by linarith [privateLBConst_le_half]) hα0 hα_ub
    ⟨hε0.le, hε1⟩ hδ_top hδ M hDP hproper hProb
  have hlog_pos : 0 < Real.log (1 / α) :=
    lt_trans (by norm_num) (seven_lt_log_inv_of_le_const hα0 hα_ub)
  have hden_pos : 0 < 392 * Real.log (1 / α) * Real.sqrt α * ε := by positivity
  rw [div_le_iff₀ hden_pos]
  linarith

end Papers.arxiv_2402_00267
