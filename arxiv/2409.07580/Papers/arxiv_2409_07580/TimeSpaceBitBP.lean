module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07580.TimeSpaceSound
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Ring

/-!
# Bit-Level Branching Programs and Exact DP-to-PMF Equivalence (Section 6.4)

This module defines bit-level layered branching programs (`BitBP`), codeword flattening
(`flattenCodewords`, `ssrMultiWordFlat`), the width-bounded branching-program distinguisher class
(`SpaceBoundedBitBPAdmissible`), and proves the exact equivalence between the dynamic-programming
quantities `bpFullDist` / `bpNextBitSuccess` and the `PMF` sparse-LPN experiment for Section 6.4
of Ghentiyala and Guruswami, *New constructions of pseudorandom codes* (`arXiv:2409.07580`).

## Main definitions

* `Papers.arxiv_2409_07580.BitBP`, `BitBP.runPrefix`, `BitBP.runSuffix`, `BitBP.eval`:
  deterministic layered branching programs reading a bitstring one bit at a time.
* `Papers.arxiv_2409_07580.flattenCodewords`, `flattenEquiv`, `ssrMultiWordFlat`: row-major
  bitstring flattening of `q(n)` codewords of `ssrScheme`.
* `Papers.arxiv_2409_07580.SpaceBoundedBitBPAdmissible`: class of width-bounded branching
  program distinguishers on `q(n)` flattened codewords.
* `Papers.arxiv_2409_07580.singleNoisyLPN`: single sparse-LPN sample distribution.

## Main results

* `bpFullDist_eq_pmf`, `bpNextBitSuccess_eq_pmf`: exact equivalence between `bpFullDist` /
  `bpNextBitSuccess` and the `PMF` sparse-LPN experiment.
* `pi_fin_succ`, `pi_map_take`, `pi_overwrite_coord`, `runBitBlock_eq_runPrefix`: product-PMF and
  block-execution helpers used in the Section 6.4 next-bit reduction.
-/

public section

namespace Papers.arxiv_2409_07580

open Cslib Cslib.Crypto
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Bit-level layered branching programs and prefix/suffix decomposition -/

/-- Deterministic layered branching program of length `L` and width `W` reading bits `0, ..., L - 1`
sequentially and outputting a Boolean decision (`time-space.tex:138-163`). -/
structure BitBP (L W : ℕ) where
  /-- Initial vertex at layer `0`. -/
  init : Fin W
  /-- Deterministic bit-transition function from layer `i` state `v` on bit `b`. -/
  step : Fin L → Fin W → Bool → Fin W
  /-- Final Boolean decision label on layer-`L` vertices. -/
  out : Fin W → Bool

/-- Run `bp` from `bp.init` on the first `k ≤ L` bits of `x : Fin L → Bool`. -/
@[expose]
def BitBP.runPrefix {L W : ℕ} (bp : BitBP L W) (x : Fin L → Bool) : (k : ℕ) → k ≤ L → Fin W
  | 0, _ => bp.init
  | k + 1, hk => bp.step ⟨k, hk⟩ (bp.runPrefix x k (Nat.le_of_succ_le hk)) (x ⟨k, hk⟩)

/-- Run `bp` starting at state `v` from layer `start` up to layer `k` (`start ≤ k ≤ L`). -/
@[expose]
def BitBP.runSuffix {L W : ℕ} (bp : BitBP L W) (x : Fin L → Bool) (start : ℕ) (v : Fin W) :
    (k : ℕ) → start ≤ k → k ≤ L → Fin W
  | 0, _, _ => v
  | k + 1, _, hk =>
      if h : start ≤ k then
        bp.step ⟨k, hk⟩ (bp.runSuffix x start v k h (Nat.le_of_succ_le hk)) (x ⟨k, hk⟩)
      else v

/-- Output of `bp` after reading all `L` bits of `x`. -/
@[expose]
def BitBP.eval {L W : ℕ} (bp : BitBP L W) (x : Fin L → Bool) : Bool :=
  bp.out (bp.runPrefix x L le_rfl)

theorem BitBP.eval_eq_out {L W : ℕ} (bp : BitBP L W) (x : Fin L → Bool) :
    bp.eval x = bp.out (bp.runPrefix x L le_rfl) :=
  rfl

theorem BitBP.runSuffix_runPrefix {L W : ℕ} (bp : BitBP L W) (x : Fin L → Bool)
    (start : ℕ) (hstart : start ≤ L) :
    ∀ (k : ℕ) (hsk : start ≤ k) (hk : k ≤ L),
      bp.runSuffix x start (bp.runPrefix x start hstart) k hsk hk = bp.runPrefix x k hk := by
  intro k
  induction k with
  | zero =>
    intro hsk _
    have hs0 : start = 0 := by omega
    subst hs0; rfl
  | succ k ih =>
    intro hsk hk
    dsimp only [BitBP.runSuffix]
    by_cases h : start ≤ k
    · simp only [h, ↓reduceDIte]
      rw [ih h (Nat.le_of_succ_le hk)]; rfl
    · simp only [h, ↓reduceDIte]
      have hs : start = k + 1 := by omega
      subst hs; rfl

theorem BitBP.runPrefix_congr {L W : ℕ} (bp : BitBP L W) {x y : Fin L → Bool} :
    ∀ (k : ℕ) (hk : k ≤ L), (∀ j : Fin L, j.val < k → x j = y j) →
      bp.runPrefix x k hk = bp.runPrefix y k hk := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk hxy
    dsimp only [BitBP.runPrefix]
    rw [ih (Nat.le_of_succ_le hk) (fun j hj => hxy j (by omega)), hxy ⟨k, hk⟩ (Nat.lt_succ_self k)]

theorem BitBP.runSuffix_congr {L W : ℕ} (bp : BitBP L W) {x y : Fin L → Bool}
    (start : ℕ) (v : Fin W) :
    ∀ (k : ℕ) (hsk : start ≤ k) (hk : k ≤ L),
      (∀ j : Fin L, start ≤ j.val → j.val < k → x j = y j) →
      bp.runSuffix x start v k hsk hk = bp.runSuffix y start v k hsk hk := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro hsk hk hxy
    dsimp only [BitBP.runSuffix]
    by_cases h : start ≤ k
    · simp only [h, ↓reduceDIte]
      rw [ih h (Nat.le_of_succ_le hk) (fun j h1 h2 => hxy j h1 (by omega)),
        hxy ⟨k, hk⟩ h (Nat.lt_succ_self k)]
    · simp only [h, ↓reduceDIte]

/-- Flatten `q` codewords of length `L` into `Fin (q * L) → Bool` in row-major order. -/
@[expose]
def flattenCodewords {q L : ℕ} (xs : Fin q → Fin L → Bool) : Fin (q * L) → Bool :=
  fun i => xs (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Equivalence `(Fin q → Fin L → Bool) ≃ (Fin (q * L) → Bool)` via `flattenCodewords`. -/
@[expose]
def flattenEquiv (q L : ℕ) : (Fin q → Fin L → Bool) ≃ (Fin (q * L) → Bool) where
  toFun := flattenCodewords
  invFun x r j := x (finProdFinEquiv (r, j))
  left_inv xs := by
    funext r j
    simp [flattenCodewords]
  right_inv x := by
    funext i
    change x (finProdFinEquiv (finProdFinEquiv.symm i)) = x i
    rw [finProdFinEquiv.apply_symm_apply]

/-- Flattened `q`-codeword distribution of `ssrScheme`. -/
@[expose]
noncomputable def ssrMultiWordFlat (ℓ k' : ℕ → ℕ) (hℓ : ∀ n, ℓ n ≤ n)
    (ε : ℕ → ℝ≥0) (hε : ∀ n, ε n ≤ 1 / 2) (δ : ℝ) (q : ℕ → ℕ) (n : ℕ) :
    PMF (Fin (q n * (n + k' n)) → Bool) :=
  ((ssrScheme ℓ k' hℓ ε hε δ).multiSampleReal q n).map flattenCodewords

theorem ssrMultiWordFlat_eq_map (ℓ k' : ℕ → ℕ) (hℓ : ∀ n, ℓ n ≤ n)
    (ε : ℕ → ℝ≥0) (hε : ∀ n, ε n ≤ 1 / 2) (δ : ℝ) (q : ℕ → ℕ) (n : ℕ) :
    ssrMultiWordFlat ℓ k' hℓ ε hε δ q n =
      ((ssrScheme ℓ k' hℓ ε hε δ).multiSampleReal q n).map flattenCodewords :=
  rfl

/-- Width-`W(n)` bit-level branching program distinguisher class on `q(n)` codewords. -/
@[expose]
def SpaceBoundedBitBPAdmissible (codeLen q W : ℕ → ℕ)
    (A : ∀ n, (Fin (q n) → Fin (codeLen n) → Bool) → PMF Bool) : Prop :=
  ∃ D : ∀ n, BitBP (q n * codeLen n) (W n),
    ∀ n xs, A n xs = PMF.pure ((D n).eval (flattenCodewords xs))

/-! ### Exact equivalence between `LearningBP` DP (`bpFullDist`) and `PMF` sparse LPN -/

/-- One noisy sparse-LPN sample `(a, a · s ⊕ e)` with `a ← {0, 1}^n` and `e ← Ber(1/2 - ε)`. -/
@[expose]
noncomputable def singleNoisyLPN (n : ℕ) (ε : ℝ≥0) (hε : ε ≤ 1 / 2) (s : Fin n → Bool) :
    PMF ((Fin n → Bool) × Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun a =>
    (bernoulliPMF (ssrNoiseRate ε hε) (ssrNoiseRate_le_one ε hε)).map fun e =>
      (a, xor (boolInnerProd a s) e)

theorem singleNoisyLPN_eq_bind (n : ℕ) (ε : ℝ≥0) (hε : ε ≤ 1 / 2) (s : Fin n → Bool) :
    singleNoisyLPN n ε hε s =
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun a =>
        (bernoulliPMF (ssrNoiseRate ε hε) (ssrNoiseRate_le_one ε hε)).map fun e =>
          (a, xor (boolInnerProd a s) e) :=
  rfl

/-- Prefix execution of `bp : LearningBP A m W` on the first `k ≤ m` samples. -/
@[expose]
def LearningBP.runPrefix {A : Type*} {m W : ℕ} (bp : LearningBP A m W) :
    (k : ℕ) → k ≤ m → (Fin k → A × Bool) → Fin W
  | 0, _, _ => bp.init
  | k + 1, hk, samps =>
      bp.step ⟨k, hk⟩
        (bp.runPrefix k (Nat.le_of_succ_le hk) (Fin.init samps))
        (samps (Fin.last k)).1 (samps (Fin.last k)).2

theorem LearningBP.runPrefix_succ {A : Type*} {m W : ℕ} (bp : LearningBP A m W)
    {k : ℕ} (hk : k + 1 ≤ m) (samps : Fin (k + 1) → A × Bool) :
    bp.runPrefix (k + 1) hk samps =
      bp.step ⟨k, hk⟩
        (bp.runPrefix k (Nat.le_of_succ_le hk) (Fin.init samps))
        (samps (Fin.last k)).1 (samps (Fin.last k)).2 :=
  rfl

theorem LearningBP.runPrefix_eq_run {A : Type*} {m W : ℕ} (bp : LearningBP A m W)
    (samps : Fin m → A × Bool) :
    bp.runPrefix m le_rfl samps = bp.run samps := by
  have hrec : ∀ (k : ℕ) (hk : k ≤ m),
      bp.runPrefix k hk (fun i => samps ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
        bp.runStep samps k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      change bp.step ⟨k, hk⟩ (bp.runPrefix k (Nat.le_of_succ_le hk)
        (Fin.init fun i : Fin (k + 1) => samps ⟨i.val, lt_of_lt_of_le i.isLt hk⟩))
        (samps ⟨k, hk⟩).1 (samps ⟨k, hk⟩).2 =
        bp.step ⟨k, hk⟩ (bp.runStep samps k (Nat.le_of_succ_le hk))
        (samps ⟨k, hk⟩).1 (samps ⟨k, hk⟩).2
      rw [← ih (Nat.le_of_succ_le hk)]
      rfl
  exact hrec m le_rfl

private theorem noisyBitProb_eq_singleNoisyLPN {n ℓ : ℕ} {ε : ℝ≥0} (hε : ε ≤ 1 / 2)
    (a : Fin n → Bool) (s : ↥(hammingSphere ℓ n)) (b : Bool) :
    (1 / (Fintype.card (Fin n → Bool) : ℝ)) *
        noisyBitProb (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) a s b =
      (singleNoisyLPN n ε hε s.1 (a, b)).toReal := by
  have hber_eq : noisyBitProb (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) a s b =
      ((bernoulliPMF (ssrNoiseRate ε hε) (ssrNoiseRate_le_one ε hε)).map
        (fun e => xor (boolInnerProd a s.1) e) b).toReal := by
    rw [PMF.map_apply, tsum_bool]
    rw [noisyBitProb_eq_div, sparseParityMatrix_apply]
    have hε_le : (ε : ℝ) ≤ 1 / 2 := by exact_mod_cast hε
    have hsub : (1 - (ssrNoiseRate ε hε : ℝ≥0∞)).toReal = 1 / 2 + (ε : ℝ) := by
      rw [ENNReal.toReal_sub_of_le (by exact_mod_cast ssrNoiseRate_le_one ε hε) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.coe_toReal, ssrNoiseRate_coe]
      ring
    cases hb : boolInnerProd a s.1 <;> cases b <;>
      simp [bernoulliPMF_true, bernoulliPMF_false, ssrNoiseRate_coe, hsub] <;> ring
  rw [hber_eq, singleNoisyLPN, PMF.bind_apply, tsum_eq_single a]
  · rw [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, one_div]
    congr 2
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun e => ?_
    by_cases h : b = xor (boolInnerProd a s.1) e <;> simp [h]
  · intro a' ha'
    have h0 : ((bernoulliPMF (ssrNoiseRate ε hε) (ssrNoiseRate_le_one ε hε)).map
        fun e => (a', xor (boolInnerProd a' s.1) e)) (a, b) = 0 := by
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun e => by
        have hne : (a, b) ≠ (a', xor (boolInnerProd a' s.1) e) := fun h =>
          ha' (congrArg Prod.fst h).symm
        simp [hne]
    simp [h0]

theorem pi_fin_succ {α : Type*} [Finite α] (μ : PMF α) (k : ℕ) :
    (Cslib.Probability.PMF.pi fun _ : Fin (k + 1) => μ) =
      (Cslib.Probability.PMF.pi fun _ : Fin k => μ).bind fun xs =>
        μ.map fun last => Fin.snoc xs last := by
  ext f
  rw [Cslib.Probability.PMF.pi_apply, PMF.bind_apply, tsum_eq_single (Fin.init f)]
  · rw [Cslib.Probability.PMF.pi_apply, PMF.map_apply, tsum_eq_single (f (Fin.last k))]
    · simp only [Fin.snoc_init_self, ↓reduceIte, Fin.prod_univ_castSucc]
      rfl
    · intro x hx
      have hne : f ≠ Fin.snoc (Fin.init f) x := fun h => by
        have h1 := congrFun h (Fin.last k)
        simp only [Fin.snoc_last] at h1
        exact hx h1.symm
      simp [hne]
  · intro xs hxs
    have h0 : (μ.map fun last => Fin.snoc xs last) f = 0 := by
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun last => by
        have hne : f ≠ Fin.snoc xs last := fun h => by
          apply hxs
          funext i
          simpa [Fin.init, Fin.snoc_castSucc] using (congrFun h i.castSucc).symm
        simp [hne]
    simp [h0]

/-- Exact equality between the DP mass `bpFullDist` and the `PMF` joint probability of
`(bp.runPrefix k hk samps, s)` under uniform `s ← S_{ℓ, n}` and `k` i.i.d. `singleNoisyLPN`. -/
theorem bpFullDist_eq_pmf {n ℓ g W : ℕ} (hℓ : ℓ ≤ n) {ε : ℝ≥0} (hε : ε ≤ 1 / 2)
    (bp : LearningBP (Fin n → Bool) g W) :
    ∀ (k : ℕ) (hk : k ≤ g) (v : Fin W) (s : ↥(hammingSphere ℓ n)),
      bpFullDist bp (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) k hk v s =
        let : Nonempty ↥(hammingSphere ℓ n) := (hammingSphere_nonempty hℓ).to_subtype
        (((Cslib.Probability.PMF.uniformOfFintype ↥(hammingSphere ℓ n)).bind fun s' =>
            (Cslib.Probability.PMF.pi fun _ : Fin k => singleNoisyLPN n ε hε s'.1).map fun samps =>
              (bp.runPrefix k hk samps, s')) (v, s)).toReal := by
  have : Nonempty ↥(hammingSphere ℓ n) := (hammingSphere_nonempty hℓ).to_subtype
  intro k
  dsimp only
  induction k with
  | zero =>
    intro hk v s
    rw [bpFullDist_zero]
    rw [PMF.bind_apply, tsum_eq_single s]
    · rw [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_div]
      rw [PMF.map_apply, tsum_eq_single Fin.elim0]
      · have hpi1 : (Cslib.Probability.PMF.pi fun _ : Fin 0 => singleNoisyLPN n ε hε s.1)
            Fin.elim0 = 1 := by
          rw [Cslib.Probability.PMF.pi_apply]; simp
        rw [hpi1]
        by_cases hv : v = bp.init <;> simp [LearningBP.runPrefix, hv]
      · intro samps hsamps; exact absurd (Subsingleton.elim samps Fin.elim0) hsamps
    · intro s' hs'
      have h0 : ((Cslib.Probability.PMF.pi fun _ : Fin 0 => singleNoisyLPN n ε hε s'.1).map
          fun samps => (bp.runPrefix 0 hk samps, s')) (v, s) = 0 := by
        rw [PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun samps => by
          have hne : (v, s) ≠ (bp.runPrefix 0 hk samps, s') := fun h =>
            hs' (congrArg Prod.snd h).symm
          simp [hne]
      simp [h0]
  | succ k ih =>
    intro hk w s
    rw [bpFullDist_succ]
    simp_rw [ih (Nat.le_of_succ_le hk), noisyBitProb_eq_singleNoisyLPN hε]
    have hrec_pmf :
        ((Cslib.Probability.PMF.uniformOfFintype ↥(hammingSphere ℓ n)).bind fun s' =>
          (Cslib.Probability.PMF.pi fun _ : Fin (k + 1) => singleNoisyLPN n ε hε s'.1).map
            fun samps => (bp.runPrefix (k + 1) hk samps, s')) =
        ((Cslib.Probability.PMF.uniformOfFintype ↥(hammingSphere ℓ n)).bind fun s' =>
          (Cslib.Probability.PMF.pi fun _ : Fin k => singleNoisyLPN n ε hε s'.1).map
            fun samps => (bp.runPrefix k (Nat.le_of_succ_le hk) samps, s')).bind
          fun ⟨v, s'⟩ => (singleNoisyLPN n ε hε s'.1).map fun ab =>
            (bp.step ⟨k, hk⟩ v ab.1 ab.2, s') := by
      rw [PMF.bind_bind]
      congr 1; funext s'
      rw [pi_fin_succ, PMF.map_bind]
      simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
      congr 1; funext samps
      congr 1; funext ab
      simp only [LearningBP.runPrefix, Fin.init_snoc, Fin.snoc_last]
    rw [hrec_pmf, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
    have hterm : ∀ v : Fin W,
        (∑ s' : ↥(hammingSphere ℓ n),
          ((Cslib.Probability.PMF.uniformOfFintype ↥(hammingSphere ℓ n)).bind fun s'' =>
            (Cslib.Probability.PMF.pi fun _ : Fin k => singleNoisyLPN n ε hε s''.1).map
              fun samps => (bp.runPrefix k (Nat.le_of_succ_le hk) samps, s'')) (v, s') *
          ((singleNoisyLPN n ε hε s'.1).map fun ab =>
            (bp.step ⟨k, hk⟩ v ab.1 ab.2, s')) (w, s)) =
        ((Cslib.Probability.PMF.uniformOfFintype ↥(hammingSphere ℓ n)).bind fun s'' =>
          (Cslib.Probability.PMF.pi fun _ : Fin k => singleNoisyLPN n ε hε s''.1).map
            fun samps => (bp.runPrefix k (Nat.le_of_succ_le hk) samps, s'')) (v, s) *
        ∑ a : Fin n → Bool, ∑ b : Bool,
          if bp.step ⟨k, hk⟩ v a b = w then singleNoisyLPN n ε hε s.1 (a, b) else 0 := fun v => by
      rw [Finset.sum_eq_single s]
      · congr 1
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases hst : bp.step ⟨k, hk⟩ v a b = w
        · simp [hst]
        · simp [hst, Ne.symm hst]
      · intro s' _ hs'
        have h0 : ((singleNoisyLPN n ε hε s'.1).map fun ab =>
            (bp.step ⟨k, hk⟩ v ab.1 ab.2, s')) (w, s) = 0 := by
          rw [PMF.map_apply]
          exact tsum_eq_zero_iff.mpr fun ab => by
            have hne : (w, s) ≠ (bp.step ⟨k, hk⟩ v ab.1 ab.2, s') := fun h =>
              hs' (congrArg Prod.snd h).symm
            simp [hne]
        simp [h0]
      · intro hnot; exact absurd (Finset.mem_univ s) hnot
    simp_rw [hterm]
    rw [ENNReal.toReal_sum fun v _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.sum_ne_top.mpr fun a _ => ENNReal.sum_ne_top.mpr fun b _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun a _ => ENNReal.sum_ne_top.mpr fun b _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_sum fun b _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hst : bp.step ⟨k, hk⟩ v a b = w <;> simp [hst]

/-- Exact equality between `bpNextBitSuccess` and the `PMF` sparse-LPN next-bit prediction
probability under `s ← S_{ℓ, n}` and `g + 1` i.i.d. `singleNoisyLPN` samples. -/
theorem bpNextBitSuccess_eq_pmf {n ℓ g W : ℕ} (hℓ : ℓ ≤ n) {ε : ℝ≥0} (hε : ε ≤ 1 / 2)
    (bp : LearningBP (Fin n → Bool) g W) (pred : Fin W → (Fin n → Bool) → Bool) :
    bpNextBitSuccess bp (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) pred =
      (((Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
          (hammingSphere_nonempty hℓ)).bind fun s =>
        (Cslib.Probability.PMF.pi fun _ : Fin g => singleNoisyLPN n ε hε s).bind fun samps =>
          (singleNoisyLPN n ε hε s).map fun last =>
            decide (pred (bp.run samps) last.1 = last.2)) true).toReal := by
  have : Nonempty ↥(hammingSphere ℓ n) := (hammingSphere_nonempty hℓ).to_subtype
  have hsph_eq : Cslib.Probability.PMF.uniformOfFinset (hammingSphere ℓ n)
        (hammingSphere_nonempty hℓ) =
      (Cslib.Probability.PMF.uniformOfFintype ↥(hammingSphere ℓ n)).map Subtype.val := by
    ext x
    rw [Cslib.Probability.PMF.uniformOfFinset_apply, PMF.map_apply]
    by_cases hx : x ∈ hammingSphere ℓ n
    · rw [tsum_eq_single ⟨x, hx⟩]
      · rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_coe]
        simp [hx]
      · intro y hy
        have hne : x ≠ y.1 := fun h => hy (Subtype.ext h.symm)
        simp [hne]
    · simp only [hx, ↓reduceIte]
      symm
      exact tsum_eq_zero_iff.mpr fun y => by
        have hne : x ≠ y.1 := fun h => hx (h ▸ y.2)
        simp [hne]
  rw [hsph_eq, PMF.bind_map, bpNextBitSuccess_eq_sum]
  dsimp only [Function.comp_def]
  have hinner : ∀ (v : Fin W) (a : Fin n → Bool),
      (1 / (Fintype.card (Fin n → Bool) : ℝ)) *
          ∑ s : ↥(hammingSphere ℓ n),
            bpFullDist bp (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) g le_rfl v s *
              noisyBitProb (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) a s (pred v a) =
        ∑ s : ↥(hammingSphere ℓ n),
          bpFullDist bp (sparseParityMatrix ℓ n) (2 * (ε : ℝ)) g le_rfl v s *
            (singleNoisyLPN n ε hε s.1 (a, pred v a)).toReal := fun v a => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← noisyBitProb_eq_singleNoisyLPN hε]; ring
  simp_rw [hinner, bpFullDist_eq_pmf hℓ hε bp g le_rfl]
  have hlaw :
      ((Cslib.Probability.PMF.uniformOfFintype ↥(hammingSphere ℓ n)).bind fun s =>
        (Cslib.Probability.PMF.pi fun _ : Fin g => singleNoisyLPN n ε hε s.1).bind fun samps =>
          (singleNoisyLPN n ε hε s.1).map fun last =>
            decide (pred (bp.run samps) last.1 = last.2)) =
      ((Cslib.Probability.PMF.uniformOfFintype ↥(hammingSphere ℓ n)).bind fun s =>
        (Cslib.Probability.PMF.pi fun _ : Fin g => singleNoisyLPN n ε hε s.1).map fun samps =>
          (bp.runPrefix g le_rfl samps, s)).bind fun ⟨v, s⟩ =>
        (singleNoisyLPN n ε hε s.1).map fun last => decide (pred v last.1 = last.2) := by
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext s; congr 1; funext samps
    rw [bp.runPrefix_eq_run samps]
  rw [hlaw, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type,
    ENNReal.toReal_sum fun v _ => ENNReal.sum_ne_top.mpr fun s _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _), Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.toReal_mul, ← Finset.mul_sum]
  congr 1
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
    ENNReal.toReal_sum fun a _ => ENNReal.sum_ne_top.mpr fun b _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (pred v a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-! ### Product-PMF and block-execution helpers for Section 6.4 -/

/-- Restrict a function `f : Fin q → α` to its first `k ≤ q` coordinates. -/
@[expose]
def finTake {α : Type*} {q : ℕ} (k : ℕ) (hk : k ≤ q) (f : Fin q → α) : Fin k → α :=
  fun i => f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

theorem finTake_apply {α : Type*} {q k : ℕ} (hk : k ≤ q) (f : Fin q → α) (i : Fin k) :
    finTake k hk f i = f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ :=
  rfl

theorem pi_map_take {α : Type*} [Finite α] (μ : PMF α) {q k : ℕ} (hk : k ≤ q) :
    (Cslib.Probability.PMF.pi fun _ : Fin q => μ).map (finTake k hk) =
      Cslib.Probability.PMF.pi fun _ : Fin k => μ := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let φ : (Fin q → α) ≃ (Fin k → α) × (Fin (q - k) → α) :=
    { toFun := fun f =>
        (finTake k hk f, fun i => f ⟨k + i.val, by omega⟩)
      invFun := fun ⟨u, w⟩ i =>
        if h : i.val < k then u ⟨i.val, h⟩ else w ⟨i.val - k, by omega⟩
      left_inv := fun f => by
        funext i; dsimp only [finTake]; split_ifs with h
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨u, w⟩ => Prod.ext
        (funext fun i => by simp [finTake, i.isLt])
        (funext fun i => by
          have hnot : ¬ (k + i.val < k) := by omega
          simp [hnot]) }
  ext u
  rw [PMF.map_apply, tsum_fintype]
  conv_rhs => rw [Cslib.Probability.PMF.pi_apply]
  refine (Fintype.sum_equiv φ _
    (fun p : (Fin k → α) × (Fin (q - k) → α) =>
      if u = p.1 then (Cslib.Probability.PMF.pi fun _ : Fin q => μ) (φ.symm p) else 0)
    (fun f => by
      rw [φ.symm_apply_apply]; dsimp only [φ, Equiv.coe_fn_mk]
      by_cases h : u = finTake k hk f <;> simp [h])).trans ?_
  rw [Fintype.sum_prod_type]
  have h1 : ∀ u' : Fin k → α,
      (∑ w : Fin (q - k) → α,
        if u = u' then (Cslib.Probability.PMF.pi fun _ : Fin q => μ) (φ.symm (u', w)) else 0) =
      if u = u' then ∑ w : Fin (q - k) → α,
        (Cslib.Probability.PMF.pi fun _ : Fin q => μ) (φ.symm (u', w)) else 0 := fun u' => by
    by_cases hu : u = u' <;> simp [hu]
  simp_rw [h1]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hfact : ∀ w : Fin (q - k) → α,
      (Cslib.Probability.PMF.pi fun _ : Fin q => μ) (φ.symm (u, w)) =
        (∏ i : Fin k, μ (u i)) * ∏ i : Fin (q - k), μ (w i) := fun w => by
    rw [Cslib.Probability.PMF.pi_apply,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin q => i.val < k)]
    congr 1
    · refine Finset.prod_bij (fun i _ => ⟨i.val, by simp_all⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], Fin.ext rfl⟩)
        (fun i hi => by
          have hlt : i.val < k := (Finset.mem_filter.mp hi).2
          simp [φ, hlt])
    · refine Finset.prod_bij (fun i hi => ⟨i.val - k, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ h1 i₂ h2 h => by
          have hi1 := (Finset.mem_filter.mp h1).2
          have hi2 := (Finset.mem_filter.mp h2).2
          exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        (fun j _ => ⟨⟨k + j.val, by omega⟩, by simp, Fin.ext (by dsimp only; omega)⟩)
        (fun i hi => by
          have hge : ¬ i.val < k := (Finset.mem_filter.mp hi).2
          simp [φ, hge])
  simp_rw [hfact, ← Finset.mul_sum]
  have hsum1 : (∑ w : Fin (q - k) → α, ∏ i : Fin (q - k), μ (w i)) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun _ _ => ?_
    have h := μ.tsum_coe
    rwa [tsum_fintype] at h
  rw [hsum1, mul_one]

theorem pi_overwrite_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (μ : ∀ i, PMF (α i)) (j : ι) :
    (Cslib.Probability.PMF.pi μ).bind (fun f => (μ j).map (Function.update f j)) =
      Cslib.Probability.PMF.pi μ := by
  classical
  let : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  ext g
  rw [PMF.bind_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
  have hterm : ∀ f : ∀ i, α i,
      Cslib.Probability.PMF.pi μ f * ((μ j).map (Function.update f j) g) =
        if ∀ i, i ≠ j → f i = g i then
          μ j (f j) * (∏ i ∈ Finset.univ.erase j, μ i (g i)) * μ j (g j)
        else 0 := fun f => by
    by_cases hfg : ∀ i, i ≠ j → f i = g i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfg)]
      have hmap : ((μ j).map (Function.update f j) g) = μ j (g j) := by
        rw [PMF.map_apply, tsum_eq_single (g j)]
        · have heq : Function.update f j (g j) = g := by
            funext i
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, hfg i hij]
          simp [heq]
        · intro y hy
          have hne : g ≠ Function.update f j y := fun h => by
            have h1 := congrFun h j
            simp only [Function.update_self] at h1
            exact hy h1.symm
          simp [hne]
      rw [hmap, Cslib.Probability.PMF.pi_apply,
        ← Finset.mul_prod_erase Finset.univ (fun i => μ i (f i)) (Finset.mem_univ j)]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hfg i (Finset.mem_erase.mp hi).1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfg)]
      have h0 : ((μ j).map (Function.update f j) g) = 0 := by
        rw [PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun y => by
          have hne : g ≠ Function.update f j y := fun h => by
            apply hfg
            intro i hij
            simpa [hij] using (congrFun h i).symm
          simp [hne]
      simp [h0]
  simp_rw [hterm, ← Finset.sum_filter]
  have hbij : (∑ f ∈ Finset.univ.filter (fun f : ∀ i, α i => ∀ i, i ≠ j → f i = g i),
        μ j (f j) * (∏ i ∈ Finset.univ.erase j, μ i (g i)) * μ j (g j)) =
      ∑ y : α j, μ j y * (∏ i ∈ Finset.univ.erase j, μ i (g i)) * μ j (g j) := by
    refine Finset.sum_bij (fun f _ => f j) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro f₁ hf₁ f₂ hf₂ heq
      have h1 := (Finset.mem_filter.mp hf₁).2
      have h2 := (Finset.mem_filter.mp hf₂).2
      funext i
      by_cases hij : i = j
      · subst hij; exact heq
      · exact (h1 i hij).trans (h2 i hij).symm
    · intro y _
      refine ⟨Function.update g j y, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hij; simp [hij]
  rw [hbij, ← Finset.sum_mul, ← Finset.sum_mul]
  have hsum1 : ∑ y : α j, μ j y = 1 := by
    have h := (μ j).tsum_coe
    rwa [tsum_fintype] at h
  rw [hsum1, one_mul, mul_comm,
    Finset.mul_prod_erase Finset.univ (fun i => μ i (g i)) (Finset.mem_univ j)]

/-- Run `P : BitBP M W` for `r ≤ len` consecutive steps starting at offset `off`
(`off + len ≤ M`) on a bit vector `bits : Fin len → Bool`. -/
@[expose]
def runBitBlockStep {M W len : ℕ} (P : BitBP M W) (off : ℕ) (hoff : off + len ≤ M)
    (v : Fin W) (bits : Fin len → Bool) : (r : ℕ) → r ≤ len → Fin W
  | 0, _ => v
  | r + 1, hr =>
      P.step ⟨off + r, by omega⟩
        (runBitBlockStep P off hoff v bits r (Nat.le_of_succ_le hr)) (bits ⟨r, hr⟩)

/-- Run `P : BitBP M W` through `len` consecutive steps starting at offset `off` (`off + len ≤ M`)
on a bit vector `bits : Fin len → Bool`. -/
@[expose]
def runBitBlock {M W len : ℕ} (P : BitBP M W) (off : ℕ) (hoff : off + len ≤ M)
    (v : Fin W) (bits : Fin len → Bool) : Fin W :=
  runBitBlockStep P off hoff v bits len le_rfl

theorem runBitBlock_eq_runPrefix {M W len : ℕ} (P : BitBP M W) (x : Fin M → Bool)
    (off : ℕ) (hoff : off + len ≤ M) (bits : Fin len → Bool)
    (hagree : ∀ r : Fin len, bits r = x ⟨off + r.val, by omega⟩) :
    runBitBlock P off hoff (P.runPrefix x off (by omega)) bits =
      P.runPrefix x (off + len) hoff := by
  have hrec : ∀ (r : ℕ) (hr : r ≤ len),
      runBitBlockStep P off hoff (P.runPrefix x off (by omega)) bits r hr =
        P.runPrefix x (off + r) (by omega) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      dsimp only [runBitBlockStep]
      have hstep : P.runPrefix x (off + (r + 1)) (by omega) =
          P.step ⟨off + r, by omega⟩ (P.runPrefix x (off + r) (by omega))
            (x ⟨off + r, by omega⟩) := rfl
      rw [hstep, ih (Nat.le_of_succ_le hr), hagree ⟨r, hr⟩]
  exact hrec len le_rfl

end Papers.arxiv_2409_07580
