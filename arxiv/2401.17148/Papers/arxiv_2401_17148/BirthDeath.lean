module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Caputo, Florentin Münch, Justin
   Salez, "Entropy and curvature: Beyond the Peres-Tetali conjecture", arXiv:2401.17148,
   https://arxiv.org/abs/2401.17148, DOI: https://doi.org/10.1090/tran/9395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17148.CTMCIntertwining

/-!
# Birth and Death Processes (Section 3.1)

Formalization of Section 3.1 of Caputo, Münch, and Salez, *Entropy and curvature: beyond the
Peres-Tetali conjecture* (`arXiv:2401.17148`):

1. **Setup and reversibility**: `BDPSite`, `bdpGenerator`, `bdpStationary`,
   `bdp_isReversibleMeasure`, `bdp_vecMul_eq_zero`.
2. **Non-negative sectional curvature and entropic contraction**: monotone coupling
   `bdpPairGenerator`, `bdp_hasNonnegSectionalCurvature`, `bdpMaxDiff`, and Corollary 2
   (`bdp_relEntropy_le`).
3. **Decay estimates for `m(t)`**: Grönwall bound `bdpMaxDiff_le_exp` (with `bdpSpectralGap`) and
   hitting-time domination `bdpMaxDiff_le_hittingTimeTail` via `bdpTripleGenerator` and index
   reversal.

## Main declarations

* `Papers.arxiv_2401_17148.BDPSite`, `Papers.arxiv_2401_17148.bdpGenerator`,
  `Papers.arxiv_2401_17148.bdpStationary`, `Papers.arxiv_2401_17148.bdpMean`,
  `Papers.arxiv_2401_17148.bdpMaxDiff`, `Papers.arxiv_2401_17148.bdpSpectralGap`.
* `Papers.arxiv_2401_17148.bdp_isReversibleMeasure`,
  `Papers.arxiv_2401_17148.bdp_hasNonnegSectionalCurvature`,
  `Papers.arxiv_2401_17148.bdp_relEntropy_le`,
  `Papers.arxiv_2401_17148.bdpMaxDiff_le_exp`,
  `Papers.arxiv_2401_17148.bdpMaxDiff_le_hittingTimeTail`.

## Source correspondence

* Section 3.1 (`Birth and Death Processes`):
  * Eq. `(def:BDC)`: `bdpGenerator`, `bdpGenerator_mulVec`, `bdpStationary`,
    `bdp_isReversibleMeasure`.
  * Eq. `(assume:BDC)` and `(BDC:sectional)`: `bdp_hasNonnegSectionalCurvature`.
  * Corollary 2 (`co:BDC`): `bdpMaxDiff`, `bdp_relEntropy_le`.
  * Grönwall bound: `bdpSpectralGap`, `bdpMaxDiff_le_exp`.
  * Hitting-time bound: `bdpMaxDiff_le_hittingTimeTail`.

## Formalization Notes

None for Section 3.1.
-/

@[expose] public section

open scoped BigOperators Matrix Topology
open Finset ProbabilityTheory

namespace Papers.arxiv_2401_17148

section BirthAndDeath

private lemma ite_add_zero {α : Type*} [AddZeroClass α] (p : Prop) [Decidable p] (a b : α) :
    (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
  split_ifs <;> simp

private lemma sum_ite_proj_eq_ite {Z X : Type*} [Fintype Z] [DecidableEq Z] [DecidableEq X]
    (ϕ : Z → X) (x' : X) (t : Z) (r : ℝ) :
    (∑ v : Z, if ϕ v = x' then (if v = t then r else 0) else 0) =
      if ϕ t = x' then r else 0 := by
  rw [Finset.sum_eq_single t]
  · simp
  · intro v _ hv; simp [hv]
  · intro h; exact absurd (Finset.mem_univ t) h

/-- Type synonym for `{0, ..., n - 1}` equipped with the $\ell^1$ metric `|x - y|` on `ℝ`. -/
def BDPSite (n : ℕ) : Type := Fin n

namespace BDPSite

/-- Identity equivalence from `Fin n` to `BDPSite n`. -/
def toBDPSite {n : ℕ} : Fin n ≃ BDPSite n := Equiv.refl _

/-- Identity equivalence from `BDPSite n` to `Fin n`. -/
def ofBDPSite {n : ℕ} : BDPSite n ≃ Fin n := Equiv.refl _

@[simp]
lemma ofBDPSite_toBDPSite {n : ℕ} (x : Fin n) : ofBDPSite (toBDPSite x) = x := rfl

@[simp]
lemma toBDPSite_ofBDPSite {n : ℕ} (x : BDPSite n) : toBDPSite (ofBDPSite x) = x := rfl

instance {n : ℕ} : Fintype (BDPSite n) := inferInstanceAs (Fintype (Fin n))
instance {n : ℕ} : DecidableEq (BDPSite n) := inferInstanceAs (DecidableEq (Fin n))
instance {n : ℕ} [NeZero n] : Nonempty (BDPSite n) := inferInstanceAs (Nonempty (Fin n))

instance {n : ℕ} : Dist (BDPSite n) where
  dist x y := |((ofBDPSite x).1 : ℝ) - ((ofBDPSite y).1 : ℝ)|

lemma dist_eq {n : ℕ} (x y : BDPSite n) :
    dist x y = |((ofBDPSite x).1 : ℝ) - ((ofBDPSite y).1 : ℝ)| := rfl

instance {n : ℕ} : MetricSpace (BDPSite n) where
  dist_self x := by simp [dist_eq]
  dist_comm x y := by simp [dist_eq, abs_sub_comm]
  dist_triangle x y z := by simp only [dist_eq]; exact abs_sub_le _ _ _
  eq_of_dist_eq_zero {x y} h := by
    rw [dist_eq, abs_eq_zero, sub_eq_zero] at h
    exact ofBDPSite.injective (Fin.ext (Nat.cast_injective h))
  toUniformSpace := ⊥
  uniformity_dist := uniformity_dist_of_mem_uniformity _ _ fun s ↦ by
    constructor
    · refine fun hs ↦ ⟨1, zero_lt_one, fun {x y} hxy ↦ hs ?_⟩
      change |((ofBDPSite x).1 : ℝ) - ((ofBDPSite y).1 : ℝ)| < 1 at hxy
      have h' : |((ofBDPSite x).1 : ℤ) - (ofBDPSite y).1| < 1 := by exact_mod_cast hxy
      rw [abs_lt] at h'
      have hcast : ((ofBDPSite x).1 : ℤ) = (ofBDPSite y).1 := by omega
      exact ofBDPSite.injective (Fin.ext (Int.ofNat.inj hcast))
    · rintro ⟨_, hε, hs⟩ ⟨_, _⟩ rfl
      exact hs (by simpa [dist_eq] using hε)
  toBornology := ⟨⊥, bot_le⟩
  cobounded_sets := by
    ext s
    refine iff_of_true (Filter.mem_sets.mpr Filter.mem_bot) ⟨(n : ℝ), fun x _ y _ ↦ ?_⟩
    rw [dist_eq, abs_sub_le_iff]
    have hx : ((ofBDPSite x).1 : ℝ) < n := by exact_mod_cast (ofBDPSite x).2
    have hy : ((ofBDPSite y).1 : ℝ) < n := by exact_mod_cast (ofBDPSite y).2
    constructor <;> linarith

lemma isGeneratingSet_adjacent (n : ℕ) :
    IsGeneratingSet {p : BDPSite n × BDPSite n |
      (ofBDPSite p.2).1 = (ofBDPSite p.1).1 + 1 ∨
        (ofBDPSite p.1).1 = (ofBDPSite p.2).1 + 1} := by
  intro x y
  let m : ℕ := if (ofBDPSite x).1 ≤ (ofBDPSite y).1 then
    (ofBDPSite y).1 - (ofBDPSite x).1 else (ofBDPSite x).1 - (ofBDPSite y).1
  let γ : Fin (m + 1) → BDPSite n := fun i ↦
    if hxy : (ofBDPSite x).1 ≤ (ofBDPSite y).1 then
      toBDPSite ⟨(ofBDPSite x).1 + i.1, by
        have := (ofBDPSite y).2; have := i.2
        have hm : m = (ofBDPSite y).1 - (ofBDPSite x).1 := by simp [m, hxy]
        omega⟩
    else
      toBDPSite ⟨(ofBDPSite x).1 - i.1, by have := (ofBDPSite x).2; omega⟩
  refine ⟨m, γ, ?_, ?_, fun i ↦ ?_, ?_⟩
  · dsimp [γ]; split_ifs <;> rfl
  · dsimp [γ]; split_ifs with hxy
    · apply ofBDPSite.injective; apply Fin.ext
      have hm : m = (ofBDPSite y).1 - (ofBDPSite x).1 := by simp [m, hxy]
      simp [hm]; omega
    · apply ofBDPSite.injective; apply Fin.ext
      have hm : m = (ofBDPSite x).1 - (ofBDPSite y).1 := by simp [m, hxy]
      simp [hm]; omega
  · dsimp [γ]; split_ifs with hxy
    · left; simp; omega
    · right
      have hm : m = (ofBDPSite x).1 - (ofBDPSite y).1 := by simp [m, hxy]
      have hi : i.1 < m := i.2
      simp only [ofBDPSite_toBDPSite]
      omega
  · have hstep (i : Fin m) : dist (γ i.castSucc) (γ i.succ) = 1 := by
      rw [dist_eq]
      dsimp [γ]
      split_ifs with hxy
      · simp only [ofBDPSite_toBDPSite, Nat.cast_add, Nat.cast_one]
        rw [abs_sub_comm,
          show ((ofBDPSite x).1 : ℝ) + ((i.1 : ℝ) + 1) - ((ofBDPSite x).1 + (i.1 : ℝ)) = 1 by ring,
          abs_one]
      · have hm : m = (ofBDPSite x).1 - (ofBDPSite y).1 := by simp [m, hxy]
        have hi : i.1 < m := i.2
        have hnat : (ofBDPSite x).1 - i.1 = (ofBDPSite x).1 - (i.1 + 1) + 1 := by omega
        simp only [ofBDPSite_toBDPSite, hnat, Nat.cast_add, Nat.cast_one]
        rw [show ((((ofBDPSite x).1 - (i.1 + 1) : ℕ) : ℝ) + 1) -
          (((ofBDPSite x).1 - (i.1 + 1) : ℕ) : ℝ) = 1 by ring, abs_one]
    simp_rw [hstep, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, dist_eq]
    by_cases hxy : (ofBDPSite x).1 ≤ (ofBDPSite y).1
    · have hm : m = (ofBDPSite y).1 - (ofBDPSite x).1 := by simp [m, hxy]
      have hle : ((ofBDPSite x).1 : ℝ) ≤ ((ofBDPSite y).1 : ℝ) := by exact_mod_cast hxy
      rw [hm, Nat.cast_sub hxy, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    · have hm : m = (ofBDPSite x).1 - (ofBDPSite y).1 := by simp [m, hxy]
      have hle : (ofBDPSite y).1 ≤ (ofBDPSite x).1 := by omega
      have hleR : ((ofBDPSite y).1 : ℝ) ≤ ((ofBDPSite x).1 : ℝ) := by exact_mod_cast hle
      rw [hm, Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr hleR)]

end BDPSite

/-- Rightward neighbor on `Fin n`, clamped at `n - 1`. -/
def bdpStepUp {n : ℕ} (x : Fin n) : Fin n :=
  if h : x.1 + 1 < n then ⟨x.1 + 1, h⟩ else x

/-- Leftward neighbor on `Fin n`, clamped at `0`. -/
def bdpStepDown {n : ℕ} (x : Fin n) : Fin n :=
  if h : 0 < x.1 then ⟨x.1 - 1, by omega⟩ else x

lemma bdpStepUp_of_lt {n : ℕ} {x : Fin n} (h : x.1 + 1 < n) :
    bdpStepUp x = ⟨x.1 + 1, h⟩ := by
  simp [bdpStepUp, h]

lemma bdpStepUp_top {n : ℕ} {x : Fin n} (h : ¬ x.1 + 1 < n) :
    bdpStepUp x = x := by
  simp [bdpStepUp, h]

lemma bdpStepDown_of_pos {n : ℕ} {x : Fin n} (h : 0 < x.1) :
    bdpStepDown x = ⟨x.1 - 1, by omega⟩ := by
  simp [bdpStepDown, h]

lemma bdpStepDown_zero {n : ℕ} {x : Fin n} (h : x.1 = 0) :
    bdpStepDown x = x := by
  have hn : ¬ 0 < x.1 := by omega
  simp [bdpStepDown, hn]

/-- Off-diagonal transition rates of a birth–death process on `Fin n`. -/
def bdpOffDiag (n : ℕ) (qPlus qMinus : Fin n → ℝ) (x y : Fin n) : ℝ :=
  (if y = bdpStepUp x then qPlus x else 0) + (if y = bdpStepDown x then qMinus x else 0)

private lemma bdpOffDiag_nonneg {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqPlus_nn : ∀ x, 0 ≤ qPlus x) (hqMinus_nn : ∀ x, 0 ≤ qMinus x) (x y : Fin n) :
    0 ≤ bdpOffDiag n qPlus qMinus x y :=
  add_nonneg (by split_ifs <;> [exact hqPlus_nn x; exact le_rfl])
    (by split_ifs <;> [exact hqMinus_nn x; exact le_rfl])

/-- Birth–death Markov generator on `Fin n` with upward rates `qPlus` and downward rates `qMinus`.
-/
noncomputable def bdpGenerator (n : ℕ) (qPlus qMinus : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  jumpRateMatrix (bdpOffDiag n qPlus qMinus)

/-- Off-diagonal entry evaluation of `bdpGenerator`. -/
lemma bdpGenerator_of_ne (n : ℕ) (qPlus qMinus : Fin n → ℝ) {x y : Fin n} (hne : x ≠ y) :
    bdpGenerator n qPlus qMinus x y = bdpOffDiag n qPlus qMinus x y :=
  jumpRateMatrix_of_ne _ hne

/-- `bdpGenerator` has zero row sums without requiring rate signs. -/
lemma sum_bdpGenerator_row (n : ℕ) (qPlus qMinus : Fin n → ℝ) (x : Fin n) :
    ∑ y : Fin n, bdpGenerator n qPlus qMinus x y = 0 :=
  sum_jumpRateMatrix_row _ x

/-- `bdpGenerator n qPlus qMinus` is a Markov generator whenever rates are nonnegative. -/
lemma isMarkovGenerator_bdpGenerator {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqPlus_nn : ∀ x, 0 ≤ qPlus x) (hqMinus_nn : ∀ x, 0 ≤ qMinus x) :
    (bdpGenerator n qPlus qMinus).IsMarkovGenerator := by
  rw [bdpGenerator, Matrix.isMarkovGenerator_jumpRateMatrix_iff, hasNonnegOffDiag_iff]
  intro x y _
  exact bdpOffDiag_nonneg hqPlus_nn hqMinus_nn x y

/-- Action of `bdpGenerator` on observables `f : Fin n → ℝ`. -/
theorem bdpGenerator_mulVec {n : ℕ} {qPlus qMinus : Fin n → ℝ} (f : Fin n → ℝ) (x : Fin n) :
    (bdpGenerator n qPlus qMinus *ᵥ f) x =
      (if h : x.1 + 1 < n then qPlus x * (f ⟨x.1 + 1, h⟩ - f x) else 0) +
        (if h : 0 < x.1 then qMinus x * (f ⟨x.1 - 1, by omega⟩ - f x) else 0) := by
  have hlhs : (bdpGenerator n qPlus qMinus *ᵥ f) x =
      ∑ y : Fin n, bdpOffDiag n qPlus qMinus x y * (f y - f x) := by
    rw [Matrix.mulVec, dotProduct]
    have hrow : ∑ y : Fin n, bdpGenerator n qPlus qMinus x y * f x = 0 := by
      rw [← Finset.sum_mul, sum_bdpGenerator_row, zero_mul]
    have hswap : ∑ y : Fin n, (bdpGenerator n qPlus qMinus x y * f y -
        bdpGenerator n qPlus qMinus x y * f x) =
        ∑ y : Fin n, bdpGenerator n qPlus qMinus x y * (f y - f x) :=
      Finset.sum_congr rfl fun y _ ↦ by ring
    rw [← sub_zero (∑ y, bdpGenerator n qPlus qMinus x y * f y), ← hrow, ← Finset.sum_sub_distrib,
      hswap, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), sub_self, mul_zero, zero_add,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), sub_self, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [bdpGenerator_of_ne _ _ _ (Finset.ne_of_mem_erase hy).symm]
  rw [hlhs]
  simp only [bdpOffDiag, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  congr 1
  · by_cases h : x.1 + 1 < n
    · simp [bdpStepUp_of_lt h, h]
    · simp [bdpStepUp_top h, h]
  · by_cases h : 0 < x.1
    · simp [bdpStepDown_of_pos h, h]
    · have hx0 : x.1 = 0 := by omega
      simp [bdpStepDown_zero hx0, h]

/-- Unnormalized detailed-balance weight `∏_{k=0}^{x-1} qPlus k / qMinus (k + 1)` on `Fin n`. -/
noncomputable def bdpWeight (n : ℕ) (qPlus qMinus : Fin n → ℝ) (x : Fin n) : ℝ :=
  ∏ k : Fin x.1,
    qPlus ⟨k.1, k.2.trans x.2⟩ / qMinus ⟨k.1 + 1, (Nat.succ_le_of_lt k.2).trans_lt x.2⟩

/-- Canonical reversible probability distribution `bdpStationary n qPlus qMinus` on `Fin n`. -/
noncomputable def bdpStationary (n : ℕ) (qPlus qMinus : Fin n → ℝ) (x : Fin n) : ℝ :=
  bdpWeight n qPlus qMinus x / ∑ y : Fin n, bdpWeight n qPlus qMinus y

private lemma bdpWeight_succ {n : ℕ} (qPlus qMinus : Fin n → ℝ) {x y : Fin n} (hy : y.1 = x.1 + 1) :
    bdpWeight n qPlus qMinus y = bdpWeight n qPlus qMinus x * (qPlus x / qMinus y) := by
  dsimp [bdpWeight]
  have hprod : ∏ k : Fin y.1, qPlus ⟨k.1, k.2.trans y.2⟩ /
      qMinus ⟨k.1 + 1, (Nat.succ_le_of_lt k.2).trans_lt y.2⟩ =
      ∏ k : Fin (x.1 + 1), qPlus ⟨k.1, by have := k.2; have := x.2; omega⟩ /
        qMinus ⟨k.1 + 1, by have := k.2; have := y.2; omega⟩ :=
    Fintype.prod_equiv (Fin.castOrderIso hy).toEquiv _ _ fun _ ↦ rfl
  rw [hprod, Fin.prod_univ_castSucc]
  refine congrArg₂ (· * ·) rfl ?_
  exact congrArg₂ (· / ·) (congrArg qPlus (Fin.ext rfl)) (congrArg qMinus (Fin.ext hy.symm))

lemma bdpWeight_pos {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqPlus_pos : ∀ x : Fin n, x.1 + 1 < n → 0 < qPlus x)
    (hqMinus_pos : ∀ x : Fin n, 0 < x.1 → 0 < qMinus x) (x : Fin n) :
    0 < bdpWeight n qPlus qMinus x :=
  Finset.prod_pos fun k _ ↦
    div_pos (hqPlus_pos ⟨k.1, k.2.trans x.2⟩ (by dsimp; have := k.2; have := x.2; omega))
      (hqMinus_pos ⟨k.1 + 1, (Nat.succ_le_of_lt k.2).trans_lt x.2⟩ (by dsimp; omega))

/-- Positivity of `bdpStationary`. -/
lemma bdpStationary_pos {n : ℕ} [NeZero n] {qPlus qMinus : Fin n → ℝ}
    (hqPlus_pos : ∀ x : Fin n, x.1 + 1 < n → 0 < qPlus x)
    (hqMinus_pos : ∀ x : Fin n, 0 < x.1 → 0 < qMinus x) (x : Fin n) :
    0 < bdpStationary n qPlus qMinus x :=
  div_pos (bdpWeight_pos hqPlus_pos hqMinus_pos x)
    (Finset.sum_pos (fun y _ ↦ bdpWeight_pos hqPlus_pos hqMinus_pos y) Finset.univ_nonempty)

/-- `bdpStationary` is a probability distribution on `Fin n`. -/
lemma isProbDist_bdpStationary {n : ℕ} [NeZero n] {qPlus qMinus : Fin n → ℝ}
    (hqPlus_pos : ∀ x : Fin n, x.1 + 1 < n → 0 < qPlus x)
    (hqMinus_pos : ∀ x : Fin n, 0 < x.1 → 0 < qMinus x) :
    IsProbDist (bdpStationary n qPlus qMinus) := by
  have hsum_pos : 0 < ∑ y : Fin n, bdpWeight n qPlus qMinus y :=
    Finset.sum_pos (fun y _ ↦ bdpWeight_pos hqPlus_pos hqMinus_pos y) Finset.univ_nonempty
  refine ⟨fun x ↦ (bdpStationary_pos hqPlus_pos hqMinus_pos x).le, ?_⟩
  simp only [bdpStationary, ← Finset.sum_div, div_self hsum_pos.ne']

/-- Reversibility (detailed balance) of `bdpGenerator` with respect to `bdpStationary`. -/
theorem bdp_isReversibleMeasure {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqMinus_pos : ∀ x : Fin n, 0 < x.1 → 0 < qMinus x) :
    IsReversibleMeasure (bdpGenerator n qPlus qMinus) (bdpStationary n qPlus qMinus) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [bdpGenerator_of_ne _ _ _ hxy, bdpGenerator_of_ne _ _ _ (Ne.symm hxy)]
    by_cases hy : y.1 = x.1 + 1
    · have hy_ne : qMinus y ≠ 0 := (hqMinus_pos y (by omega)).ne'
      have hbw : bdpWeight n qPlus qMinus y * qMinus y = bdpWeight n qPlus qMinus x * qPlus x := by
        rw [bdpWeight_succ qPlus qMinus hy, mul_assoc, div_mul_cancel₀ _ hy_ne]
      have hup : bdpStepUp x = y := (bdpStepUp_of_lt (by omega)).trans (Fin.ext hy.symm)
      have hdn : bdpStepDown y = x :=
        (bdpStepDown_of_pos (by omega)).trans (Fin.ext (by dsimp; omega))
      have hL1 : bdpOffDiag n qPlus qMinus x y = qPlus x := by
        simp [bdpOffDiag, hup, show y ≠ bdpStepDown x from fun h ↦ by
          dsimp [bdpStepDown] at h; split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega]
      have hL2 : bdpOffDiag n qPlus qMinus y x = qMinus y := by
        simp [bdpOffDiag, hdn, show x ≠ bdpStepUp y from fun h ↦ by
          dsimp [bdpStepUp] at h; split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega]
      rw [hL1, hL2]
      dsimp [bdpStationary]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hbw]
    · by_cases hx : x.1 = y.1 + 1
      · have hx_ne : qMinus x ≠ 0 := (hqMinus_pos x (by omega)).ne'
        have hbw :
            bdpWeight n qPlus qMinus x * qMinus x = bdpWeight n qPlus qMinus y * qPlus y := by
          rw [bdpWeight_succ qPlus qMinus hx, mul_assoc, div_mul_cancel₀ _ hx_ne]
        have hup : bdpStepUp y = x := (bdpStepUp_of_lt (by omega)).trans (Fin.ext hx.symm)
        have hdn : bdpStepDown x = y :=
          (bdpStepDown_of_pos (by omega)).trans (Fin.ext (by dsimp; omega))
        have hL1 : bdpOffDiag n qPlus qMinus x y = qMinus x := by
          simp [bdpOffDiag, hdn, show y ≠ bdpStepUp x from fun h ↦ by
            dsimp [bdpStepUp] at h; split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega]
        have hL2 : bdpOffDiag n qPlus qMinus y x = qPlus y := by
          simp [bdpOffDiag, hup, show x ≠ bdpStepDown y from fun h ↦ by
            dsimp [bdpStepDown] at h; split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega]
        rw [hL1, hL2]
        dsimp [bdpStationary]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hbw]
      · have hL1 : bdpOffDiag n qPlus qMinus x y = 0 := by
          simp only [bdpOffDiag]
          rw [ite_eq_right_iff.mpr (fun h ↦ by
              dsimp [bdpStepUp] at h; split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega),
            ite_eq_right_iff.mpr (fun h ↦ by
              dsimp [bdpStepDown] at h; split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega),
            add_zero]
        have hL2 : bdpOffDiag n qPlus qMinus y x = 0 := by
          simp only [bdpOffDiag]
          rw [ite_eq_right_iff.mpr (fun h ↦ by
              dsimp [bdpStepUp] at h; split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega),
            ite_eq_right_iff.mpr (fun h ↦ by
              dsimp [bdpStepDown] at h; split_ifs at h <;> simp [Fin.ext_iff] at h <;> omega),
            add_zero]
        simp [hL1, hL2]

/-- Stationarity `π ᵥ* L = 0` for the birth–death generator. -/
lemma bdp_vecMul_eq_zero {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqMinus_pos : ∀ x : Fin n, 0 < x.1 → 0 < qMinus x) :
    bdpStationary n qPlus qMinus ᵥ* bdpGenerator n qPlus qMinus = 0 := by
  ext y
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  have hrev := bdp_isReversibleMeasure (qPlus := qPlus) hqMinus_pos
  calc
    ∑ x : Fin n, bdpStationary n qPlus qMinus x * bdpGenerator n qPlus qMinus x y
        = ∑ x : Fin n, bdpStationary n qPlus qMinus y * bdpGenerator n qPlus qMinus y x :=
          Finset.sum_congr rfl fun x _ ↦ hrev x y
    _ = bdpStationary n qPlus qMinus y * ∑ x : Fin n, bdpGenerator n qPlus qMinus y x := by
          rw [Finset.mul_sum]
    _ = 0 := by rw [sum_bdpGenerator_row, mul_zero]

private lemma bdp_nonneg_of_mono {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqMinus_zero : ∀ x : Fin n, x.1 = 0 → qMinus x = 0)
    (hqPlus_top : ∀ x : Fin n, x.1 + 1 = n → qPlus x = 0)
    (hMono : ∀ x y : Fin n, y.1 = x.1 + 1 → qPlus y ≤ qPlus x ∧ qMinus x ≤ qMinus y) :
    (∀ x : Fin n, 0 ≤ qPlus x) ∧ (∀ x : Fin n, 0 ≤ qMinus x) := by
  have hAnti : ∀ a b : Fin n, a.1 ≤ b.1 → qPlus b ≤ qPlus a ∧ qMinus a ≤ qMinus b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have heq : a = b := Fin.ext (by omega)
      subst heq; exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      let b' : Fin n := ⟨a.1 + d, by have := b.2; omega⟩
      have h1 := ih b' (by dsimp [b']; omega) rfl
      have h2 := hMono b' b (by dsimp [b']; omega)
      exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · let top : Fin n := ⟨n - 1, by have := x.2; omega⟩
    have hle := (hAnti x top (by dsimp [top]; have := x.2; omega)).1
    rwa [hqPlus_top top (by dsimp [top]; have := x.2; omega)] at hle
  · let bot : Fin n := ⟨0, by have := x.2; omega⟩
    have hle := (hAnti bot x (by dsimp [bot]; omega)).2
    rwa [hqMinus_zero bot rfl] at hle

/-- Off-diagonal transition rates for the monotone birth–death coupling on `Fin n × Fin n`. -/
def bdpPairOffDiag (n : ℕ) (qPlus qMinus : Fin n → ℝ) (u v : Fin n × Fin n) : ℝ :=
  if u.1 = u.2 then
    if v.1 = v.2 then bdpOffDiag n qPlus qMinus u.1 v.1 else 0
  else if u.2.1 = u.1.1 + 1 then
    (if v = (bdpStepUp u.1, bdpStepUp u.2) then qPlus u.2 else 0) +
    (if v = (u.2, u.2) then qPlus u.1 - qPlus u.2 else 0) +
    (if v = (bdpStepDown u.1, bdpStepDown u.2) then qMinus u.1 else 0) +
    (if v = (u.1, u.1) then qMinus u.2 - qMinus u.1 else 0)
  else
    (if v.2 = u.2 then bdpOffDiag n qPlus qMinus u.1 v.1 else 0) +
      (if v.1 = u.1 then bdpOffDiag n qPlus qMinus u.2 v.2 else 0)

/-- Monotone coupling generator on `Fin n × Fin n` for a birth–death process. -/
noncomputable def bdpPairGenerator (n : ℕ) (qPlus qMinus : Fin n → ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  jumpRateMatrix (bdpPairOffDiag n qPlus qMinus)

private lemma bdpPairGenerator_isMarkovGenerator {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqPlus_nn : ∀ x, 0 ≤ qPlus x) (hqMinus_nn : ∀ x, 0 ≤ qMinus x)
    (hMono : ∀ x y : Fin n, y.1 = x.1 + 1 → qPlus y ≤ qPlus x ∧ qMinus x ≤ qMinus y) :
    (bdpPairGenerator n qPlus qMinus).IsMarkovGenerator := by
  rw [bdpPairGenerator, Matrix.isMarkovGenerator_jumpRateMatrix_iff, hasNonnegOffDiag_iff]
  intro u v _
  dsimp [bdpPairOffDiag]
  by_cases h1 : u.1 = u.2
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact bdpOffDiag_nonneg hqPlus_nn hqMinus_nn u.2 v.1
    · exact le_rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : u.2.1 = u.1.1 + 1
    · simp only [h2, ↓reduceIte]
      have hM := hMono u.1 u.2 h2
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> split_ifs <;>
        first | exact hqPlus_nn _ | exact hqMinus_nn _ | linarith [hM.1, hM.2]
    · simp only [h2, ↓reduceIte]
      refine add_nonneg ?_ ?_
      · split_ifs
        · exact bdpOffDiag_nonneg hqPlus_nn hqMinus_nn u.1 v.1
        · exact le_rfl
      · split_ifs
        · exact bdpOffDiag_nonneg hqPlus_nn hqMinus_nn u.2 v.2
        · exact le_rfl

private lemma bdpPairGenerator_closed {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqMinus_zero : ∀ x : Fin n, x.1 = 0 → qMinus x = 0)
    (hqPlus_top : ∀ x : Fin n, x.1 + 1 = n → qPlus x = 0) :
    ∀ u ∈ {p : Fin n × Fin n | p.1 = p.2 ∨ p.2.1 = p.1.1 + 1},
      ∀ v ∉ {p : Fin n × Fin n | p.1 = p.2 ∨ p.2.1 = p.1.1 + 1},
      bdpPairGenerator n qPlus qMinus u v = 0 := by
  intro u hu v hv
  have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
  rw [bdpPairGenerator, jumpRateMatrix_of_ne _ hne]
  simp only [Set.mem_ofPred_eq, not_or] at hv
  rcases hu with hu1 | hu2
  · simp [bdpPairOffDiag, hu1, hv.1]
  · simp only [bdpPairOffDiag, show u.1 ≠ u.2 by omega, hu2, ↓reduceIte]
    have ht1 : (if v = (bdpStepUp u.1, bdpStepUp u.2) then qPlus u.2 else 0) = 0 := by
      split_ifs with h
      · by_cases htop : u.2.1 + 1 < n
        · exfalso; apply hv.2
          rw [h, bdpStepUp_of_lt (by have := u.2.2; omega), bdpStepUp_of_lt htop]
          dsimp; omega
        · exact hqPlus_top u.2 (by have := u.2.2; omega)
      · rfl
    have ht2 : (if v = (u.2, u.2) then qPlus u.1 - qPlus u.2 else 0) = 0 := by
      split_ifs with h <;> [exact absurd (by rw [h]) hv.1; rfl]
    have ht3 : (if v = (bdpStepDown u.1, bdpStepDown u.2) then qMinus u.1 else 0) = 0 := by
      split_ifs with h
      · by_cases hbot : 0 < u.1.1
        · exfalso; apply hv.2
          rw [h, bdpStepDown_of_pos hbot, bdpStepDown_of_pos (by omega)]; dsimp; omega
        · exact hqMinus_zero u.1 (by omega)
      · rfl
    have ht4 : (if v = (u.1, u.1) then qMinus u.2 - qMinus u.1 else 0) = 0 := by
      split_ifs with h <;> [exact absurd (by rw [h]) hv.1; rfl]
    rw [ht1, ht2, ht3, ht4, add_zero, add_zero, add_zero]

private lemma bdpPairGenerator_intertwine (n : ℕ) (qPlus qMinus : Fin n → ℝ) :
    bdpPairGenerator n qPlus qMinus * detKernel (R := ℝ) Prod.fst =
      detKernel (R := ℝ) Prod.fst * bdpGenerator n qPlus qMinus ∧
    bdpPairGenerator n qPlus qMinus * detKernel (R := ℝ) Prod.snd =
      detKernel (R := ℝ) Prod.snd * bdpGenerator n qPlus qMinus := by
  refine ⟨detKernel_eq_of_offDiag Prod.fst (sum_jumpRateMatrix_row _) (sum_bdpGenerator_row _ _ _)
      fun u x' hx' ↦ ?_,
    detKernel_eq_of_offDiag Prod.snd (sum_jumpRateMatrix_row _) (sum_bdpGenerator_row _ _ _)
      fun u y' hy' ↦ ?_⟩
  · have hsum : (∑ v : Fin n × Fin n,
        if v.1 = x' then bdpPairGenerator n qPlus qMinus u v else 0) =
        ∑ v : Fin n × Fin n, if v.1 = x' then bdpPairOffDiag n qPlus qMinus u v else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with hv
        · exact jumpRateMatrix_of_ne _ (fun h ↦ hx' (by rw [h, hv]))
        · rfl
    rw [hsum, bdpGenerator_of_ne _ _ _ hx'.symm]
    by_cases heq : u.1 = u.2
    · simp only [bdpPairOffDiag, heq, ↓reduceIte]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x'
        (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single x' (fun _ _ hb ↦ by simp [hb.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · by_cases hadj : u.2.1 = u.1.1 + 1
      · have hup : bdpStepUp u.1 = u.2 :=
          (bdpStepUp_of_lt (by have := u.2.2; omega)).trans (Fin.ext hadj.symm)
        simp only [bdpPairOffDiag, heq, hadj, ↓reduceIte, ite_add_zero, Finset.sum_add_distrib,
          sum_ite_proj_eq_ite Prod.fst x']
        simp only [hup, hx'.symm, ↓reduceIte, add_zero, eq_comm (b := x')]
        dsimp [bdpOffDiag]; rw [hup]; split_ifs <;> ring
      · simp only [bdpPairOffDiag, heq, hadj, ↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x'
          (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, hx', add_zero]
        rw [Finset.sum_eq_single u.2 (fun _ _ hb ↦ by simp [hb])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
  · have hsum : (∑ v : Fin n × Fin n,
        if v.2 = y' then bdpPairGenerator n qPlus qMinus u v else 0) =
        ∑ v : Fin n × Fin n, if v.2 = y' then bdpPairOffDiag n qPlus qMinus u v else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with hv
        · exact jumpRateMatrix_of_ne _ (fun h ↦ hy' (by rw [h, hv]))
        · rfl
    rw [hsum, bdpGenerator_of_ne _ _ _ hy'.symm]
    by_cases heq : u.1 = u.2
    · simp only [bdpPairOffDiag, heq, ↓reduceIte]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y'
        (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single y' (fun _ _ ha ↦ by simp [ha])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · by_cases hadj : u.2.1 = u.1.1 + 1
      · have hdn : bdpStepDown u.2 = u.1 :=
          (bdpStepDown_of_pos (by omega)).trans (Fin.ext (by dsimp; omega))
        simp only [bdpPairOffDiag, heq, hadj, ↓reduceIte, ite_add_zero, Finset.sum_add_distrib,
          sum_ite_proj_eq_ite Prod.snd y']
        simp only [hdn, hy'.symm, ↓reduceIte, add_zero, eq_comm (b := y')]
        dsimp [bdpOffDiag]; rw [hdn]; split_ifs <;> ring
      · simp only [bdpPairOffDiag, heq, hadj, ↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y'
          (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, hy', zero_add]
        rw [Finset.sum_eq_single u.1 (fun _ _ ha ↦ by simp [ha])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp

/-- Non-negative sectional curvature of a monotone birth–death semigroup on `BDPSite n`. -/
theorem bdp_hasNonnegSectionalCurvature {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqMinus_zero : ∀ x : Fin n, x.1 = 0 → qMinus x = 0)
    (hqPlus_top : ∀ x : Fin n, x.1 + 1 = n → qPlus x = 0)
    (hMono : ∀ x y : Fin n, y.1 = x.1 + 1 → qPlus y ≤ qPlus x ∧ qMinus x ≤ qMinus y)
    {t : ℝ} (ht : 0 ≤ t) :
    HasNonnegSectionalCurvature
      (NormedSpace.exp (t • bdpGenerator n qPlus qMinus) : Matrix (BDPSite n) (BDPSite n) ℝ) := by
  have ⟨hqPlus_nn, hqMinus_nn⟩ := bdp_nonneg_of_mono hqMinus_zero hqPlus_top hMono
  let L := bdpGenerator n qPlus qMinus
  have hQ := bdpPairGenerator_isMarkovGenerator hqPlus_nn hqMinus_nn hMono
  have hL := isMarkovGenerator_bdpGenerator hqPlus_nn hqMinus_nn
  have hInt := bdpPairGenerator_intertwine n qPlus qMinus
  have hPt : IsStochasticMatrix (NormedSpace.exp (t • L) : Matrix (BDPSite n) (BDPSite n) ℝ) :=
    Matrix.isStochasticMatrix_exp_smul hL ht
  refine hasNonnegSectionalCurvature_of_isGeneratingSet hPt (BDPSite.isGeneratingSet_adjacent n)
    fun x y hxy ↦ ?_
  let S : Set (Fin n × Fin n) := {p | p.1 = p.2 ∨ p.2.1 = p.1.1 + 1}
  have hstep : ∀ {a b : Fin n} (hab : b.1 = a.1 + 1),
      (∀ z' ∈ S, dist (BDPSite.toBDPSite z'.1) (BDPSite.toBDPSite z'.2) ≤ 1) ∧
      dist (BDPSite.toBDPSite a) (BDPSite.toBDPSite b) = 1 := fun {a b} hab ↦ by
    refine ⟨fun z' hz' ↦ ?_, ?_⟩
    · rw [BDPSite.dist_eq, BDPSite.ofBDPSite_toBDPSite, BDPSite.ofBDPSite_toBDPSite]
      rcases hz' with he | he
      · simp [he]
      · have h1 : ((z'.2.1 : ℝ) - (z'.1.1 : ℝ)) = 1 := by
          exact_mod_cast (by omega : (z'.2.1 : ℤ) - z'.1.1 = 1)
        rw [abs_sub_comm, h1, abs_one]
    · rw [BDPSite.dist_eq, BDPSite.ofBDPSite_toBDPSite, BDPSite.ofBDPSite_toBDPSite, abs_sub_comm]
      have h1 : ((b.1 : ℝ) - (a.1 : ℝ)) = 1 := by
        exact_mod_cast (by omega : (b.1 : ℤ) - a.1 = 1)
      rw [h1, abs_one]
  rcases hxy with hxy1 | hxy2
  · dsimp only at hxy1
    let z : Fin n × Fin n := (BDPSite.ofBDPSite x, BDPSite.ofBDPSite y)
    refine ⟨pushforwardCoupling (bdpPairGenerator n qPlus qMinus)
        (fun p ↦ BDPSite.toBDPSite p.1) (fun p ↦ BDPSite.toBDPSite p.2) z t,
      exp_smul_coupling_of_intertwine hQ
        (fun p ↦ BDPSite.toBDPSite p.1) (fun p ↦ BDPSite.toBDPSite p.2) hInt.1 hInt.2 z ht,
      fun x' y' hgt ↦ ?_⟩
    simp only [pushforwardCoupling_apply]
    refine Finset.sum_eq_zero fun z' _ ↦ ?_
    split_ifs with hp
    · by_cases hz' : z' ∈ S
      · exfalso
        have h1 := (hstep hxy1).1 z' hz'
        have h2 := (hstep hxy1).2
        simp only [BDPSite.toBDPSite_ofBDPSite] at h2
        rw [hp.1, hp.2] at h1
        change dist x y < dist x' y' at hgt
        linarith
      · exact exp_smul_apply_eq_zero_of_closed (bdpPairGenerator_closed hqMinus_zero hqPlus_top)
          (Or.inr hxy1) hz' t
    · rfl
  · dsimp only at hxy2
    let z : Fin n × Fin n := (BDPSite.ofBDPSite y, BDPSite.ofBDPSite x)
    refine ⟨pushforwardCoupling (bdpPairGenerator n qPlus qMinus)
        (fun p ↦ BDPSite.toBDPSite p.2) (fun p ↦ BDPSite.toBDPSite p.1) z t,
      exp_smul_coupling_of_intertwine hQ
        (fun p ↦ BDPSite.toBDPSite p.2) (fun p ↦ BDPSite.toBDPSite p.1) hInt.2 hInt.1 z ht,
      fun x' y' hgt ↦ ?_⟩
    simp only [pushforwardCoupling_apply]
    refine Finset.sum_eq_zero fun z' _ ↦ ?_
    split_ifs with hp
    · by_cases hz' : z' ∈ S
      · exfalso
        have h1 := (hstep hxy2).1 z' hz'
        have h2 := (hstep hxy2).2
        simp only [BDPSite.toBDPSite_ofBDPSite] at h2
        rw [dist_comm] at h1 h2
        rw [hp.1, hp.2] at h1
        change dist x y < dist x' y' at hgt
        linarith
      · exact exp_smul_apply_eq_zero_of_closed (bdpPairGenerator_closed hqMinus_zero hqPlus_top)
          (Or.inr hxy2) hz' t
    · rfl

/-- Expected position $\mathbb{E}_x[X_t]$ at time `t` of the birth–death process starting at
`x`. -/
noncomputable def bdpMean (n : ℕ) (qPlus qMinus : Fin n → ℝ) (t : ℝ) (x : Fin n) : ℝ :=
  (NormedSpace.exp (t • bdpGenerator n qPlus qMinus) *ᵥ fun z : Fin n ↦ (z.1 : ℝ)) x

/-- Maximal adjacent mean difference $\mathrm{m}(t) = \max_{0 \le x < n - 1} (\mathbb{E}_{x+1}[X_t]
- \mathbb{E}_x[X_t])$, returning `0` when `n ≤ 1`. -/
noncomputable def bdpMaxDiff (n : ℕ) (qPlus qMinus : Fin n → ℝ) (t : ℝ) : ℝ :=
  if hn : 2 ≤ n then
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun x : Fin (n - 1) ↦
      bdpMean n qPlus qMinus t ⟨x.1 + 1, by omega⟩ - bdpMean n qPlus qMinus t ⟨x.1, by omega⟩
  else 0

private lemma sum_exp_pullback {Z X : Type*} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    {Q : Matrix Z Z ℝ} {L : Matrix X X ℝ} (ϕ : Z → X)
    (hInt : Q * detKernel (R := ℝ) ϕ = detKernel (R := ℝ) ϕ * L) (f : X → ℝ) (z : Z) (t : ℝ) :
    (NormedSpace.exp (t • L) *ᵥ f) (ϕ z) =
      ∑ z' : Z, NormedSpace.exp (t • Q) z z' * f (ϕ z') := by
  simp only [Matrix.mulVec, dotProduct]
  calc
    ∑ x' : X, NormedSpace.exp (t • L) (ϕ z) x' * f x'
        = ∑ x' : X, (∑ z' : Z, if ϕ z' = x' then
            NormedSpace.exp (t • Q) z z' * f (ϕ z') else 0) :=
          Finset.sum_congr rfl fun x' _ ↦ by
            rw [← sum_exp_smul_fiber_eq ϕ hInt z x' t, Finset.sum_mul]
            exact Finset.sum_congr rfl fun z' _ ↦ by split_ifs with h <;> [rw [h]; simp]
    _ = ∑ z' : Z, NormedSpace.exp (t • Q) z z' * f (ϕ z') := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z' _ ↦ by simp

private lemma bdpMean_diff_eq_sum (n : ℕ) (qPlus qMinus : Fin n → ℝ) (t : ℝ) (x y : Fin n) :
    bdpMean n qPlus qMinus t y - bdpMean n qPlus qMinus t x =
      ∑ z' : Fin n × Fin n,
        NormedSpace.exp (t • bdpPairGenerator n qPlus qMinus) (x, y) z' *
          ((z'.2.1 : ℝ) - (z'.1.1 : ℝ)) := by
  have hInt := bdpPairGenerator_intertwine n qPlus qMinus
  have h1 := sum_exp_pullback Prod.fst hInt.1 (fun a : Fin n ↦ (a.1 : ℝ)) (x, y) t
  have h2 := sum_exp_pullback Prod.snd hInt.2 (fun a : Fin n ↦ (a.1 : ℝ)) (x, y) t
  dsimp [bdpMean]
  rw [h2, h1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z' _ ↦ by ring

private lemma bdp_wasserstein_adj_le {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqPlus_nn : ∀ x, 0 ≤ qPlus x) (hqMinus_nn : ∀ x, 0 ≤ qMinus x)
    (hqMinus_zero : ∀ x : Fin n, x.1 = 0 → qMinus x = 0)
    (hqPlus_top : ∀ x : Fin n, x.1 + 1 = n → qPlus x = 0)
    (hMono : ∀ x y : Fin n, y.1 = x.1 + 1 → qPlus y ≤ qPlus x ∧ qMinus x ≤ qMinus y)
    {t : ℝ} (ht : 0 ≤ t) {x y : Fin n} (hy : y.1 = x.1 + 1) :
    let Pt : Matrix (BDPSite n) (BDPSite n) ℝ := NormedSpace.exp (t • bdpGenerator n qPlus qMinus)
    wassersteinDist (Pt (BDPSite.toBDPSite x)) (Pt (BDPSite.toBDPSite y)) ≤
      bdpMean n qPlus qMinus t y - bdpMean n qPlus qMinus t x := by
  intro Pt
  have hQ := bdpPairGenerator_isMarkovGenerator hqPlus_nn hqMinus_nn hMono
  have hL := isMarkovGenerator_bdpGenerator hqPlus_nn hqMinus_nn
  have hInt := bdpPairGenerator_intertwine n qPlus qMinus
  have hPt : IsStochasticMatrix Pt := Matrix.isStochasticMatrix_exp_smul hL ht
  let Γ : Matrix (BDPSite n) (BDPSite n) ℝ :=
    pushforwardCoupling (bdpPairGenerator n qPlus qMinus)
      (fun p ↦ BDPSite.toBDPSite p.1) (fun p ↦ BDPSite.toBDPSite p.2) (x, y) t
  have hΓ : IsCouplingMatrix Γ (Pt (BDPSite.toBDPSite x)) (Pt (BDPSite.toBDPSite y)) :=
    exp_smul_coupling_of_intertwine hQ (fun p ↦ BDPSite.toBDPSite p.1)
      (fun p ↦ BDPSite.toBDPSite p.2) hInt.1 hInt.2 (x, y) ht
  refine (wassersteinDist_le_of_isCouplingMatrix (isProbDist_row hPt _) (isProbDist_row hPt _)
    hΓ).trans_eq ?_
  rw [sum_pushforwardCoupling_mul, bdpMean_diff_eq_sum n qPlus qMinus t]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  by_cases hz' : z'.1 = z'.2 ∨ z'.2.1 = z'.1.1 + 1
  · rcases hz' with h1 | h2
    · simp [h1]
    · have hreal : ((z'.2.1 : ℝ) - (z'.1.1 : ℝ)) = 1 := by
        exact_mod_cast (by omega : (z'.2.1 : ℤ) - z'.1.1 = 1)
      rw [BDPSite.dist_eq, BDPSite.ofBDPSite_toBDPSite, BDPSite.ofBDPSite_toBDPSite, abs_sub_comm,
        hreal, abs_one]
  · rw [exp_smul_apply_eq_zero_of_closed (bdpPairGenerator_closed hqMinus_zero hqPlus_top)
      (Or.inr hy) hz' t, zero_mul, zero_mul]

/-- Entropic contraction for monotone birth–death processes:
`H(μ P_t | π) ≤ m(t) * H(μ | π)` for all `μ` and `t ≥ 0`. -/
theorem bdp_relEntropy_le {n : ℕ} [NeZero n] {qPlus qMinus : Fin n → ℝ}
    (hqPlus_pos : ∀ x : Fin n, x.1 + 1 < n → 0 < qPlus x)
    (hqMinus_pos : ∀ x : Fin n, 0 < x.1 → 0 < qMinus x)
    (hqMinus_zero : ∀ x : Fin n, x.1 = 0 → qMinus x = 0)
    (hqPlus_top : ∀ x : Fin n, x.1 + 1 = n → qPlus x = 0)
    (hMono : ∀ x y : Fin n, y.1 = x.1 + 1 → qPlus y ≤ qPlus x ∧ qMinus x ≤ qMinus y)
    {t : ℝ} (ht : 0 ≤ t) {μ : Fin n → ℝ} (hμ : IsProbDist μ) :
    relEntropy (μ ᵥ* NormedSpace.exp (t • bdpGenerator n qPlus qMinus))
        (bdpStationary n qPlus qMinus) ≤
      bdpMaxDiff n qPlus qMinus t * relEntropy μ (bdpStationary n qPlus qMinus) := by
  have ⟨hqPlus_nn, hqMinus_nn⟩ := bdp_nonneg_of_mono hqMinus_zero hqPlus_top hMono
  let L := bdpGenerator n qPlus qMinus
  let π := bdpStationary n qPlus qMinus
  have hL := isMarkovGenerator_bdpGenerator hqPlus_nn hqMinus_nn
  have hπ_prob := isProbDist_bdpStationary hqPlus_pos hqMinus_pos
  have hπ_pos := bdpStationary_pos hqPlus_pos hqMinus_pos
  have hrev := bdp_isReversibleMeasure (qPlus := qPlus) hqMinus_pos
  have hstat := bdp_vecMul_eq_zero (qPlus := qPlus) hqMinus_pos
  let Pt : Matrix (BDPSite n) (BDPSite n) ℝ := NormedSpace.exp (t • L)
  have hPt : IsStochasticMatrix Pt := Matrix.isStochasticMatrix_exp_smul hL ht
  have hPt_stat : IsStationaryMeasure Pt π :=
    (isStationaryMeasure_iff _ _).mpr (Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hstat t)
  have hL_adj : adjointMatrix L π = L := by
    ext x y
    rw [adjointMatrix_apply]
    have hxy := hrev x y
    have hx : π x ≠ 0 := (hπ_pos x).ne'
    calc
      (π x)⁻¹ * L y x * π y = (π x)⁻¹ * (π y * L y x) := by ring
      _ = (π x)⁻¹ * (π x * L x y) := by rw [← hxy]
      _ = L x y := inv_mul_cancel_left₀ hx (L x y)
  have hPt_adj : adjointMatrix Pt π = Pt := by
    change adjointMatrix (NormedSpace.exp (t • L)) π = NormedSpace.exp (t • L)
    rw [adjointMatrix_exp_smul L (fun x ↦ (hπ_pos x).ne') t, hL_adj]
  have hSec : HasNonnegSectionalCurvature (adjointMatrix Pt π) := by
    rw [hPt_adj]
    exact bdp_hasNonnegSectionalCurvature hqMinus_zero hqPlus_top hMono ht
  have hGC : HasGeometricContraction Pt (1 - bdpMaxDiff n qPlus qMinus t) := by
    refine hasGeometricContraction_of_isGeneratingSet hPt (BDPSite.isGeneratingSet_adjacent n)
      fun x y hxy ↦ ?_
    rw [sub_sub_cancel]
    have hm_bound : ∀ a b : Fin n, b.1 = a.1 + 1 →
        bdpMean n qPlus qMinus t b - bdpMean n qPlus qMinus t a ≤
          bdpMaxDiff n qPlus qMinus t := fun a b hab ↦ by
      have hn2 : 2 ≤ n := by have := b.2; omega
      simp only [bdpMaxDiff, hn2, ↓reduceDIte]
      let idx : Fin (n - 1) := ⟨a.1, by omega⟩
      have hle := Finset.le_sup' (fun k : Fin (n - 1) ↦
        bdpMean n qPlus qMinus t ⟨k.1 + 1, by omega⟩ -
          bdpMean n qPlus qMinus t ⟨k.1, by omega⟩) (Finset.mem_univ idx)
      convert hle using 2
      · exact congrArg _ (Fin.ext (by dsimp [idx]; exact hab))
    rcases hxy with hxy1 | hxy2
    · dsimp only at hxy1
      have hdx : dist x y = 1 := by
        rw [BDPSite.dist_eq, abs_sub_comm]
        have : ((BDPSite.ofBDPSite y).1 : ℝ) - ((BDPSite.ofBDPSite x).1 : ℝ) = 1 := by
          exact_mod_cast (by omega : ((BDPSite.ofBDPSite y).1 : ℤ) -
            (BDPSite.ofBDPSite x).1 = 1)
        rw [this, abs_one]
      rw [hdx, mul_one]
      refine (bdp_wasserstein_adj_le hqPlus_nn hqMinus_nn hqMinus_zero hqPlus_top hMono ht
        hxy1).trans (hm_bound x y hxy1)
    · dsimp only at hxy2
      have hdx : dist x y = 1 := by
        rw [BDPSite.dist_eq]
        have : ((BDPSite.ofBDPSite x).1 : ℝ) - ((BDPSite.ofBDPSite y).1 : ℝ) = 1 := by
          exact_mod_cast (by omega : ((BDPSite.ofBDPSite x).1 : ℤ) -
            (BDPSite.ofBDPSite y).1 = 1)
        rw [this, abs_one]
      rw [hdx, mul_one, wassersteinDist_comm]
      refine (bdp_wasserstein_adj_le hqPlus_nn hqMinus_nn hqMinus_zero hqPlus_top hMono ht
        hxy2).trans (hm_bound y x hxy2)
  have hEC := hasEntropicContraction_of_hasGeometricContraction hPt hPt_stat hπ_prob hπ_pos hSec hGC
    μ hμ
  rw [sub_sub_cancel] at hEC; exact hEC

/-- Spectral gap lower bound `δ = min_{0 ≤ x < n - 1} (q_+(x) - q_+(x+1) + q_-(x+1) - q_-(x))`
for the birth–death Grönwall bound (`0` when `n ≤ 1`). -/
noncomputable def bdpSpectralGap (n : ℕ) (qPlus qMinus : Fin n → ℝ) : ℝ :=
  if hn : 2 ≤ n then
    Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun x : Fin (n - 1) ↦
      qPlus ⟨x.1, by omega⟩ - qPlus ⟨x.1 + 1, by omega⟩ +
        qMinus ⟨x.1 + 1, by omega⟩ - qMinus ⟨x.1, by omega⟩
  else 0

/-- Grönwall decay bound for birth–death processes: `m(t) ≤ exp (-δ * t)` for all `t ≥ 0`. -/
theorem bdpMaxDiff_le_exp {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqMinus_zero : ∀ x : Fin n, x.1 = 0 → qMinus x = 0)
    (hqPlus_top : ∀ x : Fin n, x.1 + 1 = n → qPlus x = 0)
    (hMono : ∀ x y : Fin n, y.1 = x.1 + 1 → qPlus y ≤ qPlus x ∧ qMinus x ≤ qMinus y)
    {t : ℝ} (ht : 0 ≤ t) :
    bdpMaxDiff n qPlus qMinus t ≤ Real.exp (-bdpSpectralGap n qPlus qMinus * t) := by
  have ⟨hqPlus_nn, hqMinus_nn⟩ := bdp_nonneg_of_mono hqMinus_zero hqPlus_top hMono
  by_cases hn : 2 ≤ n
  · simp only [bdpMaxDiff, bdpSpectralGap, hn, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    let x : Fin n := ⟨k.1, by omega⟩
    let y : Fin n := ⟨k.1 + 1, by omega⟩
    have hy : y.1 = x.1 + 1 := rfl
    let Q := bdpPairGenerator n qPlus qMinus
    have hQ := bdpPairGenerator_isMarkovGenerator hqPlus_nn hqMinus_nn hMono
    let S : Set (Fin n × Fin n) := {p | p.1 = p.2 ∨ p.2.1 = p.1.1 + 1}
    let f : Fin n × Fin n → ℝ := fun p ↦ (p.2.1 : ℝ) - (p.1.1 : ℝ)
    let δ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin (n - 1) ↦
      qPlus ⟨i.1, by omega⟩ - qPlus ⟨i.1 + 1, by omega⟩ +
        qMinus ⟨i.1 + 1, by omega⟩ - qMinus ⟨i.1, by omega⟩
    have hf : ∀ u ∈ S, (Q *ᵥ f) u ≤ -δ * f u := by
      intro u hu
      have hmul : (Q *ᵥ f) u =
          ∑ v : Fin n × Fin n, bdpPairOffDiag n qPlus qMinus u v * (f v - f u) := by
        rw [Matrix.mulVec, dotProduct]
        have hrow : ∑ v : Fin n × Fin n, Q u v * f u = 0 := by
          rw [← Finset.sum_mul, hQ.row_sum u, zero_mul]
        have hsub : ∑ v : Fin n × Fin n, (Q u v * f v - Q u v * f u) =
            ∑ v : Fin n × Fin n, Q u v * (f v - f u) :=
          Finset.sum_congr rfl fun v _ ↦ by ring
        rw [← sub_zero (∑ v, Q u v * f v), ← hrow, ← Finset.sum_sub_distrib, hsub,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), sub_self, mul_zero, zero_add,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), sub_self, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun v hv ↦ by
          dsimp only [Q]
          rw [bdpPairGenerator, jumpRateMatrix_of_ne _ (Finset.ne_of_mem_erase hv).symm]
      rw [hmul]
      rcases hu with heq | hadj
      · have hf0 : f u = 0 := by simp [f, heq]
        rw [hf0, mul_zero]
        refine Finset.sum_nonpos fun v _ ↦ ?_
        simp only [bdpPairOffDiag, heq, ↓reduceIte]
        split_ifs with hv
        · simp [f, hv]
        · rw [zero_mul]
      · have hf1 : f u = 1 := by
          dsimp [f]; exact_mod_cast (by omega : (u.2.1 : ℤ) - u.1.1 = 1)
        rw [hf1, mul_one]
        have hne : u.1 ≠ u.2 := by omega
        have hup : bdpStepUp u.1 = u.2 :=
          (bdpStepUp_of_lt (by have := u.2.2; omega)).trans (Fin.ext hadj.symm)
        have hdn : bdpStepDown u.2 = u.1 :=
          (bdpStepDown_of_pos (by omega)).trans (Fin.ext (by dsimp; omega))
        have hδ_u : δ ≤ qPlus u.1 - qPlus u.2 + qMinus u.2 - qMinus u.1 := by
          let idx : Fin (n - 1) := ⟨u.1.1, by have := u.2.2; omega⟩
          have hle := Finset.inf'_le (fun i : Fin (n - 1) ↦
            qPlus ⟨i.1, by omega⟩ - qPlus ⟨i.1 + 1, by omega⟩ +
              qMinus ⟨i.1 + 1, by omega⟩ - qMinus ⟨i.1, by omega⟩) (Finset.mem_univ idx)
          exact hle.trans_eq (by
            have hx_eq : (⟨idx.1, by omega⟩ : Fin n) = u.1 := Fin.ext rfl
            have hy_eq : (⟨idx.1 + 1, by omega⟩ : Fin n) = u.2 := Fin.ext hadj.symm
            rw [hx_eq, hy_eq])
        simp only [bdpPairOffDiag, hne, hadj, ↓reduceIte, add_mul, Finset.sum_add_distrib,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
        have hf_up : qPlus u.2 * (f (bdpStepUp u.1, bdpStepUp u.2) - 1) = 0 := by
          by_cases htop : u.2.1 + 1 < n
          · have h1 : f (bdpStepUp u.1, bdpStepUp u.2) = 1 := by
              dsimp [f]; rw [hup, bdpStepUp_of_lt htop]; dsimp
              exact_mod_cast (by omega : ((u.2.1 + 1 : ℕ) : ℤ) - u.2.1 = 1)
            rw [h1, sub_self, mul_zero]
          · rw [hqPlus_top u.2 (by have := u.2.2; omega), zero_mul]
        have hf_dn : qMinus u.1 * (f (bdpStepDown u.1, bdpStepDown u.2) - 1) = 0 := by
          by_cases hbot : 0 < u.1.1
          · have h1 : f (bdpStepDown u.1, bdpStepDown u.2) = 1 := by
              dsimp [f]; rw [hdn, bdpStepDown_of_pos hbot]; dsimp
              exact_mod_cast (by omega : (u.1.1 : ℤ) - (u.1.1 - 1 : ℕ) = 1)
            rw [h1, sub_self, mul_zero]
          · rw [hqMinus_zero u.1 (by omega), zero_mul]
        have hf_c1 : f (u.2, u.2) = 0 := by simp [f]
        have hf_c2 : f (u.1, u.1) = 0 := by simp [f]
        rw [hf_up, hf_dn, hf_c1, hf_c2]
        linarith
    have hG := gronwall_exp_smul_le hQ.isMetzler (bdpPairGenerator_closed hqMinus_zero hqPlus_top)
      hf (z := (x, y)) (Or.inr hy) ht
    have hfx : f (x, y) = 1 := by
      dsimp [f]; exact_mod_cast (by omega : (y.1 : ℤ) - x.1 = 1)
    rw [hfx, mul_one] at hG
    rw [bdpMean_diff_eq_sum n qPlus qMinus t]
    exact hG
  · simp only [bdpMaxDiff, bdpSpectralGap, hn, ↓reduceDIte, neg_zero, zero_mul, Real.exp_zero]
    exact zero_le_one

/-- Modified log-Sobolev exponential entropy decay for birth–death processes:
`H(μ P_t | π) ≤ exp (-δ * t) * H(μ | π)` for all `μ` and `t ≥ 0`. -/
theorem bdp_relEntropy_le_exp {n : ℕ} [NeZero n] {qPlus qMinus : Fin n → ℝ}
    (hqPlus_pos : ∀ x : Fin n, x.1 + 1 < n → 0 < qPlus x)
    (hqMinus_pos : ∀ x : Fin n, 0 < x.1 → 0 < qMinus x)
    (hqMinus_zero : ∀ x : Fin n, x.1 = 0 → qMinus x = 0)
    (hqPlus_top : ∀ x : Fin n, x.1 + 1 = n → qPlus x = 0)
    (hMono : ∀ x y : Fin n, y.1 = x.1 + 1 → qPlus y ≤ qPlus x ∧ qMinus x ≤ qMinus y)
    {t : ℝ} (ht : 0 ≤ t) {μ : Fin n → ℝ} (hμ : IsProbDist μ) :
    relEntropy (μ ᵥ* NormedSpace.exp (t • bdpGenerator n qPlus qMinus))
        (bdpStationary n qPlus qMinus) ≤
      Real.exp (-bdpSpectralGap n qPlus qMinus * t) *
        relEntropy μ (bdpStationary n qPlus qMinus) := by
  refine (bdp_relEntropy_le hqPlus_pos hqMinus_pos hqMinus_zero hqPlus_top hMono ht hμ).trans ?_
  exact mul_le_mul_of_nonneg_right
    (bdpMaxDiff_le_exp hqMinus_zero hqPlus_top hMono ht)
    (relEntropy_nonneg hμ (isProbDist_bdpStationary hqPlus_pos hqMinus_pos)
      (bdpStationary_pos hqPlus_pos hqMinus_pos))

/-- Off-diagonal transition rates for the 3-chain coupling `(Z, X, Y)` comparing `(X, Y)` against
an absorbed birth–death chain `Z` started at `0` and stopped at `n - 1`. -/
def bdpTripleOffDiag (n : ℕ) (qPlus qMinus : Fin n → ℝ) (u v : Fin n × Fin n × Fin n) : ℝ :=
  let top : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by
    intro hn0; subst hn0; exact Fin.elim0 u.1)) one_pos⟩
  if u.2.1 = u.2.2 then
    (if v.2.1 = u.2.1 ∧ v.2.2 = u.2.2 then
      (if u.1 = top then 0 else bdpOffDiag n qPlus qMinus u.1 v.1) else 0) +
      (if v.1 = u.1 ∧ v.2.1 = v.2.2 then bdpOffDiag n qPlus qMinus u.2.1 v.2.1 else 0)
  else if u.1.1 ≤ u.2.1.1 ∧ u.2.2.1 = u.2.1.1 + 1 then
    (if v = (bdpStepUp u.1, bdpStepUp u.2.1, bdpStepUp u.2.2) then qPlus u.2.2 else 0) +
    (if v = (bdpStepUp u.1, u.2.2, u.2.2) then qPlus u.2.1 - qPlus u.2.2 else 0) +
    (if v = (bdpStepUp u.1, u.2.1, u.2.2) then qPlus u.1 - qPlus u.2.1 else 0) +
    (if v = (bdpStepDown u.1, bdpStepDown u.2.1, bdpStepDown u.2.2) then qMinus u.1 else 0) +
    (if v = (u.1, bdpStepDown u.2.1, bdpStepDown u.2.2) then qMinus u.2.1 - qMinus u.1 else 0) +
    (if v = (u.1, u.2.1, u.2.1) then qMinus u.2.2 - qMinus u.2.1 else 0)
  else
    (if v.2.1 = u.2.1 ∧ v.2.2 = u.2.2 then
      (if u.1 = top then 0 else bdpOffDiag n qPlus qMinus u.1 v.1) else 0) +
      (if v.1 = u.1 ∧ v.2.2 = u.2.2 then bdpOffDiag n qPlus qMinus u.2.1 v.2.1 else 0) +
      (if v.1 = u.1 ∧ v.2.1 = u.2.1 then bdpOffDiag n qPlus qMinus u.2.2 v.2.2 else 0)

/-- Three-chain coupling generator on `Fin n × Fin n × Fin n` for hitting-time domination. -/
noncomputable def bdpTripleGenerator (n : ℕ) (qPlus qMinus : Fin n → ℝ) :
    Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℝ :=
  jumpRateMatrix (bdpTripleOffDiag n qPlus qMinus)

private lemma bdpTripleGenerator_isMarkovGenerator {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqPlus_nn : ∀ x, 0 ≤ qPlus x) (hqMinus_nn : ∀ x, 0 ≤ qMinus x)
    (hMono : ∀ x y : Fin n, y.1 = x.1 + 1 → qPlus y ≤ qPlus x ∧ qMinus x ≤ qMinus y) :
    (bdpTripleGenerator n qPlus qMinus).IsMarkovGenerator := by
  have hAnti : ∀ a b : Fin n, a.1 ≤ b.1 → qPlus b ≤ qPlus a ∧ qMinus a ≤ qMinus b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have heq : a = b := Fin.ext (by omega)
      subst heq; exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      let b' : Fin n := ⟨a.1 + d, by have := b.2; omega⟩
      have h1 := ih b' (by dsimp [b']; omega) rfl
      have h2 := hMono b' b (by dsimp [b']; omega)
      exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
  rw [bdpTripleGenerator, Matrix.isMarkovGenerator_jumpRateMatrix_iff, hasNonnegOffDiag_iff]
  intro u v _
  dsimp [bdpTripleOffDiag]
  by_cases h1 : u.2.1 = u.2.2
  · simp only [h1, ↓reduceIte]
    refine add_nonneg ?_ ?_ <;> split_ifs <;>
      first | exact le_rfl | exact bdpOffDiag_nonneg hqPlus_nn hqMinus_nn _ _
  · simp only [h1, ↓reduceIte]
    by_cases h2 : u.1.1 ≤ u.2.1.1 ∧ u.2.2.1 = u.2.1.1 + 1
    · simp only [h2, and_self, ↓reduceIte]
      have hM := hMono u.2.1 u.2.2 h2.2
      have hA := hAnti u.1 u.2.1 h2.1
      refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_ <;>
        split_ifs <;>
        first | exact hqPlus_nn _ | exact hqMinus_nn _ | linarith [hM.1, hM.2, hA.1, hA.2]
    · simp only [h2, ↓reduceIte]
      refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;>
        first | exact le_rfl | exact bdpOffDiag_nonneg hqPlus_nn hqMinus_nn _ _

private lemma bdpTripleGenerator_closed {n : ℕ} {qPlus qMinus : Fin n → ℝ}
    (hqMinus_zero : ∀ x : Fin n, x.1 = 0 → qMinus x = 0)
    (hqPlus_top : ∀ x : Fin n, x.1 + 1 = n → qPlus x = 0) :
    ∀ u ∈ {p : Fin n × Fin n × Fin n | p.2.1 = p.2.2 ∨ (p.1.1 ≤ p.2.1.1 ∧ p.2.2.1 = p.2.1.1 + 1)},
      ∀ v ∉ {p : Fin n × Fin n × Fin n | p.2.1 = p.2.2 ∨ (p.1.1 ≤ p.2.1.1 ∧ p.2.2.1 = p.2.1.1 + 1)},
      bdpTripleGenerator n qPlus qMinus u v = 0 := by
  intro u hu v hv
  have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
  rw [bdpTripleGenerator, jumpRateMatrix_of_ne _ hne]
  simp only [Set.mem_ofPred_eq, not_or, not_and] at hv
  rcases hu with hu1 | hu2
  · have hne12 : ¬ (v.2.1 = u.2.2 ∧ v.2.2 = u.2.2) :=
      fun h ↦ hv.1 (h.1.trans h.2.symm)
    simp [bdpTripleOffDiag, hu1, hv.1, hne12]
  · simp only [bdpTripleOffDiag, show u.2.1 ≠ u.2.2 by omega, hu2, and_self, ↓reduceIte]
    have hup_x : bdpStepUp u.1 = ⟨u.1.1 + 1, by have := u.2.2.2; omega⟩ :=
      bdpStepUp_of_lt (by have := u.2.2.2; omega)
    have hup_x1 : bdpStepUp u.2.1 = u.2.2 :=
      (bdpStepUp_of_lt (by have := u.2.2.2; omega)).trans (Fin.ext hu2.2.symm)
    have hdn_y : bdpStepDown u.2.2 = u.2.1 :=
      (bdpStepDown_of_pos (by omega)).trans (Fin.ext (by dsimp; omega))
    have ht1 :
        (if v = (bdpStepUp u.1, bdpStepUp u.2.1, bdpStepUp u.2.2) then qPlus u.2.2 else 0) =
          0 := by
      split_ifs with h
      · by_cases htop : u.2.2.1 + 1 < n
        · exact absurd (by simp [h, hup_x1, bdpStepUp_of_lt htop])
            (hv.2 (by rw [h, hup_x, hup_x1]; dsimp; omega))
        · exact hqPlus_top u.2.2 (by have := u.2.2.2; omega)
      · rfl
    have ht2 :
        (if v = (bdpStepUp u.1, u.2.2, u.2.2) then qPlus u.2.1 - qPlus u.2.2 else 0) = 0 := by
      split_ifs with h <;> [exact absurd (by rw [h]) hv.1; rfl]
    have ht3 :
        (if v = (bdpStepUp u.1, u.2.1, u.2.2) then qPlus u.1 - qPlus u.2.1 else 0) = 0 := by
      split_ifs with h
      · by_cases hlt : u.1.1 < u.2.1.1
        · exact absurd (by rw [h]; exact hu2.2) (hv.2 (by rw [h, hup_x]; dsimp; omega))
        · have heq : u.1 = u.2.1 := Fin.ext (by omega)
          rw [heq, sub_self]
      · rfl
    have ht4 :
        (if v = (bdpStepDown u.1, bdpStepDown u.2.1, bdpStepDown u.2.2) then
          qMinus u.1 else 0) = 0 := by
      split_ifs with h
      · by_cases hbot : 0 < u.1.1
        · have hbot2 : 0 < u.2.1.1 := by omega
          exact absurd (by rw [h, hdn_y, bdpStepDown_of_pos hbot2]; dsimp; omega)
            (hv.2 (by rw [h, bdpStepDown_of_pos hbot, bdpStepDown_of_pos hbot2]; dsimp; omega))
        · exact hqMinus_zero u.1 (by omega)
      · rfl
    have ht5 :
        (if v = (u.1, bdpStepDown u.2.1, bdpStepDown u.2.2) then
          qMinus u.2.1 - qMinus u.1 else 0) = 0 := by
      split_ifs with h
      · by_cases hlt : u.1.1 < u.2.1.1
        · have hbot2 : 0 < u.2.1.1 := by omega
          exact absurd (by rw [h, hdn_y, bdpStepDown_of_pos hbot2]; dsimp; omega)
            (hv.2 (by rw [h, bdpStepDown_of_pos hbot2]; dsimp; omega))
        · have heq : u.1 = u.2.1 := Fin.ext (by omega)
          rw [heq, sub_self]
      · rfl
    have ht6 : (if v = (u.1, u.2.1, u.2.1) then qMinus u.2.2 - qMinus u.2.1 else 0) = 0 := by
      split_ifs with h <;> [exact absurd (by rw [h]) hv.1; rfl]
    rw [ht1, ht2, ht3, ht4, ht5, ht6, add_zero, add_zero, add_zero, add_zero, add_zero]

private lemma bdpTripleGenerator_intertwine {n : ℕ} [NeZero n] (qPlus qMinus : Fin n → ℝ) :
    let top : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
    bdpTripleGenerator n qPlus qMinus * detKernel (R := ℝ) Prod.fst =
      detKernel (R := ℝ) Prod.fst * absorbGenerator (bdpGenerator n qPlus qMinus) top ∧
    bdpTripleGenerator n qPlus qMinus *
        detKernel (R := ℝ) (fun p : Fin n × Fin n × Fin n ↦ p.2.1) =
      detKernel (R := ℝ) (fun p : Fin n × Fin n × Fin n ↦ p.2.1) * bdpGenerator n qPlus qMinus ∧
    bdpTripleGenerator n qPlus qMinus *
        detKernel (R := ℝ) (fun p : Fin n × Fin n × Fin n ↦ p.2.2) =
      detKernel (R := ℝ) (fun p : Fin n × Fin n × Fin n ↦ p.2.2) * bdpGenerator n qPlus qMinus := by
  intro top
  have hAbsRow (z : Fin n) :
      ∑ z' : Fin n, absorbGenerator (bdpGenerator n qPlus qMinus) top z z' = 0 := by
    by_cases hz : z = top
    · simp [absorbGenerator_apply, hz]
    · simp [absorbGenerator_apply, hz, sum_bdpGenerator_row]
  refine ⟨detKernel_eq_of_offDiag Prod.fst (sum_jumpRateMatrix_row _) hAbsRow
      fun u z' hz' ↦ ?_,
    detKernel_eq_of_offDiag (fun p : Fin n × Fin n × Fin n ↦ p.2.1) (sum_jumpRateMatrix_row _)
      (sum_bdpGenerator_row _ _ _) fun u x' hx' ↦ ?_,
    detKernel_eq_of_offDiag (fun p : Fin n × Fin n × Fin n ↦ p.2.2) (sum_jumpRateMatrix_row _)
      (sum_bdpGenerator_row _ _ _) fun u y' hy' ↦ ?_⟩
  · have hsum : (∑ v : Fin n × Fin n × Fin n,
        if v.1 = z' then bdpTripleGenerator n qPlus qMinus u v else 0) =
        ∑ v : Fin n × Fin n × Fin n,
          if v.1 = z' then bdpTripleOffDiag n qPlus qMinus u v else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with hv
        · exact jumpRateMatrix_of_ne _ (fun h ↦ hz' (by rw [h, hv]))
        · rfl
    rw [hsum, absorbGenerator_apply, bdpGenerator_of_ne _ _ _ hz'.symm]
    by_cases h12 : u.2.1 = u.2.2
    · dsimp only [bdpTripleOffDiag]; simp only [h12, ↓reduceIte]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single z'
        (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, hz', false_and, add_zero]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u.2.2
        (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single u.2.2 (fun _ _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [top]
    · by_cases hadj : u.1.1 ≤ u.2.1.1 ∧ u.2.2.1 = u.2.1.1 + 1
      · have hnot_top : u.1 ≠ top := Fin.ext_iff.not.mpr (by dsimp [top]; have := u.2.2.2; omega)
        simp only [bdpTripleOffDiag, hnot_top, h12, hadj, and_self, ↓reduceIte]
        simp only [ite_add_zero, Finset.sum_add_distrib, sum_ite_proj_eq_ite Prod.fst z']
        simp only [hz'.symm, ↓reduceIte, add_zero, eq_comm (b := z')]
        dsimp [bdpOffDiag]; split_ifs <;> ring
      · dsimp only [bdpTripleOffDiag]; simp only [h12, hadj, ↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single z'
          (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, hz', false_and, add_zero]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u.2.1
          (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
          (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single u.2.2 (fun _ _ hb ↦ by simp [hb])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [top]
  · have hsum : (∑ v : Fin n × Fin n × Fin n,
        if v.2.1 = x' then bdpTripleGenerator n qPlus qMinus u v else 0) =
        ∑ v : Fin n × Fin n × Fin n,
          if v.2.1 = x' then bdpTripleOffDiag n qPlus qMinus u v else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with hv
        · exact jumpRateMatrix_of_ne _ (fun h ↦ hx' (by rw [h, hv]))
        · rfl
    rw [hsum, bdpGenerator_of_ne _ _ _ hx'.symm]
    by_cases h12 : u.2.1 = u.2.2
    · dsimp only [bdpTripleOffDiag]; simp only [h12, ↓reduceIte]
      have hx2 : x' ≠ u.2.2 := h12 ▸ hx'
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u.1
        (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
          by_cases hb : b.1 = x' <;> simp [hb, ha, hx2])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Fintype.sum_prod_type, Finset.sum_eq_single x'
        (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single x' (fun _ _ hb ↦ by simp [hb.symm, hx2])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hx2]
    · by_cases hadj : u.1.1 ≤ u.2.1.1 ∧ u.2.2.1 = u.2.1.1 + 1
      · have hup_x : bdpStepUp u.2.1 = u.2.2 :=
          (bdpStepUp_of_lt (by have := u.2.2.2; omega)).trans (Fin.ext hadj.2.symm)
        simp only [bdpTripleOffDiag, h12, hadj, and_self, ↓reduceIte]
        simp only [ite_add_zero, Finset.sum_add_distrib,
          sum_ite_proj_eq_ite (fun p : Fin n × Fin n × Fin n ↦ p.2.1) x']
        simp only [hup_x, hx'.symm, ↓reduceIte, add_zero, eq_comm (b := x')]
        dsimp [bdpOffDiag]; rw [hup_x]; split_ifs <;> ring
      · dsimp only [bdpTripleOffDiag]; simp only [h12, hadj, ↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u.1
          (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
            by_cases hb : b.1 = x' <;> simp [hb, ha, hx'])
          (fun h ↦ absurd (Finset.mem_univ _) h),
          Fintype.sum_prod_type, Finset.sum_eq_single x'
          (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
          (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single u.2.2 (fun _ _ hb ↦ by simp [hb, hx'])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [hx']
  · have hsum : (∑ v : Fin n × Fin n × Fin n,
        if v.2.2 = y' then bdpTripleGenerator n qPlus qMinus u v else 0) =
        ∑ v : Fin n × Fin n × Fin n,
          if v.2.2 = y' then bdpTripleOffDiag n qPlus qMinus u v else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by
        split_ifs with hv
        · exact jumpRateMatrix_of_ne _ (fun h ↦ hy' (by rw [h, hv]))
        · rfl
    rw [hsum, bdpGenerator_of_ne _ _ _ hy'.symm]
    by_cases h12 : u.2.1 = u.2.2
    · dsimp only [bdpTripleOffDiag]; simp only [h12, ↓reduceIte]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u.1
        (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
          by_cases hb : b.2 = y' <;> simp [hb, ha, hy'])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Fintype.sum_prod_type, Finset.sum_eq_single y'
        (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
          by_cases hb : b = y' <;> simp [hb, ha, hy'])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single y' (fun _ _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hy']
    · by_cases hadj : u.1.1 ≤ u.2.1.1 ∧ u.2.2.1 = u.2.1.1 + 1
      · have hdn_y : bdpStepDown u.2.2 = u.2.1 :=
          (bdpStepDown_of_pos (by omega)).trans (Fin.ext (by dsimp; omega))
        simp only [bdpTripleOffDiag, h12, hadj, and_self, ↓reduceIte]
        simp only [ite_add_zero, Finset.sum_add_distrib,
          sum_ite_proj_eq_ite (fun p : Fin n × Fin n × Fin n ↦ p.2.2) y']
        simp only [hdn_y, hy'.symm, ↓reduceIte, add_zero, eq_comm (b := y')]
        dsimp [bdpOffDiag]; rw [hdn_y]; split_ifs <;> ring
      · dsimp only [bdpTripleOffDiag]; simp only [h12, hadj, ↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u.1
          (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
            by_cases hb : b.2 = y' <;> simp [hb, ha, hy'])
          (fun h ↦ absurd (Finset.mem_univ _) h),
          Fintype.sum_prod_type, Finset.sum_eq_single u.2.1
          (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
            by_cases hb : b = y' <;> simp [hb, ha, hy'])
          (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single y' (fun _ _ hb ↦ by simp [hb])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [hy']

private lemma bdpMean_diff_le_hittingTimeTail_top {n : ℕ} [NeZero n] {qPlus qMinus : Fin n → ℝ}
    (hqPlus_nn : ∀ x, 0 ≤ qPlus x) (hqMinus_nn : ∀ x, 0 ≤ qMinus x)
    (hqMinus_zero : ∀ x : Fin n, x.1 = 0 → qMinus x = 0)
    (hqPlus_top : ∀ x : Fin n, x.1 + 1 = n → qPlus x = 0)
    (hMono : ∀ x y : Fin n, y.1 = x.1 + 1 → qPlus y ≤ qPlus x ∧ qMinus x ≤ qMinus y)
    {t : ℝ} (ht : 0 ≤ t) {x y : Fin n} (hy : y.1 = x.1 + 1) :
    bdpMean n qPlus qMinus t y - bdpMean n qPlus qMinus t x ≤
      hittingTimeTail (bdpGenerator n qPlus qMinus)
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ 0 t := by
  let top : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
  let Q3 := bdpTripleGenerator n qPlus qMinus
  have hQ3 := bdpTripleGenerator_isMarkovGenerator hqPlus_nn hqMinus_nn hMono
  have hInt3 := bdpTripleGenerator_intertwine (n := n) qPlus qMinus
  have hPt3 := Matrix.isStochasticMatrix_exp_smul hQ3 ht
  let S3 : Set (Fin n × Fin n × Fin n) :=
    {p | p.2.1 = p.2.2 ∨ (p.1.1 ≤ p.2.1.1 ∧ p.2.2.1 = p.2.1.1 + 1)}
  have huxy : (0, x, y) ∈ S3 := Or.inr ⟨Nat.zero_le _, hy⟩
  have hx_eq := sum_exp_pullback (fun p : Fin n × Fin n × Fin n ↦ p.2.1) hInt3.2.1
    (fun z : Fin n ↦ (z.1 : ℝ)) (0, x, y) t
  have hy_eq := sum_exp_pullback (fun p : Fin n × Fin n × Fin n ↦ p.2.2) hInt3.2.2
    (fun z : Fin n ↦ (z.1 : ℝ)) (0, x, y) t
  have hdiff_eq : bdpMean n qPlus qMinus t y - bdpMean n qPlus qMinus t x =
      ∑ v : Fin n × Fin n × Fin n,
        NormedSpace.exp (t • Q3) (0, x, y) v * ((v.2.2.1 : ℝ) - (v.2.1.1 : ℝ)) := by
    dsimp [bdpMean]
    rw [hy_eq, hx_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  have htail_eq : hittingTimeTail (bdpGenerator n qPlus qMinus) top 0 t =
      ∑ v : Fin n × Fin n × Fin n,
        NormedSpace.exp (t • Q3) (0, x, y) v * (if v.1 = top then 0 else 1) := by
    rw [hittingTimeTail_def]
    have h1 := sum_exp_pullback Prod.fst hInt3.1 (fun z : Fin n ↦ if z = top then (0 : ℝ) else 1)
      (0, x, y) t
    simpa [Matrix.mulVec, dotProduct] using h1
  rw [hdiff_eq, htail_eq]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hv : v ∈ S3
  · refine mul_le_mul_of_nonneg_left ?_ (hPt3.nonneg (0, x, y) v)
    rcases hv with h1 | h2
    · rw [h1, sub_self]
      split_ifs <;> norm_num
    · have h1 : (v.2.2.1 : ℝ) - (v.2.1.1 : ℝ) = 1 := by
        exact_mod_cast (by omega : (v.2.2.1 : ℤ) - v.2.1.1 = 1)
      have hne_top : v.1 ≠ top := Fin.ext_iff.not.mpr (by dsimp [top]; have := v.2.2.2; omega)
      rw [h1]; simp [hne_top]
  · rw [exp_smul_apply_eq_zero_of_closed (bdpTripleGenerator_closed hqMinus_zero hqPlus_top)
      huxy hv t, zero_mul, zero_mul]

/-- Hitting-time comparison for birth–death processes:
`m(t) ≤ min (P_0(T_{n-1} > t)) (P_{n-1}(T_0 > t))` for all `t ≥ 0`. -/
theorem bdpMaxDiff_le_hittingTimeTail {n : ℕ} [NeZero n] {qPlus qMinus : Fin n → ℝ}
    (hqMinus_zero : ∀ x : Fin n, x.1 = 0 → qMinus x = 0)
    (hqPlus_top : ∀ x : Fin n, x.1 + 1 = n → qPlus x = 0)
    (hMono : ∀ x y : Fin n, y.1 = x.1 + 1 → qPlus y ≤ qPlus x ∧ qMinus x ≤ qMinus y)
    {t : ℝ} (ht : 0 ≤ t) :
    let top : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
    bdpMaxDiff n qPlus qMinus t ≤
      min (hittingTimeTail (bdpGenerator n qPlus qMinus) top 0 t)
        (hittingTimeTail (bdpGenerator n qPlus qMinus) 0 top t) := by
  have ⟨hqPlus_nn, hqMinus_nn⟩ := bdp_nonneg_of_mono hqMinus_zero hqPlus_top hMono
  intro top
  by_cases hn : 2 ≤ n
  · refine le_min ?_ ?_
    · simp only [bdpMaxDiff, hn, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      exact bdpMean_diff_le_hittingTimeTail_top hqPlus_nn hqMinus_nn hqMinus_zero hqPlus_top
        hMono ht rfl
    · let rev : Fin n ≃ Fin n :=
        { toFun := fun x ↦ ⟨n - 1 - x.1, by omega⟩
          invFun := fun x ↦ ⟨n - 1 - x.1, by omega⟩
          left_inv := fun x ↦ Fin.ext (by dsimp; have := x.2; omega)
          right_inv := fun x ↦ Fin.ext (by dsimp; have := x.2; omega) }
      let qP' : Fin n → ℝ := fun x ↦ qMinus (rev x)
      let qM' : Fin n → ℝ := fun x ↦ qPlus (rev x)
      have hP'nn : ∀ x, 0 ≤ qP' x := fun x ↦ hqMinus_nn (rev x)
      have hM'nn : ∀ x, 0 ≤ qM' x := fun x ↦ hqPlus_nn (rev x)
      have hM'0 : ∀ x : Fin n, x.1 = 0 → qM' x = 0 := fun x _ ↦
        hqPlus_top (rev x) (by dsimp [rev]; omega)
      have hP'top : ∀ x : Fin n, x.1 + 1 = n → qP' x = 0 := fun x _ ↦
        hqMinus_zero (rev x) (by dsimp [rev]; omega)
      have hMono' : ∀ x y : Fin n, y.1 = x.1 + 1 → qP' y ≤ qP' x ∧ qM' x ≤ qM' y := by
        intro x y hxy
        have hrev : (rev x).1 = (rev y).1 + 1 := by dsimp [rev]; have := y.2; omega
        have hM := hMono (rev y) (rev x) hrev
        exact ⟨hM.2, hM.1⟩
      have hconj_L : bdpGenerator n qP' qM' * detKernel (R := ℝ) rev =
          detKernel (R := ℝ) rev * bdpGenerator n qPlus qMinus := by
        refine detKernel_eq_of_offDiag rev (sum_bdpGenerator_row _ _ _) (sum_bdpGenerator_row _ _ _)
          fun u x' hx' ↦ ?_
        have hsum : (∑ z' : Fin n, if rev z' = x' then bdpGenerator n qP' qM' u z' else 0) =
            bdpGenerator n qP' qM' u (rev.symm x') := by
          rw [Finset.sum_eq_single (rev.symm x')]
          · simp
          · intro z' _ hz'; exact ite_eq_right_iff.mpr fun h ↦ (hz' (rev.eq_symm_apply.mpr h)).elim
          · intro h; exact absurd (Finset.mem_univ _) h
        have hne' : u ≠ rev.symm x' := fun h ↦ hx' (by rw [h, rev.apply_symm_apply])
        rw [hsum, bdpGenerator_of_ne _ _ _ hne', bdpGenerator_of_ne _ _ _ hx'.symm]
        dsimp [bdpOffDiag, qP', qM']
        have hup : (rev.symm x' = bdpStepUp u) ↔ (x' = bdpStepDown (rev u)) := by
          dsimp [bdpStepUp, bdpStepDown, rev]
          split_ifs <;> simp [Fin.ext_iff] <;> omega
        have hdn : (rev.symm x' = bdpStepDown u) ↔ (x' = bdpStepUp (rev u)) := by
          dsimp [bdpStepUp, bdpStepDown, rev]
          split_ifs <;> simp [Fin.ext_iff] <;> omega
        simp only [hup, hdn]; exact add_comm _ _
      have hconj_abs : absorbGenerator (bdpGenerator n qP' qM') top * detKernel (R := ℝ) rev =
          detKernel (R := ℝ) rev * absorbGenerator (bdpGenerator n qPlus qMinus) 0 := by
        have hAbsRow1 (z : Fin n) :
            ∑ z' : Fin n, absorbGenerator (bdpGenerator n qP' qM') top z z' = 0 := by
          by_cases hz : z = top <;> simp [absorbGenerator_apply, hz, sum_bdpGenerator_row]
        have hAbsRow2 (z : Fin n) :
            ∑ z' : Fin n, absorbGenerator (bdpGenerator n qPlus qMinus) 0 z z' = 0 := by
          by_cases hz : z = 0 <;> simp [absorbGenerator_apply, hz, sum_bdpGenerator_row]
        refine detKernel_eq_of_offDiag rev hAbsRow1 hAbsRow2 fun u x' hx' ↦ ?_
        have hsum : (∑ z' : Fin n, if rev z' = x' then
            absorbGenerator (bdpGenerator n qP' qM') top u z' else 0) =
            absorbGenerator (bdpGenerator n qP' qM') top u (rev.symm x') := by
          rw [Finset.sum_eq_single (rev.symm x')]
          · simp
          · intro z' _ hz'; exact ite_eq_right_iff.mpr fun h ↦ (hz' (rev.eq_symm_apply.mpr h)).elim
          · intro h; exact absurd (Finset.mem_univ _) h
        have hne' : u ≠ rev.symm x' := fun h ↦ hx' (by rw [h, rev.apply_symm_apply])
        have htop_eq : (u = top) ↔ (rev u = 0) := by
          simp [top, rev, Fin.ext_iff]; omega
        rw [hsum, absorbGenerator_apply, absorbGenerator_apply]
        simp only [htop_eq]
        split_ifs with h0
        · rfl
        · rw [bdpGenerator_of_ne _ _ _ hne', bdpGenerator_of_ne _ _ _ hx'.symm]
          dsimp [bdpOffDiag, qP', qM']
          have hup : (rev.symm x' = bdpStepUp u) ↔ (x' = bdpStepDown (rev u)) := by
            dsimp [bdpStepUp, bdpStepDown, rev]
            split_ifs <;> simp [Fin.ext_iff] <;> omega
          have hdn : (rev.symm x' = bdpStepDown u) ↔ (x' = bdpStepUp (rev u)) := by
            dsimp [bdpStepUp, bdpStepDown, rev]
            split_ifs <;> simp [Fin.ext_iff] <;> omega
          simp only [hup, hdn]; exact add_comm _ _
      have hrev_tail : hittingTimeTail (bdpGenerator n qP' qM') top 0 t =
          hittingTimeTail (bdpGenerator n qPlus qMinus) 0 top t := by
        rw [hittingTimeTail_eq_one_sub (isMarkovGenerator_bdpGenerator hP'nn hM'nn),
          hittingTimeTail_eq_one_sub (isMarkovGenerator_bdpGenerator hqPlus_nn hqMinus_nn)]
        have hfib := sum_exp_smul_fiber_eq rev hconj_abs 0 0 t
        have hrev_top : rev top = 0 := Fin.ext (by dsimp [rev, top]; omega)
        have h0top : (∑ z' : Fin n, if rev z' = 0 then
            NormedSpace.exp (t • absorbGenerator (bdpGenerator n qP' qM') top) 0 z' else 0) =
            NormedSpace.exp (t • absorbGenerator (bdpGenerator n qP' qM') top) 0 top := by
          rw [Finset.sum_eq_single top]
          · simp [hrev_top]
          · intro z' _ hz'
            exact ite_eq_right_iff.mpr fun h ↦
              (hz' (rev.injective (h.trans hrev_top.symm))).elim
          · intro h; exact absurd (Finset.mem_univ _) h
        have hrev0 : rev 0 = top := Fin.ext (by simp [rev, top])
        rw [h0top, hrev0] at hfib
        rw [hfib]
      rw [← hrev_tail]
      simp only [bdpMaxDiff, hn, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      let x : Fin n := ⟨k.1, by omega⟩
      let y : Fin n := ⟨k.1 + 1, by omega⟩
      have hmean_rev : ∀ a : Fin n, bdpMean n qP' qM' t a =
          (n - 1 : ℝ) - bdpMean n qPlus qMinus t (rev a) := by
        intro a
        dsimp [bdpMean]
        simp only [Matrix.mulVec, dotProduct]
        have hrow1 : ∑ b : Fin n, NormedSpace.exp (t • bdpGenerator n qP' qM') a b = 1 :=
          Matrix.sum_exp_smul_row_eq_one (sum_bdpGenerator_row n qP' qM') t a
        calc
          ∑ b : Fin n, NormedSpace.exp (t • bdpGenerator n qP' qM') a b * (b.1 : ℝ)
              = ∑ b : Fin n, NormedSpace.exp (t • bdpGenerator n qP' qM') a b *
                  ((n - 1 : ℝ) - ((rev b).1 : ℝ)) :=
                Finset.sum_congr rfl fun b _ ↦ by
                  have h1 : (b.1 : ℝ) = (n - 1 : ℝ) - ((rev b).1 : ℝ) := by
                    dsimp [rev]
                    have := b.2
                    exact_mod_cast (by omega : (b.1 : ℤ) = (n - 1 : ℤ) - (n - 1 - b.1 : ℕ))
                  rw [h1]
          _ = (n - 1 : ℝ) - ∑ b : Fin n,
                NormedSpace.exp (t • bdpGenerator n qP' qM') a b * ((rev b).1 : ℝ) := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow1, one_mul]
          _ = (n - 1 : ℝ) - ∑ c : Fin n,
                NormedSpace.exp (t • bdpGenerator n qPlus qMinus) (rev a) c * (c.1 : ℝ) := by
                congr 1
                refine Fintype.sum_equiv rev _ _ (fun b ↦ ?_)
                have hfib := sum_exp_smul_fiber_eq rev hconj_L a (rev b) t
                have hb_single : (∑ z' : Fin n, if rev z' = rev b then
                    NormedSpace.exp (t • bdpGenerator n qP' qM') a z' else 0) =
                    NormedSpace.exp (t • bdpGenerator n qP' qM') a b := by
                  rw [Finset.sum_eq_single b]
                  · simp
                  · intro z' _ hz'
                    exact ite_eq_right_iff.mpr fun h ↦ (hz' (rev.injective h)).elim
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hb_single] at hfib
                rw [hfib]
      have hdiff_rev : bdpMean n qPlus qMinus t y - bdpMean n qPlus qMinus t x =
          bdpMean n qP' qM' t (rev x) - bdpMean n qP' qM' t (rev y) := by
        have h1 := hmean_rev (rev x)
        have h2 := hmean_rev (rev y)
        have hrx : rev (rev x) = x := rev.left_inv x
        have hry : rev (rev y) = y := rev.left_inv y
        rw [hrx] at h1; rw [hry] at h2
        linarith
      rw [hdiff_rev]
      have hadj' : (rev x).1 = (rev y).1 + 1 := by
        dsimp [rev, x, y]; have := y.2; omega
      exact bdpMean_diff_le_hittingTimeTail_top hP'nn hM'nn hM'0 hP'top hMono' ht hadj'
  · simp only [bdpMaxDiff, hn, ↓reduceDIte]
    exact le_min (hittingTimeTail_nonneg (isMarkovGenerator_bdpGenerator hqPlus_nn hqMinus_nn)
      top 0 ht) (hittingTimeTail_nonneg (isMarkovGenerator_bdpGenerator hqPlus_nn hqMinus_nn)
      0 top ht)

/-- Non-vacuity witness: 2-state symmetric birth–death chain (`qPlus = [1, 0]`, `qMinus = [0, 1]`)
has `bdpSpectralGap = 2` and satisfies `bdpMaxDiff ≤ exp (-2 * t)`. -/
theorem bdp_fin_two_witness {t : ℝ} (ht : 0 ≤ t) :
    let qP : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let qM : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    bdpSpectralGap 2 qP qM = 2 ∧ bdpMaxDiff 2 qP qM t ≤ Real.exp (-2 * t) := by
  intro qP qM
  have hgap : bdpSpectralGap 2 qP qM = 2 := by
    simp only [bdpSpectralGap, le_refl, ↓reduceDIte]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans_eq ?_)
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · norm_num [qP, qM]
    · fin_cases i; norm_num [qP, qM]
  refine ⟨hgap, ?_⟩
  rw [← hgap]
  exact bdpMaxDiff_le_exp
    (fun i hi ↦ by fin_cases i <;> simp_all [qM])
    (fun i hi ↦ by fin_cases i <;> simp_all [qP])
    (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all [qP, qM]) ht

/-- Intended-domain non-vacuity witness on an inhomogeneous 3-state birth–death chain
(`qPlus = [3, 1, 0]`, `qMinus = [0, 1, 2]`): `bdpSpectralGap = 2` and the entropic contraction,
Grönwall, and hitting-time bounds hold jointly. -/
theorem bdp_inhomogeneous_witness {t : ℝ} (ht : 0 ≤ t) {μ : Fin 3 → ℝ} (hμ : IsProbDist μ) :
    let qP : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then 3 else if i.1 = 1 then 1 else 0
    let qM : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then 0 else if i.1 = 1 then 1 else 2
    bdpSpectralGap 3 qP qM = 2 ∧
      relEntropy (μ ᵥ* NormedSpace.exp (t • bdpGenerator 3 qP qM)) (bdpStationary 3 qP qM) ≤
        Real.exp (-2 * t) * relEntropy μ (bdpStationary 3 qP qM) ∧
      bdpMaxDiff 3 qP qM t ≤
        min (hittingTimeTail (bdpGenerator 3 qP qM) 2 0 t)
          (hittingTimeTail (bdpGenerator 3 qP qM) 0 2 t) := by
  intro qP qM
  have hPp : ∀ x : Fin 3, x.1 + 1 < 3 → 0 < qP x := fun x hx ↦ by
    fin_cases x <;> simp_all [qP]
  have hMp : ∀ x : Fin 3, 0 < x.1 → 0 < qM x := fun x hx ↦ by
    fin_cases x <;> simp_all [qM]
  have hM0 : ∀ x : Fin 3, x.1 = 0 → qM x = 0 := fun x hx ↦ by
    fin_cases x <;> simp_all [qM]
  have hPt : ∀ x : Fin 3, x.1 + 1 = 3 → qP x = 0 := fun x hx ↦ by
    fin_cases x <;> simp_all [qP]
  have hMono : ∀ x y : Fin 3, y.1 = x.1 + 1 → qP y ≤ qP x ∧ qM x ≤ qM y := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [qP, qM]
  have hgap : bdpSpectralGap 3 qP qM = 2 := by
    simp only [bdpSpectralGap, show (2 : ℕ) ≤ 3 by omega, ↓reduceDIte]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq ?_)
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · norm_num [qP, qM]
    · fin_cases i <;> norm_num [qP, qM]
  refine ⟨hgap, ?_, ?_⟩
  · rw [← hgap]
    exact bdp_relEntropy_le_exp hPp hMp hM0 hPt hMono ht hμ
  · exact bdpMaxDiff_le_hittingTimeTail hM0 hPt hMono ht

/-- Simple random walk on `{0, ..., n - 1}` (`qPlus = 1` on `{0, ..., n - 2}`, `qMinus = 1` on
`{1, ..., n - 1}`) has `bdpSpectralGap = 0` for `n ≥ 4`, illustrating why the hitting-time bound
remains informative when `δ = 0`. -/
theorem bdp_srw_spectralGap_eq_zero {n : ℕ} (hn : 4 ≤ n) :
    let qP : Fin n → ℝ := fun x ↦ if x.1 + 1 < n then 1 else 0
    let qM : Fin n → ℝ := fun x ↦ if 0 < x.1 then 1 else 0
    bdpSpectralGap n qP qM = 0 := by
  intro qP qM
  have hn2 : 2 ≤ n := by omega
  simp only [bdpSpectralGap, hn2, ↓reduceDIte]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
  · let idx : Fin (n - 1) := ⟨1, by omega⟩
    have hle := Finset.inf'_le (fun x : Fin (n - 1) ↦
      qP ⟨x.1, by omega⟩ - qP ⟨x.1 + 1, by omega⟩ +
        qM ⟨x.1 + 1, by omega⟩ - qM ⟨x.1, by omega⟩) (Finset.mem_univ idx)
    exact hle.trans_eq (by dsimp [idx, qP, qM]; split_ifs <;> first | omega | norm_num)
  · have hi := i.2
    dsimp [qP, qM]; split_ifs <;> first | omega | norm_num

end BirthAndDeath

end Papers.arxiv_2401_17148
