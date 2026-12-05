module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Schäfer, Jakob Brand, Ulf Leser,
   Botao Peng, Themis Palpanas, "Fast and Exact Similarity Search in less than a Blink of an
   Eye", arXiv:2411.17483, https://arxiv.org/abs/2411.17483. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17483.SFAQuantization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SIMD Branch-Mask Equivalence and Chunked Early Abandoning (`arXiv:2411.17483`)

Formalizes Section 3.6 (`sec:simd_lower_bounding_dist`, `main.tex:421-489`) and Algorithm 3
(`alg:min_dist_fft_sfa`, `main.tex:450-476`) of Schäfer, Brand, Leser, Peng, and Palpanas
(`arXiv:2411.17483`).

## Main definitions

- `simdMaskLower`, `simdMaskUpper`, `simdMaskZero`, `simdDistLower`, `simdDistUpper`,
  `simdLaneDist`: branchless SIMD conditional masks (`UPPER`, `LOWER`, `ZERO`) and masked lane
  distance (`(V_{D_L} and V_{M_L}) or (V_{D_U} and V_{M_U})`, `main.tex:461-466, 482-488`).
- `numChunks`, `chunkSum`, `earlyAbandonAux`, `simdSfaLbdSq`: chunked SIMD aggregation with
  cumulative early abandoning against a best-so-far squared threshold `bsf` (`main.tex:450-481`).
- `simdLiteralOverwriteAux`, `simdLiteralOverwriteSfaLbdSq`: literal non-cumulative assignment
  `D_C ← Sum(V_D)` printed at `alg:min_dist_fft_sfa` line 9 (`main.tex:468`), used solely to
  state the counterexample `not_exact_simdLiteralOverwrite`.

## Main results

- `simdMasks_disjoint`, `simdMasks_exhaustive`, `simdMasks_sum_eq_one`: the three SIMD masks
  form a partition of unity on every lane.
- `simdLaneDist_eq_mind`: exact lane-by-lane equality between the masked SIMD expression and
  Equation (`eq:dist_i`) `mind`.
- `simdSfaLbdSq_le_sfaLbdSq`, `simdSfaLbdSq_eq_sfaLbdSq_of_le`, `simdSfaLbdSq_gt_iff`:
  chunked early abandoning never overestimates `sfaLbdSq`, equals `sfaLbdSq` whenever
  `sfaLbdSq ≤ bsf`, and triggers `bsf < D_C` iff `bsf < sfaLbdSq`.
- `simdSfaLbdSq_pruning_sound`: whenever SIMD early abandoning exceeds `bsf`, the true squared
  Euclidean distance strictly exceeds `bsf` (`bsf < edSq A B`).
- `not_exact_simdLiteralOverwrite`: concrete counterexample demonstrating why cumulative
  aggregation `D_C ← D_C + Sum(V_D)` (as stated in the prose at `main.tex:479`) is necessary
  over the literal overwrite `D_C ← Sum(V_D)` at `main.tex:468`.
-/

public section

namespace Papers.arxiv_2411_17483

/-! ### Conditional Branching Masks (`alg:min_dist_fft_sfa` lines 6–8, `main.tex:461-466`) -/

/-- `LOWER` SIMD mask (`V_{M_L}`, `main.tex:439, 464, 482`): `true` iff `q` lies strictly below
the bin's finite lower breakpoint. -/
noncomputable def simdMaskLower (bin : QuantBin) (q : ℝ) : Bool := by
  classical
  exact match bin.lower with
    | some l => decide (q < l)
    | none => false

/-- `UPPER` SIMD mask (`V_{M_U}`, `main.tex:439, 464, 482`): `true` iff `q` lies strictly above
the bin's finite upper breakpoint. -/
noncomputable def simdMaskUpper (bin : QuantBin) (q : ℝ) : Bool := by
  classical
  exact match bin.upper with
    | some u => decide (u < q)
    | none => false

/-- `ZERO` SIMD mask (`V_{M_Z}`, `main.tex:439, 464, 482`): `true` iff `q` lies within the bin's
interval (neither strictly below `lower` nor strictly above `upper`). -/
noncomputable def simdMaskZero (bin : QuantBin) (q : ℝ) : Bool :=
  !(simdMaskLower bin q || simdMaskUpper bin q)

/-- Lower-branch lane distance (`V_{D_L}`, `main.tex:461`): `l - q` when `lower = some l`. -/
def simdDistLower (bin : QuantBin) (q : ℝ) : ℝ :=
  match bin.lower with
  | some l => l - q
  | none => 0

/-- Upper-branch lane distance (`V_{D_U}`, `main.tex:461`): `q - u` when `upper = some u`. -/
def simdDistUpper (bin : QuantBin) (q : ℝ) : ℝ :=
  match bin.upper with
  | some u => q - u
  | none => 0

/-- Branchless masked SIMD lane distance combining `(V_{D_L} and V_{M_L}) or (V_{D_U} and V_{M_U})`
(`alg:min_dist_fft_sfa` line 8, `main.tex:466`). -/
noncomputable def simdLaneDist (bin : QuantBin) (q : ℝ) : ℝ :=
  (if simdMaskLower bin q then simdDistLower bin q else 0) +
    (if simdMaskUpper bin q then simdDistUpper bin q else 0)

/-- The `LOWER` and `UPPER` masks are mutually exclusive on every valid `QuantBin`. -/
theorem simdMaskLower_and_upper_false (bin : QuantBin) (q : ℝ) :
    ¬ (simdMaskLower bin q = true ∧ simdMaskUpper bin q = true) := by
  classical
  rintro ⟨hl, hu⟩
  rcases bin with ⟨l, u, hv⟩
  cases l with
  | none => simp [simdMaskLower] at hl
  | some l =>
    cases u with
    | none => simp [simdMaskUpper] at hu
    | some u =>
      simp only [simdMaskLower, simdMaskUpper, decide_eq_true_eq] at hl hu
      have hlu : l ≤ u := hv l u rfl rfl
      linarith

/-- Pairwise mutual exclusion of the three SIMD branch masks (`LOWER`, `ZERO`, `UPPER`). -/
theorem simdMasks_disjoint (bin : QuantBin) (q : ℝ) :
    ¬ (simdMaskLower bin q = true ∧ simdMaskUpper bin q = true) ∧
      ¬ (simdMaskLower bin q = true ∧ simdMaskZero bin q = true) ∧
      ¬ (simdMaskUpper bin q = true ∧ simdMaskZero bin q = true) := by
  refine ⟨simdMaskLower_and_upper_false bin q, ?_, ?_⟩
  · rintro ⟨hl, hz⟩
    simp [simdMaskZero, hl] at hz
  · rintro ⟨hu, hz⟩
    simp [simdMaskZero, hu] at hz

/-- Exhaustiveness of the three SIMD branch masks: at least one mask is `true` on every lane. -/
theorem simdMasks_exhaustive (bin : QuantBin) (q : ℝ) :
    simdMaskLower bin q = true ∨ simdMaskZero bin q = true ∨ simdMaskUpper bin q = true := by
  cases hl : simdMaskLower bin q
  · cases hu : simdMaskUpper bin q
    · right; left; simp [simdMaskZero, hl, hu]
    · right; right; rfl
  · left; rfl

/-- Partition-of-unity identity: the indicator bits of `LOWER`, `ZERO`, and `UPPER` sum to `1`. -/
theorem simdMasks_sum_eq_one (bin : QuantBin) (q : ℝ) :
    (if simdMaskLower bin q then (1 : ℕ) else 0) +
      (if simdMaskZero bin q then (1 : ℕ) else 0) +
      (if simdMaskUpper bin q then (1 : ℕ) else 0) = 1 := by
  have hdisj := simdMaskLower_and_upper_false bin q
  cases hl : simdMaskLower bin q <;> cases hu : simdMaskUpper bin q
  · simp [simdMaskZero, hl, hu]
  · simp [simdMaskZero, hl, hu]
  · simp [simdMaskZero, hl, hu]
  · exact absurd ⟨hl, hu⟩ hdisj

/-- Exact lane-by-lane equivalence between Algorithm 3's masked SIMD distance `simdLaneDist`
(`main.tex:461-466`) and Equation (`eq:dist_i`) `mind` (`main.tex:314-319`). -/
theorem simdLaneDist_eq_mind (bin : QuantBin) (q : ℝ) :
    simdLaneDist bin q = mind bin q := by
  classical
  have hdisj := simdMaskLower_and_upper_false bin q
  cases hl : bin.lower with
  | none =>
    cases hu : bin.upper with
    | none =>
      have hmem : bin.Contains q := (QuantBin.contains_iff _ _).mpr
        ⟨fun l h ↦ (by rw [hl] at h; cases h), fun u h ↦ (by rw [hu] at h; cases h)⟩
      rw [mind_eq_zero_of_contains hmem]
      simp [simdLaneDist, simdMaskLower, simdMaskUpper, hl, hu]
    | some u =>
      by_cases hub : u < q
      · rw [mind_eq_sub_upper hu hub]
        simp [simdLaneDist, simdMaskLower, simdMaskUpper, simdDistUpper, hl, hu, hub]
      · have hmem : bin.Contains q := (QuantBin.contains_iff _ _).mpr
          ⟨fun l h ↦ (by rw [hl] at h; cases h),
           fun u' h ↦ (by rw [hu] at h; cases h; linarith)⟩
        rw [mind_eq_zero_of_contains hmem]
        simp [simdLaneDist, simdMaskLower, simdMaskUpper, hl, hu, hub]
  | some l =>
    by_cases hql : q < l
    · rw [mind_eq_lower_sub hl hql]
      have hml : simdMaskLower bin q = true := by simp [simdMaskLower, hl, hql]
      have hmu : simdMaskUpper bin q = false := by
        cases hmu' : simdMaskUpper bin q
        · rfl
        · exact absurd ⟨hml, hmu'⟩ hdisj
      simp [simdLaneDist, hml, hmu, simdDistLower, hl]
    · cases hu : bin.upper with
      | none =>
        have hmem : bin.Contains q := (QuantBin.contains_iff _ _).mpr
          ⟨fun l' h ↦ by rw [hl] at h; cases h; linarith,
           fun u h ↦ by rw [hu] at h; cases h⟩
        rw [mind_eq_zero_of_contains hmem]
        simp [simdLaneDist, simdMaskLower, simdMaskUpper, hl, hu, hql]
      | some u =>
        by_cases hub : u < q
        · rw [mind_eq_sub_upper hu hub]
          simp [simdLaneDist, simdMaskLower, simdMaskUpper, simdDistUpper, hl, hu, hql, hub]
        · have hmem : bin.Contains q := (QuantBin.contains_iff _ _).mpr
            ⟨fun l' h ↦ by rw [hl] at h; cases h; linarith,
             fun u' h ↦ by rw [hu] at h; cases h; linarith⟩
          rw [mind_eq_zero_of_contains hmem]
          simp [simdLaneDist, simdMaskLower, simdMaskUpper, hl, hu, hql, hub]

/-! ### Chunked SIMD Aggregation and Early Abandoning (`alg:min_dist_fft_sfa`) -/

/-- Number of SIMD chunks of width `chunkWidth` needed to cover `l` Fourier features
(`⌈l / chunkWidth⌉`). -/
def numChunks (l chunkWidth : ℕ) : ℕ :=
  (l + chunkWidth - 1) / chunkWidth

/-- Sum of `term j` over the `c`-th SIMD chunk (`j.val / chunkWidth = c`). -/
def chunkSum {l : ℕ} (chunkWidth : ℕ) (term : Fin l → ℝ) (c : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin l ↦ j.val / chunkWidth = c, term j

/-- Every chunk sum of nonnegative terms is nonnegative. -/
theorem chunkSum_nonneg {l : ℕ} (chunkWidth : ℕ) {term : Fin l → ℝ} (ht : ∀ j, 0 ≤ term j)
    (c : ℕ) :
    0 ≤ chunkSum chunkWidth term c :=
  Finset.sum_nonneg fun j _ ↦ ht j

/-- Summing `chunkSum` over all `numChunks l chunkWidth` chunks recovers `∑ j : Fin l, term j`. -/
theorem sum_chunkSum_eq_sum {l chunkWidth : ℕ} (hw : 0 < chunkWidth) (term : Fin l → ℝ) :
    ∑ c ∈ Finset.range (numChunks l chunkWidth), chunkSum chunkWidth term c =
      ∑ j : Fin l, term j := by
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin l)),
      j.val / chunkWidth ∈ Finset.range (numChunks l chunkWidth) := by
    intro j _
    rw [Finset.mem_range, numChunks]
    have hj : j.val < l := j.isLt
    have hlt : j.val / chunkWidth < (l + chunkWidth - 1) / chunkWidth := by
      have hdiv : j.val / chunkWidth * chunkWidth ≤ j.val := Nat.div_mul_le_self j.val chunkWidth
      have hmul : (j.val / chunkWidth + 1) * chunkWidth ≤ l + chunkWidth - 1 := by
        have h1 : (j.val / chunkWidth + 1) * chunkWidth =
            j.val / chunkWidth * chunkWidth + chunkWidth := by ring
        omega
      have hle := Nat.div_le_div_right (c := chunkWidth) hmul
      rw [Nat.mul_div_cancel _ hw] at hle
      omega
    exact hlt
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps term
  simpa [chunkSum] using hfiber

/-- Generic chunk-by-chunk cumulative loop with early abandoning (`alg:min_dist_fft_sfa`
lines 2–15 with cumulative aggregation as in `main.tex:479`): adds `chunkFn idx` to `acc` and
returns immediately if `bsf < acc + chunkFn idx`. -/
noncomputable def earlyAbandonAux (chunkFn : ℕ → ℝ) (bsf : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, acc => acc
  | rem + 1, idx, acc => by
    classical
    let nextAcc := acc + chunkFn idx
    exact if bsf < nextAcc then nextAcc else earlyAbandonAux chunkFn bsf rem (idx + 1) nextAcc

/-- `earlyAbandonAux` is bounded below by its starting accumulator `acc`. -/
theorem earlyAbandonAux_ge_acc {chunkFn : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ chunkFn k) (bsf : ℝ) :
    ∀ (m idx : ℕ) (acc : ℝ), acc ≤ earlyAbandonAux chunkFn bsf m idx acc := by
  intro m
  induction m with
  | zero => intro _ acc; exact le_rfl
  | succ rem ih =>
    intro idx acc
    classical
    simp only [earlyAbandonAux]
    split_ifs
    · linarith [hnonneg idx]
    · exact le_trans (by linarith [hnonneg idx]) (ih (idx + 1) (acc + chunkFn idx))

/-- `earlyAbandonAux` never exceeds the full cumulative sum `acc + ∑ r < m, chunkFn (idx + r)`. -/
theorem earlyAbandonAux_le_total {chunkFn : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ chunkFn k) (bsf : ℝ) :
    ∀ (m idx : ℕ) (acc : ℝ),
      earlyAbandonAux chunkFn bsf m idx acc ≤
        acc + ∑ r ∈ Finset.range m, chunkFn (idx + r) := by
  intro m
  induction m with
  | zero => intro _ acc; simp [earlyAbandonAux]
  | succ rem ih =>
    intro idx acc
    classical
    simp only [earlyAbandonAux]
    have hsplit : ∑ r ∈ Finset.range (rem + 1), chunkFn (idx + r) =
        chunkFn idx + ∑ r ∈ Finset.range rem, chunkFn (idx + 1 + r) := by
      rw [Finset.sum_range_succ']
      have hshift : ∑ r ∈ Finset.range rem, chunkFn (idx + (r + 1)) =
          ∑ r ∈ Finset.range rem, chunkFn (idx + 1 + r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1; omega
      rw [add_zero, hshift, add_comm]
    rw [hsplit]
    split_ifs
    · have hsum_nn : 0 ≤ ∑ r ∈ Finset.range rem, chunkFn (idx + 1 + r) :=
        Finset.sum_nonneg fun _ _ ↦ hnonneg _
      linarith
    · have hih := ih (idx + 1) (acc + chunkFn idx)
      linarith

/-- If the full cumulative sum is `≤ bsf`, early abandoning never triggers and `earlyAbandonAux`
returns the exact total. -/
theorem earlyAbandonAux_eq_total_of_le {chunkFn : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ chunkFn k)
    (bsf : ℝ) :
    ∀ (m idx : ℕ) (acc : ℝ),
      acc + ∑ r ∈ Finset.range m, chunkFn (idx + r) ≤ bsf →
      earlyAbandonAux chunkFn bsf m idx acc =
        acc + ∑ r ∈ Finset.range m, chunkFn (idx + r) := by
  intro m
  induction m with
  | zero => intro _ acc _; simp [earlyAbandonAux]
  | succ rem ih =>
    intro idx acc hle
    classical
    simp only [earlyAbandonAux]
    have hsplit : ∑ r ∈ Finset.range (rem + 1), chunkFn (idx + r) =
        chunkFn idx + ∑ r ∈ Finset.range rem, chunkFn (idx + 1 + r) := by
      rw [Finset.sum_range_succ']
      have hshift : ∑ r ∈ Finset.range rem, chunkFn (idx + (r + 1)) =
          ∑ r ∈ Finset.range rem, chunkFn (idx + 1 + r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1; omega
      rw [add_zero, hshift, add_comm]
    rw [hsplit] at hle ⊢
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.range rem, chunkFn (idx + 1 + r) :=
      Finset.sum_nonneg fun _ _ ↦ hnonneg _
    have hnot : ¬ (bsf < acc + chunkFn idx) := by linarith
    split_ifs
    rw [ih (idx + 1) (acc + chunkFn idx) (by linarith)]
    ring

/-- Exact threshold equivalence: whenever `acc ≤ bsf`, early abandoning returns a value strictly
exceeding `bsf` iff the full cumulative sum strictly exceeds `bsf`. -/
theorem earlyAbandonAux_gt_iff {chunkFn : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ chunkFn k) (bsf : ℝ)
    (m idx : ℕ) {acc : ℝ} :
    bsf < earlyAbandonAux chunkFn bsf m idx acc ↔
      bsf < acc + ∑ r ∈ Finset.range m, chunkFn (idx + r) := by
  constructor
  · intro hgt
    exact lt_of_lt_of_le hgt (earlyAbandonAux_le_total hnonneg bsf m idx acc)
  · intro hgt
    by_contra hle
    have hnot : earlyAbandonAux chunkFn bsf m idx acc ≤ bsf := not_lt.mp hle
    -- Proceed by induction directly to prove `bsf < total → bsf < earlyAbandonAux`.
    have hfwd : ∀ (k i : ℕ) (a : ℝ),
        bsf < a + ∑ r ∈ Finset.range k, chunkFn (i + r) →
        bsf < earlyAbandonAux chunkFn bsf k i a := by
      intro k
      induction k with
      | zero => intro _ a ha; simpa [earlyAbandonAux] using ha
      | succ rem ih =>
        intro i a ha
        classical
        simp only [earlyAbandonAux]
        split_ifs with h
        · exact h
        · refine ih (i + 1) (a + chunkFn i) ?_
          have hsplit : ∑ r ∈ Finset.range (rem + 1), chunkFn (i + r) =
              chunkFn i + ∑ r ∈ Finset.range rem, chunkFn (i + 1 + r) := by
            rw [Finset.sum_range_succ']
            have hshift : ∑ r ∈ Finset.range rem, chunkFn (i + (r + 1)) =
                ∑ r ∈ Finset.range rem, chunkFn (i + 1 + r) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              congr 1; omega
            rw [add_zero, hshift, add_comm]
          rw [hsplit] at ha
          linarith
    exact absurd (hfwd m idx acc hgt) (not_lt.mpr hnot)

/-- Weighted squared masked SIMD lane term for feature `j`. -/
noncomputable def simdLaneTerm {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (word : SFAWord l α) (B : DataSeries n) (j : Fin l) : ℝ :=
  featureWeight n (model.features j) *
    simdLaneDist ((model.tables j).binOfSymbol (word j)) (featureVal B (model.features j)) ^ 2

/-- Algorithm 3 (`alg:min_dist_fft_sfa`, `main.tex:450-481`): SIMD-optimized SFA squared lower-bound
distance calculation with branchless masks and chunked cumulative early abandoning. -/
noncomputable def simdSfaLbdSq {n l α : ℕ} [NeZero n] (chunkWidth : ℕ) (model : SFAModel n l α)
    (word : SFAWord l α) (B : DataSeries n) (bsf : ℝ) : ℝ :=
  earlyAbandonAux (chunkSum chunkWidth (simdLaneTerm model word B)) bsf
    (numChunks l chunkWidth) 0 0

private lemma sum_simdLaneTerm_eq_sfaLbdSq {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (word : SFAWord l α) (B : DataSeries n) :
    ∑ j : Fin l, simdLaneTerm model word B j = sfaLbdSq model word B := by
  rw [sfaLbdSq_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [simdLaneTerm, simdLaneDist_eq_mind]

private lemma chunkSum_simdLaneTerm_nonneg {n l α : ℕ} [NeZero n] (chunkWidth : ℕ)
    (model : SFAModel n l α) (word : SFAWord l α) (B : DataSeries n) (c : ℕ) :
    0 ≤ chunkSum chunkWidth (simdLaneTerm model word B) c :=
  chunkSum_nonneg chunkWidth (fun _ ↦ mul_nonneg (featureWeight_nonneg n _) (sq_nonneg _)) c

/-- `simdSfaLbdSq` is always nonnegative. -/
theorem simdSfaLbdSq_nonneg {n l α : ℕ} [NeZero n] (chunkWidth : ℕ) (model : SFAModel n l α)
    (word : SFAWord l α) (B : DataSeries n) (bsf : ℝ) :
    0 ≤ simdSfaLbdSq chunkWidth model word B bsf :=
  earlyAbandonAux_ge_acc (chunkSum_simdLaneTerm_nonneg chunkWidth model word B) bsf
    (numChunks l chunkWidth) 0 0

/-- Algorithm 3 (`simdSfaLbdSq`) never overestimates the full SFA squared lower bound `sfaLbdSq`. -/
theorem simdSfaLbdSq_le_sfaLbdSq {n l α : ℕ} [NeZero n] {chunkWidth : ℕ} (hw : 0 < chunkWidth)
    (model : SFAModel n l α) (word : SFAWord l α) (B : DataSeries n) (bsf : ℝ) :
    simdSfaLbdSq chunkWidth model word B bsf ≤ sfaLbdSq model word B := by
  have hle := earlyAbandonAux_le_total (chunkSum_simdLaneTerm_nonneg chunkWidth model word B) bsf
    (numChunks l chunkWidth) 0 0
  have hsum : (0 : ℝ) + ∑ r ∈ Finset.range (numChunks l chunkWidth),
      chunkSum chunkWidth (simdLaneTerm model word B) (0 + r) = sfaLbdSq model word B := by
    simp only [zero_add]
    rw [sum_chunkSum_eq_sum hw, sum_simdLaneTerm_eq_sfaLbdSq]
  rwa [hsum] at hle

/-- Whenever `sfaLbdSq model word B ≤ bsf`, early abandoning never fires and Algorithm 3 returns
`sfaLbdSq model word B` exactly. -/
theorem simdSfaLbdSq_eq_sfaLbdSq_of_le {n l α : ℕ} [NeZero n] {chunkWidth : ℕ}
    (hw : 0 < chunkWidth) (model : SFAModel n l α) (word : SFAWord l α) (B : DataSeries n)
    {bsf : ℝ} (hle : sfaLbdSq model word B ≤ bsf) :
    simdSfaLbdSq chunkWidth model word B bsf = sfaLbdSq model word B := by
  have hsum : (0 : ℝ) + ∑ r ∈ Finset.range (numChunks l chunkWidth),
      chunkSum chunkWidth (simdLaneTerm model word B) (0 + r) = sfaLbdSq model word B := by
    simp only [zero_add]
    rw [sum_chunkSum_eq_sum hw, sum_simdLaneTerm_eq_sfaLbdSq]
  rw [simdSfaLbdSq, earlyAbandonAux_eq_total_of_le
    (chunkSum_simdLaneTerm_nonneg chunkWidth model word B) bsf (numChunks l chunkWidth) 0 0
    (hsum.symm ▸ hle), hsum]

/-- Exact pruning equivalence for Algorithm 3 (`main.tex:450-481`): for any positive SIMD width
`chunkWidth`, the early-abandoned result exceeds `bsf` iff the full `sfaLbdSq` exceeds `bsf`. -/
theorem simdSfaLbdSq_gt_iff {n l α : ℕ} [NeZero n] {chunkWidth : ℕ} (hw : 0 < chunkWidth)
    (model : SFAModel n l α) (word : SFAWord l α) (B : DataSeries n) (bsf : ℝ) :
    bsf < simdSfaLbdSq chunkWidth model word B bsf ↔ bsf < sfaLbdSq model word B := by
  have hsum : (0 : ℝ) + ∑ r ∈ Finset.range (numChunks l chunkWidth),
      chunkSum chunkWidth (simdLaneTerm model word B) (0 + r) = sfaLbdSq model word B := by
    simp only [zero_add]
    rw [sum_chunkSum_eq_sum hw, sum_simdLaneTerm_eq_sfaLbdSq]
  rw [simdSfaLbdSq, earlyAbandonAux_gt_iff
    (chunkSum_simdLaneTerm_nonneg chunkWidth model word B) bsf (numChunks l chunkWidth) 0, hsum]

/-- Pruning soundness of Algorithm 3: if SIMD early abandoning exceeds `bsf`, then the true squared
Euclidean distance strictly exceeds `bsf` (`bsf < edSq A B`), so pruning `A` is exact. -/
theorem simdSfaLbdSq_pruning_sound {n l α : ℕ} [NeZero n] {chunkWidth : ℕ} (hw : 0 < chunkWidth)
    (model : SFAModel n l α) (A B : DataSeries n) {bsf : ℝ}
    (hgt : bsf < simdSfaLbdSq chunkWidth model (sfaTransform model A) B bsf) :
    bsf < edSq A B :=
  lt_of_lt_of_le ((simdSfaLbdSq_gt_iff hw model (sfaTransform model A) B bsf).mp hgt)
    (sfaLbdSq_le_edSq model A B)

/-! ### Source Discrepancy Note (`alg:min_dist_fft_sfa` line 9, `main.tex:468`) -/

/-- Literal non-cumulative assignment `D_C ← Sum(V_D)` printed at `alg:min_dist_fft_sfa` line 9
(`main.tex:468`), overwriting `D_C` on each chunk instead of accumulating `D_C ← D_C + Sum(V_D)`
as described in the prose (`main.tex:479`). -/
noncomputable def simdLiteralOverwriteAux (chunkFn : ℕ → ℝ) (bsf : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, last => last
  | rem + 1, idx, _ => by
    classical
    let cur := chunkFn idx
    exact if bsf < cur then cur else simdLiteralOverwriteAux chunkFn bsf rem (idx + 1) cur

/-- Literal overwrite version of Algorithm 3 (`main.tex:468`). -/
noncomputable def simdLiteralOverwriteSfaLbdSq {n l α : ℕ} [NeZero n] (chunkWidth : ℕ)
    (model : SFAModel n l α) (word : SFAWord l α) (B : DataSeries n) (bsf : ℝ) : ℝ :=
  simdLiteralOverwriteAux (chunkSum chunkWidth (simdLaneTerm model word B)) bsf
    (numChunks l chunkWidth) 0 0

/-- Counterexample showing that the literal overwrite `D_C ← Sum(V_D)` in `alg:min_dist_fft_sfa`
line 9 (`main.tex:468`) disagrees with `sfaLbdSq` across two chunks and fails to trigger pruning
even when `bsf < sfaLbdSq`: on `DataSeries 4` with `l = 2` distinct Fourier features, `α = 2`
bins, `chunkWidth = 1`, and `bsf = 3`, each chunk contributes `2` (total `sfaLbdSq = 4 > 3`), yet
the literal overwrite returns `2 ≤ 3`. -/
theorem not_exact_simdLiteralOverwrite :
    ∃ (model : SFAModel 4 2 2) (A B : DataSeries 4) (bsf : ℝ),
      0 < bsf ∧
      bsf < sfaLbdSq model (sfaTransform model A) B ∧
      simdLiteralOverwriteSfaLbdSq 1 model (sfaTransform model A) B bsf ≤ bsf ∧
      simdLiteralOverwriteSfaLbdSq 1 model (sfaTransform model A) B bsf ≠
        sfaLbdSq model (sfaTransform model A) B := by
  let f₀ : FourierFeature 4 := ⟨⟨1, by omega⟩, by decide, .re⟩
  let f₁ : FourierFeature 4 := ⟨⟨1, by omega⟩, by decide, .im⟩
  have hf_ne : f₀ ≠ f₁ := by
    intro h
    have hp := congrArg FourierFeature.part h
    simp [f₀, f₁] at hp
  let tab : BreakpointTable 2 :=
    { hα := by omega
      cut := fun _ ↦ 0
      mono := fun _ _ _ ↦ le_rfl }
  let model : SFAModel 4 2 2 :=
    { features := fun j ↦ if j.val = 0 then f₀ else f₁
      features_injective := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hf_ne
        · exact absurd hij.symm hf_ne
        · rfl
      tables := fun _ ↦ tab }
  let A : DataSeries 4 := WithLp.toLp 2 ![-1, 1, 1, -1]
  let B : DataSeries 4 := WithLp.toLp 2 ![1, -1, -1, 1]
  have h4 : (Real.sqrt (4 : ℝ) : ℂ) = 2 := by
    have hsq : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hexp0 : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (0 : ℂ) * (1 : ℂ) / (4 : ℂ)) = 1 := by
    simp
  have hexp1 :
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (1 : ℂ) / (4 : ℂ)) = -Complex.I := by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (1 : ℂ) / (4 : ℂ) =
        (-(Real.pi / 2) : ℝ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp
  have hexp2 :
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (2 : ℂ) * (1 : ℂ) / (4 : ℂ)) = -1 := by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (2 : ℂ) * (1 : ℂ) / (4 : ℂ) =
        (-(Real.pi) : ℝ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp
  have hexp3 :
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (3 : ℂ) * (1 : ℂ) / (4 : ℂ)) = Complex.I := by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (3 : ℂ) * (1 : ℂ) / (4 : ℂ) =
        (-2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (1 : ℂ) / (4 : ℂ)) +
          (-2 * (Real.pi : ℂ) * Complex.I * (2 : ℂ) * (1 : ℂ) / (4 : ℂ)) := by
      ring
    rw [harg, Complex.exp_add, hexp1, hexp2]
    ring
  have hdftA1 : unitaryDft A ⟨1, by omega⟩ = (-1 : ℂ) - Complex.I := by
    rw [unitaryDft_apply_exp, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    have h3cast : (((3 : Fin 4).val : ℕ) : ℂ) = 3 := by norm_num
    rw [h3cast, hexp0, hexp1, hexp2, hexp3, h4]
    norm_num [A]
    ring
  have hdftB1 : unitaryDft B ⟨1, by omega⟩ = (1 : ℂ) + Complex.I := by
    rw [unitaryDft_apply_exp, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    have h3cast : (((3 : Fin 4).val : ℕ) : ℂ) = 3 := by norm_num
    rw [h3cast, hexp0, hexp1, hexp2, hexp3, h4]
    norm_num [B]
    ring
  have hq_neg1 : tab.quantize (-1) = (0 : Fin 2) := by
    by_cases h0 : (tab.quantize (-1)).val = 0
    · exact Fin.ext h0
    · have hpos : 0 < (tab.quantize (-1)).val := by omega
      have hbin := (QuantBin.containsHalfOpen_iff _ _).mp (tab.containsHalfOpen_quantize (-1))
      have hlo : (0 : ℝ) ≤ -1 :=
        hbin.1 0 (tab.binOfSymbol_lower_of_pos hpos)
      linarith
  have hqA0 : tab.quantize (featureVal A f₀) = (0 : Fin 2) := by
    have hf : featureVal A f₀ = -1 := by rw [featureVal_re, hdftA1]; simp
    rw [hf, hq_neg1]
  have hqA1 : tab.quantize (featureVal A f₁) = (0 : Fin 2) := by
    have hf : featureVal A f₁ = -1 := by rw [featureVal_im, hdftA1]; simp
    rw [hf, hq_neg1]
  have hterm0 : simdLaneTerm model (sfaTransform model A) B (0 : Fin 2) = 2 := by
    rw [simdLaneTerm, simdLaneDist_eq_mind, sfaTransform_apply]
    have hfeat : model.features (0 : Fin 2) = f₀ := rfl
    have htab : model.tables (0 : Fin 2) = tab := rfl
    rw [hfeat, htab, hqA0]
    have hB0 : featureVal B f₀ = 1 := by rw [featureVal_re, hdftB1]; simp
    have hup : (tab.binOfSymbol (0 : Fin 2)).upper = some 0 :=
      tab.binOfSymbol_upper_of_lt (by decide)
    rw [hB0, mind_eq_sub_upper hup (by norm_num),
      featureWeight_eq_two (show 0 < f₀.freq.val by decide) (show 2 * f₀.freq.val < 4 by decide)]
    norm_num
  have hterm1 : simdLaneTerm model (sfaTransform model A) B (1 : Fin 2) = 2 := by
    rw [simdLaneTerm, simdLaneDist_eq_mind, sfaTransform_apply]
    have hfeat : model.features (1 : Fin 2) = f₁ := rfl
    have htab : model.tables (1 : Fin 2) = tab := rfl
    rw [hfeat, htab, hqA1]
    have hB1 : featureVal B f₁ = 1 := by rw [featureVal_im, hdftB1]; simp
    have hup : (tab.binOfSymbol (0 : Fin 2)).upper = some 0 :=
      tab.binOfSymbol_upper_of_lt (by decide)
    rw [hB1, mind_eq_sub_upper hup (by norm_num),
      featureWeight_eq_two (show 0 < f₁.freq.val by decide) (show 2 * f₁.freq.val < 4 by decide)]
    norm_num
  have hsfa : sfaLbdSq model (sfaTransform model A) B = 4 := by
    rw [← sum_simdLaneTerm_eq_sfaLbdSq, Fin.sum_univ_two, hterm0, hterm1]
    norm_num
  have hchunk0 : chunkSum 1 (simdLaneTerm model (sfaTransform model A) B) 0 = 2 := by
    rw [chunkSum]
    have hflt : (Finset.univ.filter fun j : Fin 2 ↦ j.val / 1 = 0) = {(0 : Fin 2)} := by decide
    rw [hflt, Finset.sum_singleton, hterm0]
  have hchunk1 : chunkSum 1 (simdLaneTerm model (sfaTransform model A) B) 1 = 2 := by
    rw [chunkSum]
    have hflt : (Finset.univ.filter fun j : Fin 2 ↦ j.val / 1 = 1) = {(1 : Fin 2)} := by decide
    rw [hflt, Finset.sum_singleton, hterm1]
  have hov : simdLiteralOverwriteSfaLbdSq 1 model (sfaTransform model A) B 3 = 2 := by
    classical
    have hnc : numChunks 2 1 = 2 := by decide
    rw [simdLiteralOverwriteSfaLbdSq, hnc]
    simp only [simdLiteralOverwriteAux, hchunk0, hchunk1]
    norm_num
  refine ⟨model, A, B, 3, by norm_num, ?_, ?_, ?_⟩
  · rw [hsfa]; norm_num
  · rw [hov]; norm_num
  · rw [hov, hsfa]; norm_num

end Papers.arxiv_2411_17483
