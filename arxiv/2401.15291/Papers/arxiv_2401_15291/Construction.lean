module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorsa Fathollahi, Mary Wootters, "Improved
   Construction of Robust Gray Code", arXiv:2401.15291 (v1), https://arxiv.org/abs/2401.15291v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2401_15291.Chunks

/-!
# Robust Gray Code Construction and Structural Properties

Formalizes the prefix offsets `rOffset`, block size `blockLengthN`, repaired `lem:computer`,
block index decomposition `(locateBlock, jBar)` (`def:bar`), the robust Gray code `encG`
(`def:calg`), and all core structural properties: `obs:graycode`, `obs:rate`, `obs:unary`,
`lemma:one-broken-chunk`, `lem:repetition-differ`, and `lem:injective`.

## Main declarations

- `Papers.arxiv_2401_15291.rOffset`, `blockLengthN`: cumulative Hamming transition offsets
  `r_i = ∑_{ℓ < i} Δ(w_ℓ, w_{ℓ+1})` and `N = r_{2^k - 1}`.
- `Papers.arxiv_2401_15291.computeR_eq_rOffset`: repaired `lem:computer` (`computeR D A i = r_i`).
- `Papers.arxiv_2401_15291.locateBlock`, `jBar`: block decomposition `j ∈ [r_i, r_{i+1})`,
  `j̄ = j - r_i`.
- `Papers.arxiv_2401_15291.encG`: Gray code encoding `g_j` (`def:calg`).
- `Papers.arxiv_2401_15291.encG_isGrayCode`: `obs:graycode` (`Δ(g_j, g_{j+1}) = 1`).
- `Papers.arxiv_2401_15291.encG_rate_bounds`, `encG_rate_tendsto`: `obs:rate` (finite and
  asymptotic `R / 2` rate theorems).
- `Papers.arxiv_2401_15291.encG_add_wWord_restrict_eq_unaryEnc`: `obs:unary`.
- `Papers.arxiv_2401_15291.encG_one_broken_chunk`, `encG_repetition_differ`:
  `lemma:one-broken-chunk` and `lem:repetition-differ`.
- `Papers.arxiv_2401_15291.encG_injective`: `lem:injective`.

## Source correspondence

Corresponds to `arxiv_version.tex` (`arXiv:2401.15291v1`):
- `\label{def:calg}`, `\label{def:bar}` (`L198–L222`): `rOffset`, `blockLengthN`, `locateBlock`,
  `jBar`, `hVec`, `crossoverPos`, `encG`, `encG_eq_pref_suff`.
- `\label{obs:graycode}` (`L226–L229`): `encG_isGrayCode`.
- `\label{obs:rate}` (`L230–L232`): `encG_rate_bounds`, `encG_rate_tendsto`.
- `\label{obs:unary}` (`L233–L240`): `encG_add_wWord_restrict_eq_unaryEnc`.
- `\label{lem:injective}` (`L244–L264`): `encG_injective`.
- `\label{lemma:one-broken-chunk}` (`L283–L291`): `encG_one_broken_chunk`.
- `\label{lem:repetition-differ}` (`L301–L311`): `encG_repetition_differ`.
- `\label{lem:computer}` (`L372–L380`): `computeR_eq_rOffset`.

## Formalization Notes

- In `def:calg` (`L200`), `N = r_{2^k}` references `w_{2^k}` which is outside `{0, ..., 2^k - 1}`;
  the partition `{0, ..., N - 1} = ⊔_{i=0}^{2^k - 2} [r_i, r_{i+1})` (`def:bar`, `L518`, `L565`)
  uses `N = r_{2^k - 1}`.
- In `lem:computer` (`L372–L380`), `computeR` uses the repaired `3 * i * D` and
  `⌊(i + 2^z) / 2^{z+1}⌋` formula (literal `alg:compr` fails; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2401_15291

/-! ### Offsets `r_i`, `N`, and `lem:computer` -/

/-- Prefix transition offset `r_i = ∑_{ℓ < i} Δ(w_ℓ, w_{ℓ+1})` (`def:calg`). -/
def rOffset {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (i : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range i, hammingDist (wWord D A ℓ) (wWord D A (ℓ + 1))

lemma rOffset_def {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (i : ℕ) :
    rOffset D A i = ∑ ℓ ∈ Finset.range i, hammingDist (wWord D A ℓ) (wWord D A (ℓ + 1)) := (rfl)

@[simp]
lemma rOffset_zero {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    rOffset D A 0 = 0 := by
  simp [rOffset_def]

lemma rOffset_succ {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (i : ℕ) :
    rOffset D A (i + 1) = rOffset D A i + hammingDist (wWord D A i) (wWord D A (i + 1)) := by
  simp [rOffset_def, Finset.sum_range_succ]

lemma rOffset_mono {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Monotone (rOffset D A) := by
  intro i j hij
  rw [rOffset_def, rOffset_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

lemma row_hammingNorm_ge_minDist {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (z : Fin k) :
    codeMinDist C ≤ hammingNorm (A.row z) := by
  have hmem : A.row z ∈ C := by
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C A).mp hG]
    exact Matrix.row_mem_generatedBy A z
  have hne : A.row z ≠ 0 := hli.ne_zero z
  rw [codeMinDist_def]
  exact Set.hammingMinDist_le_hammingNorm C.zero_mem hmem hne

lemma hammingDist_wWord_succ_bounds {k n ℓ : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (h : ℓ + 1 < 2 ^ k) :
    5 * codeMinDist C ≤ hammingDist (wWord (codeMinDist C) A ℓ) (wWord (codeMinDist C) A (ℓ + 1)) ∧
      hammingDist (wWord (codeMinDist C) A ℓ) (wWord (codeMinDist C) A (ℓ + 1)) ≤
        blockLen n (codeMinDist C) := by
  rw [hammingDist_wWord_succ (codeMinDist C) A h]
  have hrow := row_hammingNorm_ge_minDist hG hli (brcFlipIndex k ℓ h)
  have hle_n : hammingNorm (A.row (brcFlipIndex k ℓ h)) ≤ n := by
    simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := A.row (brcFlipIndex k ℓ h)))
  rw [blockLen_def]
  omega

lemma rOffset_strictMono_lt {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) {i j : ℕ} (hij : i < j) (hj : j < 2 ^ k) :
    rOffset (codeMinDist C) A i < rOffset (codeMinDist C) A j := by
  have hD : 0 < codeMinDist C := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  have hstep : ∀ m, m + 1 < 2 ^ k →
      rOffset (codeMinDist C) A m < rOffset (codeMinDist C) A (m + 1) := by
    intro m hm
    rw [rOffset_succ]
    have hlow := (hammingDist_wWord_succ_bounds hG hli hm).1
    omega
  have hij_le : i + 1 ≤ j := hij
  exact lt_of_lt_of_le (hstep i (by omega)) (rOffset_mono (codeMinDist C) A hij_le)

/-- Repaired `lem:computer` (`L372–L380`): `computeR D A i = rOffset D A i` for all `i < 2 ^ k`. -/
lemma computeR_eq_rOffset {k n i : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (hi : i < 2 ^ k) : computeR D A i = rOffset D A i := by
  rw [computeR_eq_sum D A hi, rOffset_def,
    ← Finset.sum_attach (Finset.range i) (fun ℓ ↦ hammingDist (wWord D A ℓ) (wWord D A (ℓ + 1)))]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hℓ : ℓ.1 + 1 < 2 ^ k := by have := Finset.mem_range.mp ℓ.2; omega
  exact (hammingDist_wWord_succ D A hℓ).symm

/-- Total number of codewords `N = r_{2^k - 1}` in `G` (`def:calg`). -/
def blockLengthN {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) : ℕ :=
  rOffset D A (2 ^ k - 1)

lemma blockLengthN_def {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    blockLengthN D A = rOffset D A (2 ^ k - 1) := (rfl)

lemma blockLengthN_bounds {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) :
    5 * codeMinDist C * (2 ^ k - 1) ≤ blockLengthN (codeMinDist C) A ∧
      blockLengthN (codeMinDist C) A ≤ blockLen n (codeMinDist C) * (2 ^ k - 1) := by
  rw [blockLengthN_def, rOffset_def]
  have hsub : ∀ ℓ ∈ Finset.range (2 ^ k - 1),
      5 * codeMinDist C ≤
          hammingDist (wWord (codeMinDist C) A ℓ) (wWord (codeMinDist C) A (ℓ + 1)) ∧
        hammingDist (wWord (codeMinDist C) A ℓ) (wWord (codeMinDist C) A (ℓ + 1)) ≤
          blockLen n (codeMinDist C) := by
    intro ℓ hℓ
    rw [Finset.mem_range] at hℓ
    exact hammingDist_wWord_succ_bounds hG hli (by omega)
  constructor
  · calc
      5 * codeMinDist C * (2 ^ k - 1)
          = ∑ _ ∈ Finset.range (2 ^ k - 1), (5 * codeMinDist C) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      _ ≤ ∑ ℓ ∈ Finset.range (2 ^ k - 1),
            hammingDist (wWord (codeMinDist C) A ℓ) (wWord (codeMinDist C) A (ℓ + 1)) :=
          Finset.sum_le_sum fun ℓ hℓ ↦ (hsub ℓ hℓ).1
  · calc
      ∑ ℓ ∈ Finset.range (2 ^ k - 1),
          hammingDist (wWord (codeMinDist C) A ℓ) (wWord (codeMinDist C) A (ℓ + 1))
          ≤ ∑ _ ∈ Finset.range (2 ^ k - 1), blockLen n (codeMinDist C) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ (hsub ℓ hℓ).2
      _ = blockLen n (codeMinDist C) * (2 ^ k - 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

lemma blockLengthN_pos {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) :
    0 < blockLengthN (codeMinDist C) A := by
  have hD := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  have h2k : 1 ≤ 2 ^ k - 1 := by
    have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
    omega
  have hlow := (blockLengthN_bounds hG hli).1
  nlinarith

/-! ### Block Localization (`def:bar`) and Robust Gray Code `encG` (`def:calg`) -/

private lemma locateSet_nonempty {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (hk : 1 ≤ k) (j : ℕ) :
    ((Finset.range (2 ^ k - 1)).filter fun i ↦ rOffset D A i ≤ j).Nonempty := by
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by simp⟩⟩
  have : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
  omega

/-- Index `i ∈ {0, ..., 2^k - 2}` of the block `[r_i, r_{i+1})` containing `j` (`def:bar`). -/
def locateBlock {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (j : ℕ) : ℕ :=
  if hk : 1 ≤ k then
    ((Finset.range (2 ^ k - 1)).filter fun i ↦ rOffset D A i ≤ j).max'
      (locateSet_nonempty D A hk j)
  else 0

/-- Within-block offset `j̄ = j - r_i` (`def:bar`, `L220–L222`). -/
def jBar {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (j : ℕ) : ℕ :=
  j - rOffset D A (locateBlock D A j)

lemma locateBlock_spec {k n : ℕ} {D : ℕ} {A : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hk : 1 ≤ k) {j : ℕ} (hj : j < blockLengthN D A) :
    locateBlock D A j + 1 < 2 ^ k ∧
      rOffset D A (locateBlock D A j) ≤ j ∧
      j < rOffset D A (locateBlock D A j + 1) := by
  have hmax_mem :
      locateBlock D A j ∈ (Finset.range (2 ^ k - 1)).filter fun i ↦ rOffset D A i ≤ j := by
    rw [locateBlock, dite_eq_left_of_eq_true (eq_true hk)]
    exact Finset.max'_mem _ (locateSet_nonempty D A hk j)
  rw [Finset.mem_filter, Finset.mem_range] at hmax_mem
  refine ⟨by omega, hmax_mem.2, ?_⟩
  by_cases htop : locateBlock D A j + 1 = 2 ^ k - 1
  · rw [htop, ← blockLengthN_def]
    exact hj
  · have hlt_top : locateBlock D A j + 1 < 2 ^ k - 1 := by omega
    by_contra hle
    rw [not_lt] at hle
    have hmem' : locateBlock D A j + 1 ∈
        (Finset.range (2 ^ k - 1)).filter fun i ↦ rOffset D A i ≤ j :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_top, hle⟩
    have hmax_ge : locateBlock D A j + 1 ≤ locateBlock D A j := by
      conv_rhs => rw [locateBlock, dite_eq_left_of_eq_true (eq_true hk)]
      exact Finset.le_max' _ (locateBlock D A j + 1) hmem'
    omega

lemma locateBlock_unique {k n : ℕ} {D : ℕ} {A : Matrix (Fin k) (Fin n) (ZMod 2)}
    {i j : ℕ} (hi : i + 1 < 2 ^ k) (hlow : rOffset D A i ≤ j) (hhigh : j < rOffset D A (i + 1)) :
    i = locateBlock D A j := by
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    simp at hi
  have hjN : j < blockLengthN D A := by
    rw [blockLengthN_def]
    exact lt_of_lt_of_le hhigh (rOffset_mono D A (by omega))
  obtain ⟨_, hlow', hhigh'⟩ := locateBlock_spec hk hjN
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i + 1 ≤ locateBlock D A j := hlt
    have hr := rOffset_mono D A hle
    omega
  · have hle : locateBlock D A j + 1 ≤ i := hgt
    have hr := rOffset_mono D A hle
    omega

lemma jBar_lt {k n : ℕ} {D : ℕ} {A : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hk : 1 ≤ k) {j : ℕ} (hj : j < blockLengthN D A) :
    jBar D A j <
      hammingDist (wWord D A (locateBlock D A j)) (wWord D A (locateBlock D A j + 1)) := by
  obtain ⟨_, hlow, hhigh⟩ := locateBlock_spec hk hj
  rw [jBar, rOffset_succ] at *
  omega

/-- The `j`-th codeword `g_j = Enc_G(j)` of the robust Gray code `G` (`def:calg`). -/
def encG {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (j : ℕ) :
    Fin (blockLen n D) → ZMod 2 :=
  interpWord (wWord D A (locateBlock D A j)) (wWord D A (locateBlock D A j + 1)) (jBar D A j)

lemma encG_def {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (j : ℕ) :
    encG D A j =
      interpWord (wWord D A (locateBlock D A j)) (wWord D A (locateBlock D A j + 1))
        (jBar D A j) := (rfl)

lemma encG_eq_of_mem_block {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    {i j : ℕ} (hi : i + 1 < 2 ^ k) (hlow : rOffset D A i ≤ j)
    (hhigh : j < rOffset D A (i + 1)) :
    encG D A j = interpWord (wWord D A i) (wWord D A (i + 1)) (j - rOffset D A i) := by
  have hloc := (locateBlock_unique hi hlow hhigh).symm
  rw [encG_def, jBar, ← hloc]

lemma encG_rOffset {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    {i : ℕ} (hi : i + 1 < 2 ^ k)
    (hstep : 0 < hammingDist (wWord D A i) (wWord D A (i + 1))) :
    encG D A (rOffset D A i) = wWord D A i := by
  have hhigh : rOffset D A i < rOffset D A (i + 1) := by rw [rOffset_succ]; omega
  rw [encG_eq_of_mem_block D A hi le_rfl hhigh, Nat.sub_self, interpWord_zero]

/-- Prefix-suffix splice characterization (`def:calg`, `L209`) for `j ∈ (r_i, r_{i+1})`. -/
lemma encG_eq_pref_suff {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    {i j : ℕ} (hi : i + 1 < 2 ^ k) (hlow : rOffset D A i < j)
    (hhigh : j < rOffset D A (i + 1)) :
    let h := (diffPosList (wWord D A i) (wWord D A (i + 1)))[j - rOffset D A i - 1]'(by
      rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega)
    ∀ p : Fin (blockLen n D),
      encG D A j p = if p.val ≤ h.val then wWord D A (i + 1) p else wWord D A i p := by
  have hdiff : j - rOffset D A i ≤ hammingDist (wWord D A i) (wWord D A (i + 1)) := by
    rw [rOffset_succ] at hhigh; omega
  rw [encG_eq_of_mem_block D A hi hlow.le hhigh]
  exact interpWord_eq_pref_suff (wWord D A i) (wWord D A (i + 1)) (by omega) hdiff

/-- `obs:graycode` (`L226–L229`): consecutive codewords `g_j` and `g_{j+1}` have Hamming
distance `1` for every `j + 1 < N`. -/
theorem encG_isGrayCode {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) {j : ℕ}
    (hj : j + 1 < blockLengthN (codeMinDist C) A) :
    hammingDist (encG (codeMinDist C) A j) (encG (codeMinDist C) A (j + 1)) = 1 := by
  set D := codeMinDist C
  have hj0 : j < blockLengthN D A := Nat.lt_of_succ_lt hj
  obtain ⟨hi_lt, hlow, hhigh⟩ := locateBlock_spec hk hj0
  set i := locateBlock D A j
  have hjbar_lt : j - rOffset D A i < hammingDist (wWord D A i) (wWord D A (i + 1)) := by
    rw [rOffset_succ] at hhigh; omega
  rw [encG_eq_of_mem_block D A hi_lt hlow hhigh]
  by_cases hsame : j + 1 < rOffset D A (i + 1)
  · rw [encG_eq_of_mem_block D A hi_lt (by omega) hsame]
    have hdiff2 : j + 1 - rOffset D A i ≤ hammingDist (wWord D A i) (wWord D A (i + 1)) := by
      rw [rOffset_succ] at hsame; omega
    rw [hammingDist_interpWord_interpWord _ _ hjbar_lt.le hdiff2]
    have hsub : ((j - rOffset D A i : ℕ) : ℤ) - ((j + 1 - rOffset D A i : ℕ) : ℤ) = -1 := by
      omega
    rw [hsub]
    decide
  · have heq_next : j + 1 = rOffset D A (i + 1) := by omega
    have hi1_lt : i + 2 < 2 ^ k := by
      by_contra hnot
      have hi1_eq : i + 1 = 2 ^ k - 1 := by omega
      have hN : rOffset D A (i + 1) = blockLengthN D A := by rw [hi1_eq, blockLengthN_def]
      omega
    have hstep1 : 0 < hammingDist (wWord D A (i + 1)) (wWord D A (i + 2)) := by
      have hD : 0 < D := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
      have hb : 5 * D ≤ hammingDist (wWord D A (i + 1)) (wWord D A (i + 2)) :=
        (hammingDist_wWord_succ_bounds hG hli hi1_lt).1
      omega
    rw [heq_next, encG_rOffset D A hi1_lt hstep1]
    have hfull_eq : wWord D A (i + 1) =
        interpWord (wWord D A i) (wWord D A (i + 1))
          (hammingDist (wWord D A i) (wWord D A (i + 1))) :=
      (interpWord_of_le_length (wWord D A i) (wWord D A (i + 1)) le_rfl).symm
    conv_lhs => rhs; rw [hfull_eq]
    rw [hammingDist_interpWord_interpWord _ _ hjbar_lt.le le_rfl]
    have hsub1 : (j - rOffset D A i) + 1 = hammingDist (wWord D A i) (wWord D A (i + 1)) := by
      rw [rOffset_succ] at heq_next; omega
    omega

/-! ### Unary Code Restriction (`obs:unary`) and Chunk Positions -/

/-- The differing-index tuple `h_i = dropLast (diffPosList w_i w_{i+1})` of length
`Δ(w_i, w_{i+1}) - 1` (`def:calg`, `L216`). -/
def hVec {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (i : ℕ) :
    List (Fin (blockLen n D)) :=
  (diffPosList (wWord D A i) (wWord D A (i + 1))).dropLast

lemma hVec_def {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (i : ℕ) :
    hVec D A i = (diffPosList (wWord D A i) (wWord D A (i + 1))).dropLast := (rfl)

lemma length_hVec {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (i : ℕ) :
    (hVec D A i).length = hammingDist (wWord D A i) (wWord D A (i + 1)) - 1 := by
  rw [hVec_def, List.length_dropLast, length_diffPosList]

/-- `obs:unary` (`L233–L240`): for `j ∈ [r_i, r_{i+1})`, `(g_j + w_i)[h_i] = Enc_U(j̄)`. -/
theorem encG_add_wWord_restrict_eq_unaryEnc {k n : ℕ} {D : ℕ}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} {i j : ℕ} (hi : i + 1 < 2 ^ k)
    (hlow : rOffset D A i ≤ j) (hhigh : j < rOffset D A (i + 1)) :
    ∀ m : Fin (hVec D A i).length,
      (encG D A j + wWord D A i) ((hVec D A i)[m]) =
        unaryEnc (hVec D A i).length (j - rOffset D A i) m := by
  intro m
  have hm_drop : m.val < (diffPosList (wWord D A i) (wWord D A (i + 1))).length - 1 := by
    simpa [length_hVec, length_diffPosList] using m.isLt
  have hm_full : m.val < (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by omega
  have hget : (hVec D A i)[m] =
      (diffPosList (wWord D A i) (wWord D A (i + 1)))[m.val]'hm_full := by
    simp [hVec_def]
  rw [encG_eq_of_mem_block D A hi hlow hhigh, Pi.add_apply, hget]
  have hne : wWord D A i ((diffPosList (wWord D A i) (wWord D A (i + 1)))[m.val]'hm_full) ≠
      wWord D A (i + 1) ((diffPosList (wWord D A i) (wWord D A (i + 1)))[m.val]'hm_full) :=
    mem_diffPosList_iff.mp (List.getElem_mem hm_full)
  have htwo : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x
    · left; rfl
    · right; rfl
  by_cases hlt : m.val < j - rOffset D A i
  · rw [interpWord_apply_getElem_lt _ _ hlt hm_full, unaryEnc_apply_lt m (by simpa using hlt)]
    rcases htwo (wWord D A (i + 1) _) with ha | ha <;>
      rcases htwo (wWord D A i _) with hb | hb
    · exact absurd (hb.trans ha.symm) hne
    · rw [ha, hb]; decide
    · rw [ha, hb]; decide
    · exact absurd (hb.trans ha.symm) hne
  · rw [interpWord_apply_getElem_ge _ _ (by omega) hm_full,
      unaryEnc_apply_ge m (by simpa using Nat.le_of_not_lt hlt)]
    rcases htwo (wWord D A i _) with ha | ha
    · rw [ha]; decide
    · rw [ha]; decide

/-! ### Chunk Positions, `lemma:one-broken-chunk`, `lem:repetition-differ`, and `lem:injective` -/

lemma chunkS1_diff_prefix {k n D i : ℕ} (hD : 0 < D) (hi : i + 1 < 2 ^ k)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) (m : ℕ) (hm : m < D) :
    have hm_len : m < (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
      rw [length_diffPosList, hammingDist_wWord_succ D A hi]; omega
    (diffPosList (wWord D A i) (wWord D A (i + 1)))[m]'hm_len =
      ⟨m, by rw [blockLen_def]; omega⟩ := by
  intro hm_len
  have hprefix : (diffPosList (wWord D A i) (wWord D A (i + 1))).take D =
      (List.finRange D).map fun q ↦ ⟨q.val, by rw [blockLen_def]; omega⟩ := by
    rw [diffPosList_def]
    have hsplit : List.finRange (blockLen n D) =
        (List.finRange D).map (fun q ↦ ⟨q.val, by rw [blockLen_def]; omega⟩) ++
          (List.finRange (2 * n + 2 * D)).map
            (fun q ↦ ⟨D + q.val, by rw [blockLen_def]; omega⟩) := by
      apply List.ext_getElem
      · simp [blockLen_def]; omega
      · intro r hr1 hr2
        simp only [List.length_finRange] at hr1
        by_cases hrd : r < D
        · rw [List.getElem_append_left (by simp [hrd])]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_finRange, List.getElem_map, List.length_map,
            List.length_finRange]
          ext; dsimp; omega
    have hfilt_left : ((List.finRange D).map (fun q ↦ (⟨q.val, by rw [blockLen_def]; omega⟩ :
        Fin (blockLen n D)))).filter
        (fun p ↦ decide (wWord D A i p ≠ wWord D A (i + 1) p)) =
        (List.finRange D).map (fun q ↦ ⟨q.val, by rw [blockLen_def]; omega⟩) := by
      rw [List.filter_eq_self]
      intro p hp
      simp only [List.mem_map, List.mem_finRange, true_and] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [decide_eq_true_eq]
      have hs1_i : wWord D A i ⟨q.val, by rw [blockLen_def]; omega⟩ =
          chunkS1 (wWord D A i) q := by rw [chunkS1_def]
      have hs1_j : wWord D A (i + 1) ⟨q.val, by rw [blockLen_def]; omega⟩ =
          chunkS1 (wWord D A (i + 1)) q := by rw [chunkS1_def]
      rw [hs1_i, hs1_j, chunkS1_wWord D A (Nat.lt_of_succ_lt hi), chunkS1_wWord D A hi]
      exact parityBit_succ_ne i
    rw [hsplit, List.filter_append, hfilt_left, List.take_left' (by simp)]
  have hm_take : m < ((diffPosList (wWord D A i) (wWord D A (i + 1))).take D).length := by
    rw [hprefix, List.length_map, List.length_finRange]; exact hm
  have hget_eq : ((diffPosList (wWord D A i) (wWord D A (i + 1))).take D)[m]'hm_take =
      (diffPosList (wWord D A i) (wWord D A (i + 1)))[m]'hm_len :=
    List.getElem_take
  rw [← hget_eq]
  simp [hprefix]

lemma diffPosList_last_eq {k n D i : ℕ} (hD : 0 < D) (hi : i + 1 < 2 ^ k)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    let Δ := hammingDist (wWord D A i) (wWord D A (i + 1))
    have hΔ : Δ - 1 < (diffPosList (wWord D A i) (wWord D A (i + 1))).length := by
      rw [length_diffPosList]; dsimp [Δ]; rw [hammingDist_wWord_succ D A hi]; omega
    (diffPosList (wWord D A i) (wWord D A (i + 1)))[Δ - 1]'hΔ =
      ⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩ := by
  intro Δ hΔ
  have hlen : (diffPosList (wWord D A i) (wWord D A (i + 1))).length = Δ := length_diffPosList _ _
  let last : Fin (blockLen n D) := ⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩
  have hlast_mem : last ∈ diffPosList (wWord D A i) (wWord D A (i + 1)) :=
    mem_diffPosList_iff.mpr (wWord_last_coord_ne_succ hD A hi)
  obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hlast_mem
  have hm_le : m ≤ Δ - 1 := by omega
  rcases hm_le.eq_or_lt with rfl | hlt
  · exact hget
  · have hpair := List.pairwise_iff_getElem.mp
      (pairwise_lt_diffPosList (wWord D A i) (wWord D A (i + 1)))
    have hlt_fin := hpair m (Δ - 1) hm (by rw [hlen]; exact Nat.sub_lt (by
      dsimp [Δ]; rw [hammingDist_wWord_succ D A hi]; omega) zero_lt_one) hlt
    rw [hget] at hlt_fin
    have hbound := ((diffPosList (wWord D A i) (wWord D A (i + 1)))[Δ - 1]'hΔ).isLt
    have hval := Fin.lt_def.mp hlt_fin
    dsimp [last] at hval
    omega

private lemma encG_apply_of_le {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    {i j : ℕ} (hi : i + 1 < 2 ^ k) (hlow : rOffset D A i < j) (hhigh : j < rOffset D A (i + 1))
    {p : Fin (blockLen n D)}
    (hp : p.val ≤ ((diffPosList (wWord D A i) (wWord D A (i + 1)))[j - rOffset D A i - 1]'(by
      rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega)).val) :
    encG D A j p = wWord D A (i + 1) p := by
  have hpref := encG_eq_pref_suff D A hi hlow hhigh p
  split_ifs at hpref with hc
  · exact hpref
  · exact absurd hp hc

private lemma encG_apply_of_gt {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    {i j : ℕ} (hi : i + 1 < 2 ^ k) (hlow : rOffset D A i < j) (hhigh : j < rOffset D A (i + 1))
    {p : Fin (blockLen n D)}
    (hp : ((diffPosList (wWord D A i) (wWord D A (i + 1)))[j - rOffset D A i - 1]'(by
      rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega)).val < p.val) :
    encG D A j p = wWord D A i p := by
  have hpref := encG_eq_pref_suff D A hi hlow hhigh p
  split_ifs at hpref with hc
  · exfalso; exact Nat.not_le_of_gt hp hc
  · exact hpref

/-- `lemma:one-broken-chunk` (`L283–L291`): every chunk of `encG D A j` (`j ∈ [r_i, r_{i+1})`)
except at most one agrees with the corresponding chunk in `w_i` or `w_{i+1}`. In particular,
at least 4 of the 5 chunks agree with `w_i` or `w_{i+1}` (and all 5 do when `j = r_i`). -/
theorem encG_one_broken_chunk {k n D i j : ℕ} (hD : 0 < D) (hi : i + 1 < 2 ^ k)
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hlow : rOffset D A i ≤ j)
    (hhigh : j < rOffset D A (i + 1)) :
    let g := encG D A j
    let wi := wWord D A i
    let wi1 := wWord D A (i + 1)
    let ok : Fin 5 → Prop := ![
      chunkS1 g = chunkS1 wi ∨ chunkS1 g = chunkS1 wi1,
      chunkC1 g = chunkC1 wi ∨ chunkC1 g = chunkC1 wi1,
      chunkS2 g = chunkS2 wi ∨ chunkS2 g = chunkS2 wi1,
      chunkC2 g = chunkC2 wi ∨ chunkC2 g = chunkC2 wi1,
      chunkS3 g = chunkS3 wi ∨ chunkS3 g = chunkS3 wi1]
    ∃ c₀ : Fin 5, ∀ c : Fin 5, c ≠ c₀ → ok c := by
  intro g wi wi1 ok
  rcases hlow.eq_or_lt with rfl | hlt
  · have hg : g = wi := encG_rOffset D A hi (by rw [hammingDist_wWord_succ D A hi]; omega)
    refine ⟨0, fun c _ ↦ ?_⟩
    fin_cases c <;> simp [ok, hg]
  · set h := (diffPosList wi wi1)[j - rOffset D A i - 1]'(by
      dsimp [wi, wi1]; rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega)
    have eq_s1_right : D ≤ h.val + 1 → chunkS1 g = chunkS1 wi1 := fun hle ↦ by
      ext q; rw [chunkS1_def, chunkS1_def]
      exact encG_apply_of_le D A hi hlt hhigh (by exact (by omega : q.val ≤ h.val))
    have eq_c1_left : h.val < D → chunkC1 g = chunkC1 wi := fun hlt' ↦ by
      ext q; rw [chunkC1_def, chunkC1_def]
      exact encG_apply_of_gt D A hi hlt hhigh (by exact (by omega : h.val < D + q.val))
    have eq_c1_right : D + n ≤ h.val + 1 → chunkC1 g = chunkC1 wi1 := fun hle ↦ by
      ext q; rw [chunkC1_def, chunkC1_def]
      exact encG_apply_of_le D A hi hlt hhigh (by exact (by omega : D + q.val ≤ h.val))
    have eq_s2_left : h.val < D + n → chunkS2 g = chunkS2 wi := fun hlt' ↦ by
      ext q; rw [chunkS2_def, chunkS2_def]
      exact encG_apply_of_gt D A hi hlt hhigh (by exact (by omega : h.val < D + n + q.val))
    have eq_s2_right : 2 * D + n ≤ h.val + 1 → chunkS2 g = chunkS2 wi1 := fun hle ↦ by
      ext q; rw [chunkS2_def, chunkS2_def]
      exact encG_apply_of_le D A hi hlt hhigh (by exact (by omega : D + n + q.val ≤ h.val))
    have eq_c2_left : h.val < 2 * D + n → chunkC2 g = chunkC2 wi := fun hlt' ↦ by
      ext q; rw [chunkC2_def, chunkC2_def]
      exact encG_apply_of_gt D A hi hlt hhigh (by exact (by omega : h.val < 2 * D + n + q.val))
    have eq_c2_right : 2 * D + 2 * n ≤ h.val + 1 → chunkC2 g = chunkC2 wi1 := fun hle ↦ by
      ext q; rw [chunkC2_def, chunkC2_def]
      exact encG_apply_of_le D A hi hlt hhigh (by exact (by omega : 2 * D + n + q.val ≤ h.val))
    have eq_s3_left : h.val < 2 * D + 2 * n → chunkS3 g = chunkS3 wi := fun hlt' ↦ by
      ext q; rw [chunkS3_def, chunkS3_def]
      exact encG_apply_of_gt D A hi hlt hhigh (by exact (by omega : h.val < 2 * D + 2 * n + q.val))
    by_cases h0 : h.val < D
    · refine ⟨0, fun c hc ↦ ?_⟩
      fin_cases c
      · exact absurd rfl hc
      · exact Or.inl (eq_c1_left h0)
      · exact Or.inl (eq_s2_left (by omega))
      · exact Or.inl (eq_c2_left (by omega))
      · exact Or.inl (eq_s3_left (by omega))
    · by_cases h1 : h.val < D + n
      · refine ⟨1, fun c hc ↦ ?_⟩
        fin_cases c
        · exact Or.inr (eq_s1_right (by omega))
        · exact absurd rfl hc
        · exact Or.inl (eq_s2_left h1)
        · exact Or.inl (eq_c2_left (by omega))
        · exact Or.inl (eq_s3_left (by omega))
      · by_cases h2 : h.val < 2 * D + n
        · refine ⟨2, fun c hc ↦ ?_⟩
          fin_cases c
          · exact Or.inr (eq_s1_right (by omega))
          · exact Or.inr (eq_c1_right (by omega))
          · exact absurd rfl hc
          · exact Or.inl (eq_c2_left h2)
          · exact Or.inl (eq_s3_left (by omega))
        · by_cases h3 : h.val < 2 * D + 2 * n
          · refine ⟨3, fun c hc ↦ ?_⟩
            fin_cases c
            · exact Or.inr (eq_s1_right (by omega))
            · exact Or.inr (eq_c1_right (by omega))
            · exact Or.inr (eq_s2_right (by omega))
            · exact absurd rfl hc
            · exact Or.inl (eq_s3_left h3)
          · refine ⟨4, fun c hc ↦ ?_⟩
            fin_cases c
            · exact Or.inr (eq_s1_right (by omega))
            · exact Or.inr (eq_c1_right (by omega))
            · exact Or.inr (eq_s2_right (by omega))
            · exact Or.inr (eq_c2_right (by omega))
            · exact absurd rfl hc

/-- `lem:repetition-differ` (`L301–L311`): if `j ∈ (r_i, r_{i+1})` has crossover point `h` in
chunk `c̃_1` (`D ≤ h < D + n`), then `s_1(g_j) ≠ s_2(g_j)`; if `h` lies in `c̃_2`
(`2 * D + n ≤ h < 2 * D + 2 * n`), then `s_2(g_j) ≠ s_3(g_j)`. -/
theorem encG_repetition_differ {k n D i j : ℕ} (hD : 0 < D) (hi : i + 1 < 2 ^ k)
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hlow : rOffset D A i < j)
    (hhigh : j < rOffset D A (i + 1)) :
    let h := (diffPosList (wWord D A i) (wWord D A (i + 1)))[j - rOffset D A i - 1]'(by
      rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega)
    (D ≤ h.val ∧ h.val < D + n → chunkS1 (encG D A j) ≠ chunkS2 (encG D A j)) ∧
      (2 * D + n ≤ h.val ∧ h.val < 2 * D + 2 * n →
        chunkS2 (encG D A j) ≠ chunkS3 (encG D A j)) := by
  intro h
  constructor
  · rintro ⟨hge, hlt⟩ heq
    have hs1 : chunkS1 (encG D A j) = Function.const (Fin D) (parityBit (i + 1)) := by
      ext q
      have hle : q.val ≤ h.val := by omega
      have hp : encG D A j ⟨q.val, by rw [blockLen_def]; omega⟩ =
          wWord D A (i + 1) ⟨q.val, by rw [blockLen_def]; omega⟩ :=
        encG_apply_of_le D A hi hlow hhigh hle
      rw [chunkS1_def, hp]
      exact (chunkS1_def (wWord D A (i + 1)) q).symm.trans (congrFun (chunkS1_wWord D A hi) q)
    have hs2 : chunkS2 (encG D A j) = Function.const (Fin D) (parityBit i) := by
      ext q
      have hgt : h.val < D + n + q.val := by omega
      have hp : encG D A j ⟨D + n + q.val, by rw [blockLen_def]; omega⟩ =
          wWord D A i ⟨D + n + q.val, by rw [blockLen_def]; omega⟩ :=
        encG_apply_of_gt D A hi hlow hhigh hgt
      rw [chunkS2_def, hp]
      exact (chunkS2_def (wWord D A i) q).symm.trans
        (congrFun (chunkS2_wWord D A (Nat.lt_of_succ_lt hi)) q)
    rw [hs1, hs2] at heq
    exact parityBit_succ_ne i (congrFun heq ⟨0, hD⟩).symm
  · rintro ⟨hge, hlt⟩ heq
    have hs2 : chunkS2 (encG D A j) = Function.const (Fin D) (parityBit (i + 1)) := by
      ext q
      have hle : D + n + q.val ≤ h.val := by omega
      have hp : encG D A j ⟨D + n + q.val, by rw [blockLen_def]; omega⟩ =
          wWord D A (i + 1) ⟨D + n + q.val, by rw [blockLen_def]; omega⟩ :=
        encG_apply_of_le D A hi hlow hhigh hle
      rw [chunkS2_def, hp]
      exact (chunkS2_def (wWord D A (i + 1)) q).symm.trans (congrFun (chunkS2_wWord D A hi) q)
    have hs3 : chunkS3 (encG D A j) = Function.const (Fin D) (parityBit i) := by
      ext q
      have hgt : h.val < 2 * D + 2 * n + q.val := by omega
      have hp : encG D A j ⟨2 * D + 2 * n + q.val, by rw [blockLen_def]; omega⟩ =
          wWord D A i ⟨2 * D + 2 * n + q.val, by rw [blockLen_def]; omega⟩ :=
        encG_apply_of_gt D A hi hlow hhigh hgt
      rw [chunkS3_def, hp]
      exact (chunkS3_def (wWord D A i) q).symm.trans
        (congrFun (chunkS3_wWord D A (Nat.lt_of_succ_lt hi)) q)
    rw [hs2, hs3] at heq
    exact parityBit_succ_ne i (congrFun heq ⟨0, hD⟩).symm

/-- `lem:injective` (`L244–L264`): `encG D A` is injective on `{0, ..., N - 1}`. -/
theorem encG_injective {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < blockLengthN (codeMinDist C) A) (hj₂ : j₂ < blockLengthN (codeMinDist C) A)
    (heq : encG (codeMinDist C) A j₁ = encG (codeMinDist C) A j₂) : j₁ = j₂ := by
  by_contra hne
  wlog hlt : j₁ < j₂
  · exact this hk hG hli hj₂ hj₁ heq.symm (Ne.symm hne) (by omega)
  set D := codeMinDist C
  have hD := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  obtain ⟨hi₁, hlow₁, hhigh₁⟩ := locateBlock_spec hk hj₁
  obtain ⟨hi₂, hlow₂, hhigh₂⟩ := locateBlock_spec hk hj₂
  set i₁ := locateBlock D A j₁
  set i₂ := locateBlock D A j₂
  have hi_le : i₁ ≤ i₂ := by
    by_contra hgt
    have : i₂ + 1 ≤ i₁ := by omega
    have hr := rOffset_mono D A this
    omega
  rcases hi_le.eq_or_lt with heqi | hlti
  · -- Case 1: `j₁, j₂ ∈ [r_{i₁}, r_{i₁ + 1})`
    have hj₂_mem : rOffset D A i₁ ≤ j₂ ∧ j₂ < rOffset D A (i₁ + 1) := by
      rw [heqi]; exact ⟨hlow₂, hhigh₂⟩
    have h1 := encG_eq_of_mem_block D A hi₁ hlow₁ hhigh₁
    have h2 := encG_eq_of_mem_block D A hi₁ hj₂_mem.1 hj₂_mem.2
    rw [h1, h2] at heq
    have hd : hammingDist (interpWord (wWord D A i₁) (wWord D A (i₁ + 1)) (j₁ - rOffset D A i₁))
        (interpWord (wWord D A i₁) (wWord D A (i₁ + 1)) (j₂ - rOffset D A i₁)) = 0 := by
      rw [heq, hammingDist_self]
    have h1' : j₁ - rOffset D A i₁ ≤ hammingDist (wWord D A i₁) (wWord D A (i₁ + 1)) := by
      rw [rOffset_succ] at hhigh₁; omega
    have h2' : j₂ - rOffset D A i₁ ≤ hammingDist (wWord D A i₁) (wWord D A (i₁ + 1)) := by
      have hh2 := hj₂_mem.2
      rw [rOffset_succ] at hh2
      omega
    rw [hammingDist_interpWord_interpWord _ _ h1' h2'] at hd
    have hsub := Int.natAbs_eq_zero.mp hd
    omega
  · -- `i₁ < i₂`
    by_cases hconsec : i₂ = i₁ + 1
    · -- Case 2: consecutive blocks `[r_{i₁}, r_{i₁+1})` and `[r_{i₁+1}, r_{i₁+2})`
      let last : Fin (blockLen n D) := ⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩
      have hlast_g1 : encG D A j₁ last = wWord D A i₁ last := by
        rw [encG_eq_of_mem_block D A hi₁ hlow₁ hhigh₁]
        have hlen := length_diffPosList (wWord D A i₁) (wWord D A (i₁ + 1))
        have hΔ : 0 < hammingDist (wWord D A i₁) (wWord D A (i₁ + 1)) := by
          rw [hammingDist_wWord_succ D A hi₁]; omega
        have hlast_idx := diffPosList_last_eq hD hi₁ A
        have hj1_lt : j₁ - rOffset D A i₁ ≤
            hammingDist (wWord D A i₁) (wWord D A (i₁ + 1)) - 1 := by
          rw [rOffset_succ] at hhigh₁; omega
        dsimp only [last]
        rw [← hlast_idx]
        exact interpWord_apply_getElem_ge _ _ hj1_lt (by rw [hlen]; omega)
      have hlast_g2 : encG D A j₂ last = wWord D A i₂ last := by
        rw [encG_eq_of_mem_block D A hi₂ hlow₂ hhigh₂]
        have hlen := length_diffPosList (wWord D A i₂) (wWord D A (i₂ + 1))
        have hΔ : 0 < hammingDist (wWord D A i₂) (wWord D A (i₂ + 1)) := by
          rw [hammingDist_wWord_succ D A hi₂]; omega
        have hlast_idx := diffPosList_last_eq hD hi₂ A
        have hj2_lt : j₂ - rOffset D A i₂ ≤
            hammingDist (wWord D A i₂) (wWord D A (i₂ + 1)) - 1 := by
          rw [rOffset_succ] at hhigh₂; omega
        dsimp only [last]
        rw [← hlast_idx]
        exact interpWord_apply_getElem_ge _ _ hj2_lt (by rw [hlen]; omega)
      have hval_eq := congrFun heq last
      rw [hlast_g1, hlast_g2, hconsec] at hval_eq
      exact wWord_last_coord_ne_succ hD A hi₁ hval_eq
    · -- Case 3: `i₁ + 1 < i₂`, so `{c_{i₁}, c_{i₁+1}} ∩ {c_{i₂}, c_{i₂+1}} = ∅`
      have hgap : i₁ + 1 < i₂ := by omega
      have hdisj : ∀ a ∈ ({i₁, i₁ + 1} : Finset ℕ), ∀ b ∈ ({i₂, i₂ + 1} : Finset ℕ),
          ∀ (ha : a < 2 ^ k) (hb : b < 2 ^ k),
            grayCodeword A ⟨a, ha⟩ ≠ grayCodeword A ⟨b, hb⟩ := by
        intro a ha b hb ha' hb' hceq
        have he := grayCodeword_bij hG hli (grayCodeword A ⟨b, hb'⟩) (grayCodeword_mem hG _)
        have hab_fin : (⟨a, ha'⟩ : Fin (2 ^ k)) = ⟨b, hb'⟩ := he.unique hceq rfl
        have hab_nat : a = b := Fin.mk.inj hab_fin
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        omega
      have hc1_mem : ∀ {i j} (hi : i + 1 < 2 ^ k), rOffset D A i ≤ j → j < rOffset D A (i + 1) →
          (chunkC1 (encG D A j) = grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩ ∨
            chunkC1 (encG D A j) = grayCodeword A ⟨i + 1, hi⟩) ∨
          (chunkS1 (encG D A j) ≠ chunkS2 (encG D A j) ∧
            (chunkC2 (encG D A j) = grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩ ∨
              chunkC2 (encG D A j) = grayCodeword A ⟨i + 1, hi⟩) ∧
            chunkS1 (encG D A j) = Function.const _ (parityBit (i + 1)) ∧
            chunkS2 (encG D A j) = Function.const _ (parityBit i)) := by
        intro i j hi hlow hhigh
        rcases hlow.eq_or_lt with rfl | hlt'
        · left; left
          rw [encG_rOffset D A hi (by rw [hammingDist_wWord_succ D A hi]; omega),
            chunkC1_wWord D A (Nat.lt_of_succ_lt hi)]
        · set h := (diffPosList (wWord D A i) (wWord D A (i + 1)))[j - rOffset D A i - 1]'(by
            rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega)
          by_cases hltD : h.val < D
          · left; left; ext q
            have hp : encG D A j ⟨D + q.val, by rw [blockLen_def]; omega⟩ =
                wWord D A i ⟨D + q.val, by rw [blockLen_def]; omega⟩ :=
              encG_apply_of_gt D A hi hlt' hhigh (by exact (by omega : h.val < D + q.val))
            rw [chunkC1_def, hp]
            exact (chunkC1_def (wWord D A i) q).symm.trans
              (congrFun (chunkC1_wWord D A (Nat.lt_of_succ_lt hi)) q)
          · by_cases hgeDn : D + n ≤ h.val
            · left; right; ext q
              have hp : encG D A j ⟨D + q.val, by rw [blockLen_def]; omega⟩ =
                  wWord D A (i + 1) ⟨D + q.val, by rw [blockLen_def]; omega⟩ :=
                encG_apply_of_le D A hi hlt' hhigh (by exact (by omega : D + q.val ≤ h.val))
              rw [chunkC1_def, hp]
              exact (chunkC1_def (wWord D A (i + 1)) q).symm.trans
                (congrFun (chunkC1_wWord D A hi) q)
            · right
              have hD_pos : 0 < D := hD
              have hrep := (encG_repetition_differ (D := D) hD_pos hi hlt' hhigh).1
                ⟨Nat.le_of_not_lt hltD, Nat.lt_of_not_le hgeDn⟩
              refine ⟨hrep, ?_, ?_, ?_⟩
              · left; ext q
                have hp : encG D A j ⟨2 * D + n + q.val, by rw [blockLen_def]; omega⟩ =
                    wWord D A i ⟨2 * D + n + q.val, by rw [blockLen_def]; omega⟩ :=
                  encG_apply_of_gt D A hi hlt' hhigh
                    (by exact (by omega : h.val < 2 * D + n + q.val))
                rw [chunkC2_def, hp]
                exact (chunkC2_def (wWord D A i) q).symm.trans
                  (congrFun (chunkC2_wWord D A (Nat.lt_of_succ_lt hi)) q)
              · ext q
                have hp : encG D A j ⟨q.val, by rw [blockLen_def]; omega⟩ =
                    wWord D A (i + 1) ⟨q.val, by rw [blockLen_def]; omega⟩ :=
                  encG_apply_of_le D A hi hlt' hhigh (by exact (by omega : q.val ≤ h.val))
                rw [chunkS1_def, hp]
                exact (chunkS1_def (wWord D A (i + 1)) q).symm.trans
                  (congrFun (chunkS1_wWord D A hi) q)
              · ext q
                have hp : encG D A j ⟨D + n + q.val, by rw [blockLen_def]; omega⟩ =
                    wWord D A i ⟨D + n + q.val, by rw [blockLen_def]; omega⟩ :=
                  encG_apply_of_gt D A hi hlt' hhigh
                    (by exact (by omega : h.val < D + n + q.val))
                rw [chunkS2_def, hp]
                exact (chunkS2_def (wWord D A i) q).symm.trans
                  (congrFun (chunkS2_wWord D A (Nat.lt_of_succ_lt hi)) q)
      have h_no_s1_s2_equal_of_c2_broken :
          ∀ {i j} (hi : i + 1 < 2 ^ k), rOffset D A i ≤ j → j < rOffset D A (i + 1) →
            chunkC2 (encG D A j) ≠ grayCodeword A ⟨i, Nat.lt_of_succ_lt hi⟩ →
            chunkC2 (encG D A j) ≠ grayCodeword A ⟨i + 1, hi⟩ →
            chunkS1 (encG D A j) = chunkS2 (encG D A j) := by
        intro i j hi hlow hhigh hne1 hne2
        rcases hlow.eq_or_lt with rfl | hlt'
        · exfalso; apply hne1
          rw [encG_rOffset D A hi (by rw [hammingDist_wWord_succ D A hi]; omega),
            chunkC2_wWord D A (Nat.lt_of_succ_lt hi)]
        · set h := (diffPosList (wWord D A i) (wWord D A (i + 1)))[j - rOffset D A i - 1]'(by
            rw [length_diffPosList]; rw [rOffset_succ] at hhigh; omega)
          have hlo : 2 * D + n ≤ h.val := by
            by_contra hlt''
            apply hne1; ext q
            have hp : encG D A j ⟨2 * D + n + q.val, by rw [blockLen_def]; omega⟩ =
                wWord D A i ⟨2 * D + n + q.val, by rw [blockLen_def]; omega⟩ :=
              encG_apply_of_gt D A hi hlt' hhigh
                (by exact (by omega : h.val < 2 * D + n + q.val))
            rw [chunkC2_def, hp]
            exact (chunkC2_def (wWord D A i) q).symm.trans
              (congrFun (chunkC2_wWord D A (Nat.lt_of_succ_lt hi)) q)
          have hs1 : chunkS1 (encG D A j) = Function.const _ (parityBit (i + 1)) := by
            ext q
            have hp : encG D A j ⟨q.val, by rw [blockLen_def]; omega⟩ =
                wWord D A (i + 1) ⟨q.val, by rw [blockLen_def]; omega⟩ :=
              encG_apply_of_le D A hi hlt' hhigh (by exact (by omega : q.val ≤ h.val))
            rw [chunkS1_def, hp]
            exact (chunkS1_def (wWord D A (i + 1)) q).symm.trans
              (congrFun (chunkS1_wWord D A hi) q)
          have hs2 : chunkS2 (encG D A j) = Function.const _ (parityBit (i + 1)) := by
            ext q
            have hp : encG D A j ⟨D + n + q.val, by rw [blockLen_def]; omega⟩ =
                wWord D A (i + 1) ⟨D + n + q.val, by rw [blockLen_def]; omega⟩ :=
              encG_apply_of_le D A hi hlt' hhigh
                (by exact (by omega : D + n + q.val ≤ h.val))
            rw [chunkS2_def, hp]
            exact (chunkS2_def (wWord D A (i + 1)) q).symm.trans
              (congrFun (chunkS2_wWord D A hi) q)
          rw [hs1, hs2]
      rcases hc1_mem hi₁ hlow₁ hhigh₁ with hm1 | ⟨hs12_1, hm2_1, _, _⟩
      · rcases hc1_mem hi₂ hlow₂ hhigh₂ with hm2 | ⟨hs12_2, hm2_2, _, _⟩
        · have heqc1 := congrArg chunkC1 heq
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · exact hdisj i₁ (by simp) i₂ (by simp) _ _ (h1.symm.trans (heqc1.trans h2))
          · exact hdisj i₁ (by simp) (i₂ + 1) (by simp) _ _ (h1.symm.trans (heqc1.trans h2))
          · exact hdisj (i₁ + 1) (by simp) i₂ (by simp) _ _ (h1.symm.trans (heqc1.trans h2))
          · exact hdisj (i₁ + 1) (by simp) (i₂ + 1) (by simp) _ _ (h1.symm.trans (heqc1.trans h2))
        · have heqc2 := congrArg chunkC2 heq
          have hne_a : chunkC2 (encG D A j₁) ≠ grayCodeword A ⟨i₁, Nat.lt_of_succ_lt hi₁⟩ := by
            intro hc
            rcases hm2_2 with h2 | h2
            · exact hdisj i₁ (by simp) i₂ (by simp) _ _ (hc.symm.trans (heqc2.trans h2))
            · exact hdisj i₁ (by simp) (i₂ + 1) (by simp) _ _ (hc.symm.trans (heqc2.trans h2))
          have hne_b : chunkC2 (encG D A j₁) ≠ grayCodeword A ⟨i₁ + 1, hi₁⟩ := by
            intro hc
            rcases hm2_2 with h2 | h2
            · exact hdisj (i₁ + 1) (by simp) i₂ (by simp) _ _ (hc.symm.trans (heqc2.trans h2))
            · exact hdisj (i₁ + 1) (by simp) (i₂ + 1) (by simp) _ _ (hc.symm.trans (heqc2.trans h2))
          have hs12_eq := h_no_s1_s2_equal_of_c2_broken hi₁ hlow₁ hhigh₁ hne_a hne_b
          rw [congrArg chunkS1 heq, congrArg chunkS2 heq] at hs12_eq
          exact hs12_2 hs12_eq
      · rcases hc1_mem hi₂ hlow₂ hhigh₂ with hm2 | ⟨hs12_2, hm2_2, _, _⟩
        · have heqc2 := congrArg chunkC2 heq
          have hne_a : chunkC2 (encG D A j₂) ≠ grayCodeword A ⟨i₂, Nat.lt_of_succ_lt hi₂⟩ := by
            intro hc
            rcases hm2_1 with h1 | h1
            · exact hdisj i₁ (by simp) i₂ (by simp) _ _ (h1.symm.trans (heqc2.trans hc))
            · exact hdisj (i₁ + 1) (by simp) i₂ (by simp) _ _ (h1.symm.trans (heqc2.trans hc))
          have hne_b : chunkC2 (encG D A j₂) ≠ grayCodeword A ⟨i₂ + 1, hi₂⟩ := by
            intro hc
            rcases hm2_1 with h1 | h1
            · exact hdisj i₁ (by simp) (i₂ + 1) (by simp) _ _ (h1.symm.trans (heqc2.trans hc))
            · exact hdisj (i₁ + 1) (by simp) (i₂ + 1) (by simp) _ _ (h1.symm.trans (heqc2.trans hc))
          have hs12_eq := h_no_s1_s2_equal_of_c2_broken hi₂ hlow₂ hhigh₂ hne_a hne_b
          rw [← congrArg chunkS1 heq, ← congrArg chunkS2 heq] at hs12_eq
          exact hs12_1 hs12_eq
        · have heqc2 := congrArg chunkC2 heq
          rcases hm2_1 with h1 | h1 <;> rcases hm2_2 with h2 | h2
          · exact hdisj i₁ (by simp) i₂ (by simp) _ _ (h1.symm.trans (heqc2.trans h2))
          · exact hdisj i₁ (by simp) (i₂ + 1) (by simp) _ _ (h1.symm.trans (heqc2.trans h2))
          · exact hdisj (i₁ + 1) (by simp) i₂ (by simp) _ _ (h1.symm.trans (heqc2.trans h2))
          · exact hdisj (i₁ + 1) (by simp) (i₂ + 1) (by simp) _ _ (h1.symm.trans (heqc2.trans h2))

/-! ### Code Rate (`obs:rate`) -/

/-- Non-asymptotic rate bounds for `G` (`obs:rate`):
`(k - 1) / d ≤ log_2(N) / d ≤ (k + log_2(d)) / d`. -/
theorem encG_rate_bounds {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) :
    let D := codeMinDist C
    let d := blockLen n D
    let N := blockLengthN D A
    ((k : ℝ) - 1) / (d : ℝ) ≤ Real.logb 2 (N : ℝ) / (d : ℝ) ∧
      Real.logb 2 (N : ℝ) / (d : ℝ) ≤ ((k : ℝ) + Real.logb 2 (d : ℝ)) / (d : ℝ) := by
  intro D d N
  have hD : 0 < D := codeMinDist_pos_of_isGeneratorMatrix hk hG hli
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    dsimp [d]; rw [blockLen_def]; exact_mod_cast (by omega : 0 < 2 * n + 3 * D)
  have hN_bounds := blockLengthN_bounds hG hli
  have h2k_sub : 2 ^ (k - 1) ≤ 2 ^ k - 1 := by
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.sub_le k 1)
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    omega
  have hN_low : 2 ^ (k - 1) ≤ N := by
    calc
      2 ^ (k - 1) ≤ 2 ^ k - 1 := h2k_sub
      _ ≤ 5 * D * (2 ^ k - 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ N := hN_bounds.1
  have hN_high : N ≤ d * 2 ^ k := by
    calc
      N ≤ d * (2 ^ k - 1) := hN_bounds.2
      _ ≤ d * 2 ^ k := Nat.mul_le_mul_left d (Nat.sub_le _ 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast blockLengthN_pos hk hG hli
  have hlog_low : (k : ℝ) - 1 ≤ Real.logb 2 (N : ℝ) := by
    have hpow_le : (2 : ℝ) ^ (k - 1) ≤ (N : ℝ) := by exact_mod_cast hN_low
    have h1 : Real.logb 2 ((2 : ℝ) ^ (k - 1)) ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    rw [Nat.cast_sub hk] at h1
    simpa using h1
  have hlog_high : Real.logb 2 (N : ℝ) ≤ (k : ℝ) + Real.logb 2 (d : ℝ) := by
    have hmul_le : (N : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast hN_high
    have h1 : Real.logb 2 (N : ℝ) ≤ Real.logb 2 ((d : ℝ) * (2 : ℝ) ^ k) :=
      Real.logb_le_logb_of_le (by norm_num) hN_pos hmul_le
    rw [Real.logb_mul hd_pos.ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h1
    linarith
  exact ⟨div_le_div_of_nonneg_right hlog_low hd_pos.le,
    div_le_div_of_nonneg_right hlog_high hd_pos.le⟩

/-- `obs:rate` (`L230–L232`): for any family of linear codes `C_m ⊆ 𝔽_2^{n_m}` with
dimension `k_m ≥ 1`, block length `n_m → ∞`, rate `k_m / n_m → R`, and sublinear minimum
distance `D(C_m) / n_m → 0`, the rate `log_2(N_m) / d_m` of `G_m` converges to `R / 2`. -/
theorem encG_rate_tendsto {n k : ℕ → ℕ}
    (C : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)))
    (A : ∀ m, Matrix (Fin (k m)) (Fin (n m)) (ZMod 2))
    (hk : ∀ m, 1 ≤ k m)
    (hG : ∀ m, (C m).IsGeneratorMatrix (A m))
    (hli : ∀ m, LinearIndependent (ZMod 2) (A m).row)
    (R : ℝ)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ)) Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) Filter.atTop (nhds R))
    (hdist : Filter.Tendsto (fun m ↦ (codeMinDist (C m) : ℝ) / (n m : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun m ↦ Real.logb 2 (blockLengthN (codeMinDist (C m)) (A m) : ℝ) /
        (blockLen (n m) (codeMinDist (C m)) : ℝ))
      Filter.atTop (nhds (R / 2)) := by
  have hbound := fun m ↦ encG_rate_bounds (hk m) (hG m) (hli m)
  have hn_pos : ∀ᶠ m in Filter.atTop, (0 : ℝ) < (n m : ℝ) :=
    hn.eventually_gt_atTop 0
  have hden : Filter.Tendsto
      (fun m ↦ (blockLen (n m) (codeMinDist (C m)) : ℝ) / (n m : ℝ))
      Filter.atTop (nhds 2) := by
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ (2 : ℝ)) Filter.atTop (nhds 2) := tendsto_const_nhds
    have h3 : Filter.Tendsto (fun m ↦ 3 * ((codeMinDist (C m) : ℝ) / (n m : ℝ)))
        Filter.atTop (nhds (3 * 0)) := hdist.const_mul 3
    have hsum := hconst.add h3
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hn_pos] with m hnm
    rw [blockLen_def]
    push_cast
    have hne : (n m : ℝ) ≠ 0 := hnm.ne'
    field_simp
  have hinv_n : Filter.Tendsto (fun m ↦ 1 / (n m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hn
  have hlow_num : Filter.Tendsto (fun m ↦ ((k m : ℝ) - 1) / (n m : ℝ)) Filter.atTop (nhds R) := by
    have hsub := hrate.sub hinv_n
    simp only [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hn_pos] with m _
    ring
  have hlow : Filter.Tendsto
      (fun m ↦ ((k m : ℝ) - 1) / (blockLen (n m) (codeMinDist (C m)) : ℝ))
      Filter.atTop (nhds (R / 2)) := by
    have hdiv := hlow_num.div hden (by norm_num)
    refine hdiv.congr' ?_
    filter_upwards [hn_pos] with m hnm
    have hd_pos : (blockLen (n m) (codeMinDist (C m)) : ℝ) ≠ 0 := by
      have : 0 < codeMinDist (C m) := codeMinDist_pos_of_isGeneratorMatrix (hk m) (hG m) (hli m)
      rw [blockLen_def]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hne : (n m : ℝ) ≠ 0 := hnm.ne'
    dsimp only [Pi.div_apply]
    field_simp
  have hlogd_over_n : Filter.Tendsto
      (fun m ↦ Real.logb 2 (blockLen (n m) (codeMinDist (C m)) : ℝ) / (n m : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog_div : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hd_atTop : Filter.Tendsto
        (fun m ↦ (blockLen (n m) (codeMinDist (C m)) : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop] at hn ⊢
      intro b
      obtain ⟨N0, hN0⟩ := hn (b / 2)
      refine ⟨N0, fun m hm ↦ ?_⟩
      have h1 := hN0 m hm
      rw [blockLen_def]
      push_cast
      have : (0 : ℝ) ≤ (codeMinDist (C m) : ℝ) := Nat.cast_nonneg _
      linarith
    have hcomp := (hlog_div.comp hd_atTop).const_mul (1 / Real.log 2)
    have hmul_eq : (1 / Real.log 2) * (0 : ℝ) = 0 := by ring
    rw [hmul_eq] at hcomp
    have hratio : Filter.Tendsto
        (fun m ↦ Real.logb 2 (blockLen (n m) (codeMinDist (C m)) : ℝ) /
          (blockLen (n m) (codeMinDist (C m)) : ℝ))
        Filter.atTop (nhds 0) := by
      refine hcomp.congr ?_
      intro m
      dsimp only [Function.comp_def]
      rw [Real.logb]
      ring
    have hmul_den := hratio.mul hden
    simp only [zero_mul] at hmul_den
    refine hmul_den.congr' ?_
    filter_upwards [hn_pos] with m hnm
    have hd_pos : (blockLen (n m) (codeMinDist (C m)) : ℝ) ≠ 0 := by
      have : 0 < codeMinDist (C m) := codeMinDist_pos_of_isGeneratorMatrix (hk m) (hG m) (hli m)
      rw [blockLen_def]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hne : (n m : ℝ) ≠ 0 := hnm.ne'
    field_simp
  have hhigh_num : Filter.Tendsto
      (fun m ↦ ((k m : ℝ) + Real.logb 2 (blockLen (n m) (codeMinDist (C m)) : ℝ)) / (n m : ℝ))
      Filter.atTop (nhds R) := by
    have hadd := hrate.add hlogd_over_n
    simp only [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [hn_pos] with m _
    ring
  have hhigh : Filter.Tendsto
      (fun m ↦ ((k m : ℝ) + Real.logb 2 (blockLen (n m) (codeMinDist (C m)) : ℝ)) /
        (blockLen (n m) (codeMinDist (C m)) : ℝ))
      Filter.atTop (nhds (R / 2)) := by
    have hdiv := hhigh_num.div hden (by norm_num)
    refine hdiv.congr' ?_
    filter_upwards [hn_pos] with m hnm
    have hd_pos : (blockLen (n m) (codeMinDist (C m)) : ℝ) ≠ 0 := by
      have : 0 < codeMinDist (C m) := codeMinDist_pos_of_isGeneratorMatrix (hk m) (hG m) (hli m)
      rw [blockLen_def]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hne : (n m : ℝ) ≠ 0 := hnm.ne'
    dsimp only [Pi.div_apply]
    field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun m ↦ (hbound m).1) (fun m ↦ (hbound m).2)

end Papers.arxiv_2401_15291
