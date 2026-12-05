module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "Mneimneh-type Binomial
   Sums of Multiple Harmonic-type Sums", arXiv:2403.17952, https://arxiv.org/abs/2403.17952.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import PaperLib.NumberTheory.MultipleZeta.SeqHarmonicSum

/-!
# Multiple Harmonic Sums, Star Sums, and $z$-Weighted Harmonic-Type Sums

This module defines the finite multiple harmonic and alternating generalized harmonic objects
used in Ende Pan and Ce Xu, *Mneimneh-type Binomial Sums of Multiple Harmonic-type Sums*
(`arXiv:2403.17952`, Sections 1 and 3.3), and connects them to the canonical carriers in
`PaperLib.NumberTheory`:

- `Papers.arxiv_2403_17952.unsignedHarmonic` ($\zeta_n(\mathbf{k})$) with its recurrence API,
  strictly antitone tuple sum representation, and bridge to `MultipleZeta.multipleHarmonic`;
- bridges for `MultipleZeta.unsignedHarmonicStar` ($\zeta_n^\star(\mathbf{k})$) to
  `MultipleZeta.seqHarmonicStarSum` and `Harmonic.genHarmonic`;
- `Papers.arxiv_2403_17952.mhtss` ($\zeta_n^\star(\mathbf{k}; z)$) with empty-list convention
  $\zeta_n^\star(\varnothing; z) = z^n$, specialization $\zeta_n^\star(\mathbf{k}; 1) =
  \zeta_n^\star(\mathbf{k})$, and antitone-tuple expansion;
- `Papers.arxiv_2403_17952.altGenHarmonic` ($\bar{H}_k^{(p)}$) with bridges to `mhtss` at
  $z = -1$ and `MultipleZeta.multipleHarmonicStar`.

## Main declarations

- `Papers.arxiv_2403_17952.unsignedHarmonic`
- `Papers.arxiv_2403_17952.unsignedHarmonicStar_eq_seqHarmonicStarSum`
- `Papers.arxiv_2403_17952.mhtss`
- `Papers.arxiv_2403_17952.altGenHarmonic`

## Source correspondence

- Section 1:
  `unsignedHarmonic`, `unsignedHarmonicStar_eq_seqHarmonicStarSum`,
  `unsignedHarmonicStar_singleton`, `mhtss`, `mhtss_one_right`
- Section 3.3 ($\bar{H}_k^{(p)}$): `altGenHarmonic`, `altGenHarmonic_eq_neg_mhtss`,
  `altGenHarmonic_eq_neg_multipleHarmonicStar`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17952

open Finset

section MultipleHarmonicDefs

/-- Finite unsigned multiple harmonic sum
$\zeta_n(k_1, \dots, k_r) =
  \sum_{n \ge n_1 > \cdots > n_r > 0} \frac{1}{n_1^{k_1} \cdots n_r^{k_r}}$,
with $\zeta_n(\varnothing) = 1$. -/
noncomputable def unsignedHarmonic (n : ℕ) (s : List ℕ) : ℝ :=
  MultipleZeta.seqHarmonicSum n (s.map fun k m ↦ 1 / (m : ℝ) ^ k)

/-- Definitional unfolding of `unsignedHarmonic`. -/
theorem unsignedHarmonic_def (n : ℕ) (s : List ℕ) :
    unsignedHarmonic n s = MultipleZeta.seqHarmonicSum n (s.map fun k m ↦ 1 / (m : ℝ) ^ k) :=
  rfl

/-- Empty-composition evaluation $\zeta_n(\varnothing) = 1$. -/
@[simp, grind =]
theorem unsignedHarmonic_nil (n : ℕ) : unsignedHarmonic n [] = 1 := rfl

/-- Head-unfolding step for `unsignedHarmonic`. -/
@[simp, grind =]
theorem unsignedHarmonic_cons (n k : ℕ) (ks : List ℕ) :
    unsignedHarmonic n (k :: ks) =
      ∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ k) * unsignedHarmonic (m - 1) ks := rfl

/-- At $n = 0$, `unsignedHarmonic 0 s = 0` for every nonempty list `s`. -/
@[simp, grind =]
theorem unsignedHarmonic_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) :
    unsignedHarmonic 0 s = 0 := by
  cases s with
  | nil => contradiction
  | cons _ _ => simp

/-- Vanishing $\zeta_n(s) = 0$ when $n < s.\mathrm{length}$. -/
theorem unsignedHarmonic_of_lt_length {n : ℕ} {s : List ℕ} (h : n < s.length) :
    unsignedHarmonic n s = 0 :=
  MultipleZeta.seqHarmonicSum_of_lt_length (by simpa using h)

/-- Upper-endpoint step recurrence for `unsignedHarmonic`. -/
@[grind =]
theorem unsignedHarmonic_succ (n k : ℕ) (ks : List ℕ) :
    unsignedHarmonic (n + 1) (k :: ks) =
      unsignedHarmonic n (k :: ks) + (1 / ((n + 1 : ℕ) : ℝ) ^ k) * unsignedHarmonic n ks := by
  simpa only [unsignedHarmonic_def, List.map_cons] using
    MultipleZeta.seqHarmonicSum_succ n (fun m ↦ 1 / (m : ℝ) ^ k)
      (ks.map fun j m ↦ 1 / (m : ℝ) ^ j)

/-- Depth-$1$ reduction $\zeta_n([k]) = H_n^{(k)}$. -/
theorem unsignedHarmonic_singleton (n k : ℕ) :
    unsignedHarmonic n [k] = Harmonic.genHarmonic n (k : ℝ) := by
  simp [Harmonic.genHarmonic_natCast]

private lemma sum_strictAnti_fin_cast {n r₁ r₂ : ℕ} (h : r₁ = r₂) (g : Fin r₁ → Fin n → ℝ) :
    (∑ u : {u : Fin r₁ → Fin n // StrictAnti u}, ∏ i : Fin r₁, g i (u.1 i)) =
      ∑ u : {u : Fin r₂ → Fin n // StrictAnti u}, ∏ i : Fin r₂, g (i.cast h.symm) (u.1 i) := by
  subst h; rfl

private lemma sum_antitone_fin_cast {n r₁ r₂ : ℕ} (h : r₁ = r₂) (g : Fin r₁ → Fin n → ℝ) :
    (∑ u : {u : Fin r₁ → Fin n // Antitone u}, ∏ i : Fin r₁, g i (u.1 i)) =
      ∑ u : {u : Fin r₂ → Fin n // Antitone u}, ∏ i : Fin r₂, g (i.cast h.symm) (u.1 i) := by
  subst h; rfl

/-- Representation of `unsignedHarmonic` via strictly antitone tuples in $\mathrm{Fin}\,n$. -/
theorem unsignedHarmonic_eq_sum_strictAnti (n : ℕ) (s : List ℕ) :
    unsignedHarmonic n s =
      ∑ u : {u : Fin s.length → Fin n // StrictAnti u},
        ∏ i : Fin s.length, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ s[i]) := by
  have hlen : (s.map fun k (m : ℕ) ↦ 1 / (m : ℝ) ^ k).length = s.length := List.length_map _
  rw [unsignedHarmonic_def, MultipleZeta.seqHarmonicSum_eq_sum_strictAnti]
  refine (sum_strictAnti_fin_cast hlen
      (fun i (m : Fin n) ↦ (s.map fun k (x : ℕ) ↦ 1 / (x : ℝ) ^ k)[i] ((m : ℕ) + 1))).trans ?_
  refine sum_congr rfl fun u _ ↦ prod_congr rfl fun i _ ↦ ?_
  simp [one_div]

/-- Nonnegativity of `unsignedHarmonic n s`. -/
theorem unsignedHarmonic_nonneg (n : ℕ) (s : List ℕ) : 0 ≤ unsignedHarmonic n s := by
  rw [unsignedHarmonic_eq_sum_strictAnti]
  exact sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by positivity

/-- Bridge identifying `unsignedHarmonic n s` with `MultipleZeta.multipleHarmonic` on positive
index lists. -/
theorem unsignedHarmonic_eq_multipleHarmonic (n : ℕ) {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c) :
    unsignedHarmonic n s =
      MultipleZeta.multipleHarmonic n (MultipleZeta.SignedIndex.ofPosList s hs) := by
  rw [unsignedHarmonic_eq_sum_strictAnti, MultipleZeta.multipleHarmonic_def]
  have hlen : (MultipleZeta.SignedIndex.ofPosList s hs).length = s.length :=
    MultipleZeta.SignedIndex.length_ofPosList s hs
  symm
  refine (sum_strictAnti_fin_cast hlen (n := n) (fun i (m : Fin n) ↦
    (MultipleZeta.SignedIndex.ofPosList s hs)[i].sgn ^ ((m : ℕ) + 1) /
      ((((m : ℕ) : ℝ) + 1) ^ (MultipleZeta.SignedIndex.ofPosList s hs)[i].abs))).trans ?_
  refine sum_congr rfl fun u _ ↦ prod_congr rfl fun i _ ↦ ?_
  rw [MultipleZeta.SignedIndex.getElem_ofPosList_sgn,
    MultipleZeta.SignedIndex.getElem_ofPosList_abs, one_pow]

/-- Bridge expressing `MultipleZeta.unsignedHarmonicStar` via `MultipleZeta.seqHarmonicStarSum`. -/
theorem unsignedHarmonicStar_eq_seqHarmonicStarSum (n : ℕ) (s : List ℕ) :
    MultipleZeta.unsignedHarmonicStar n s =
      MultipleZeta.seqHarmonicStarSum n (s.map fun k m ↦ 1 / (m : ℝ) ^ k) := by
  have hlen : (s.map fun k (m : ℕ) ↦ 1 / (m : ℝ) ^ k).length = s.length := List.length_map _
  rw [MultipleZeta.seqHarmonicStarSum_eq_sum_antitone, MultipleZeta.unsignedHarmonicStar_def]
  refine (sum_antitone_fin_cast hlen.symm
    (fun i (m : Fin n) ↦ 1 / (((m : ℕ) : ℝ) + 1) ^ s[i])).trans ?_
  refine sum_congr rfl fun u _ ↦ prod_congr rfl fun i _ ↦ ?_
  simp [one_div]

/-- Depth-$1$ reduction $\zeta_n^\star([k]) = H_n^{(k)}$. -/
theorem unsignedHarmonicStar_singleton (n k : ℕ) :
    MultipleZeta.unsignedHarmonicStar n [k] = Harmonic.genHarmonic n (k : ℝ) := by
  rw [unsignedHarmonicStar_eq_seqHarmonicStarSum, List.map_singleton,
    MultipleZeta.seqHarmonicStarSum_singleton, Harmonic.genHarmonic_natCast]

/-- Recursive $z$-weighted multiple harmonic-type star sum
$\zeta_n^\star(k_1, \dots, k_r; z) =
  \sum_{n \ge n_1 \ge \cdots \ge n_r > 0} \frac{z^{n_r}}{n_1^{k_1} \cdots n_r^{k_r}}$,
with empty-list convention $\zeta_n^\star(\varnothing; z) = z^n$. -/
noncomputable def mhtss (n : ℕ) : List ℕ → ℝ → ℝ
  | [], z => z ^ n
  | k :: ks, z => ∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ k) * mhtss m ks z

/-- Definitional unfolding of `mhtss`. -/
theorem mhtss_def (n : ℕ) (s : List ℕ) (z : ℝ) :
    mhtss n s z = match s with
      | [] => z ^ n
      | k :: ks => ∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ k) * mhtss m ks z := by
  cases s <;> rfl

/-- Empty-composition evaluation $\zeta_n^\star(\varnothing; z) = z^n$. -/
@[simp, grind =]
theorem mhtss_nil (n : ℕ) (z : ℝ) : mhtss n [] z = z ^ n := rfl

/-- Head-unfolding step for `mhtss`. -/
@[simp, grind =]
theorem mhtss_cons (n k : ℕ) (ks : List ℕ) (z : ℝ) :
    mhtss n (k :: ks) z = ∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ k) * mhtss m ks z := rfl

/-- At $n = 0$, `mhtss 0 s z = 0` for every nonempty list `s`. -/
@[simp, grind =]
theorem mhtss_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) (z : ℝ) : mhtss 0 s z = 0 := by
  cases s with
  | nil => contradiction
  | cons _ _ => simp

/-- At $z = 0$, `mhtss n s 0 = 0` for every nonempty list `s`. -/
@[simp, grind =]
theorem mhtss_zero_right (n : ℕ) {s : List ℕ} (hs : s ≠ []) : mhtss n s 0 = 0 := by
  induction s generalizing n with
  | nil => contradiction
  | cons k ks ih =>
    rw [mhtss_cons]
    refine sum_eq_zero fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    cases ks with
    | nil => simp [zero_pow (by omega : m ≠ 0)]
    | cons k₂ ks₂ => rw [ih m (List.cons_ne_nil k₂ ks₂), mul_zero]

/-- Upper-endpoint step recurrence for `mhtss`. -/
@[grind =]
theorem mhtss_succ (n k : ℕ) (ks : List ℕ) (z : ℝ) :
    mhtss (n + 1) (k :: ks) z =
      mhtss n (k :: ks) z + (1 / ((n + 1 : ℕ) : ℝ) ^ k) * mhtss (n + 1) ks z := by
  rw [mhtss_cons, sum_Icc_succ_top (Nat.succ_pos n), mhtss_cons]

/-- Depth-$1$ evaluation $\zeta_n^\star([k]; z) = \sum_{m=1}^n \frac{z^m}{m^k}$. -/
@[grind =]
theorem mhtss_singleton (n k : ℕ) (z : ℝ) :
    mhtss n [k] z = ∑ m ∈ Icc 1 n, z ^ m / (m : ℝ) ^ k := by
  rw [mhtss_cons]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [mhtss_nil, one_div, inv_mul_eq_div]

/-- Specialization at $z = 1$: $\zeta_n^\star(s; 1) = \zeta_n^\star(s)$ for every list $s$. -/
@[simp, grind =]
theorem mhtss_one_right (n : ℕ) (s : List ℕ) :
    mhtss n s 1 = MultipleZeta.unsignedHarmonicStar n s := by
  induction s generalizing n with
  | nil => simp
  | cons k ks ih =>
    rw [mhtss_cons, unsignedHarmonicStar_eq_seqHarmonicStarSum, List.map_cons,
      MultipleZeta.seqHarmonicStarSum_cons]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [ih m, unsignedHarmonicStar_eq_seqHarmonicStarSum]

private noncomputable def mhtssSeqs : List ℕ → ℝ → List (ℕ → ℝ)
  | [], _ => []
  | [k], z => [fun m ↦ z ^ m / (m : ℝ) ^ k]
  | k :: c :: cs, z => (fun m ↦ 1 / (m : ℝ) ^ k) :: mhtssSeqs (c :: cs) z

private lemma mhtssSeqs_length (s : List ℕ) (z : ℝ) : (mhtssSeqs s z).length = s.length := by
  cases s with
  | nil => rfl
  | cons k ks =>
    induction ks generalizing k with
    | nil => rfl
    | cons c cs ih => simp [mhtssSeqs, ih]

private lemma mhtss_cons_eq_seqHarmonicStarSum (n k : ℕ) (ks : List ℕ) (z : ℝ) :
    mhtss n (k :: ks) z = MultipleZeta.seqHarmonicStarSum n (mhtssSeqs (k :: ks) z) := by
  induction ks generalizing n k with
  | nil =>
    rw [mhtss_singleton, mhtssSeqs, MultipleZeta.seqHarmonicStarSum_singleton]
  | cons c cs ih =>
    rw [mhtss_cons, mhtssSeqs, MultipleZeta.seqHarmonicStarSum_cons]
    exact sum_congr rfl fun m _ ↦ by rw [ih m c]

private lemma getElem_mhtssSeqs (k : ℕ) (ks : List ℕ) (z : ℝ) {i : ℕ} (hi : i < (k :: ks).length)
    (m : ℕ) :
    ((mhtssSeqs (k :: ks) z)[i]'((mhtssSeqs_length (k :: ks) z).symm ▸ hi)) m =
      (if i = ks.length then z ^ m else 1) / (m : ℝ) ^ ((k :: ks)[i]'hi) := by
  induction ks generalizing k i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rfl
  | cons c cs ih =>
    cases i with
    | zero =>
      change (1 : ℝ) / (m : ℝ) ^ k = (if 0 = (c :: cs).length then z ^ m else 1) / (m : ℝ) ^ k
      simp
    | succ i =>
      have hsub :
          ((mhtssSeqs (k :: c :: cs) z)[i + 1]'((mhtssSeqs_length (k :: c :: cs) z).symm ▸ hi)) m =
            ((mhtssSeqs (c :: cs) z)[i]'((mhtssSeqs_length (c :: cs) z).symm ▸
              (by simpa using hi : i < (c :: cs).length))) m := rfl
      rw [hsub, ih c (by simpa using hi)]
      simp

private lemma prod_mhtssSeqs (k : ℕ) (ks : List ℕ) (z : ℝ) (u : Fin (k :: ks).length → ℕ) :
    (∏ i : Fin (k :: ks).length,
      (mhtssSeqs (k :: ks) z)[i.cast (mhtssSeqs_length (k :: ks) z).symm] (u i + 1)) =
    z ^ (u ⟨ks.length, by simp⟩ + 1) *
      ∏ i : Fin (k :: ks).length, 1 / (((u i : ℕ) + 1 : ℝ) ^ (k :: ks)[i]) := by
  have hterm : ∀ i : Fin (k :: ks).length,
      (mhtssSeqs (k :: ks) z)[i.cast (mhtssSeqs_length (k :: ks) z).symm] (u i + 1) =
        (if i = ⟨ks.length, by simp⟩ then z ^ (u i + 1) else 1) *
          (1 / (((u i : ℕ) + 1 : ℝ) ^ (k :: ks)[i])) := fun i ↦ by
    have hg := getElem_mhtssSeqs k ks z i.2 (u i + 1)
    have hl : (mhtssSeqs (k :: ks) z)[i.cast (mhtssSeqs_length (k :: ks) z).symm] (u i + 1) =
        ((mhtssSeqs (k :: ks) z)[i.1]'((mhtssSeqs_length (k :: ks) z).symm ▸ i.2)) (u i + 1) :=
      rfl
    rw [hl, hg]
    have heq : (i = ⟨ks.length, by simp⟩) ↔ (i.1 = ks.length) := Fin.ext_iff
    simp only [heq, Fin.getElem_fin, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hterm, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

/-- Explicit antitone-tuple sum formula for `mhtss` on any nonempty composition $k :: \mathrm{ks}$:
$\zeta_n^\star(k_1, \dots, k_r; z) =
  \sum_{n \ge n_1 \ge \cdots \ge n_r \ge 1} \frac{z^{n_r}}{n_1^{k_1} \cdots n_r^{k_r}}$. -/
theorem mhtss_cons_eq_sum_antitone (n k : ℕ) (ks : List ℕ) (z : ℝ) :
    mhtss n (k :: ks) z =
      ∑ u : {u : Fin (k :: ks).length → Fin n // Antitone u},
        z ^ ((u.1 ⟨ks.length, by simp⟩ : ℕ) + 1) *
          ∏ i : Fin (k :: ks).length, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ (k :: ks)[i]) := by
  rw [mhtss_cons_eq_seqHarmonicStarSum, MultipleZeta.seqHarmonicStarSum_eq_sum_antitone]
  refine (sum_antitone_fin_cast (mhtssSeqs_length (k :: ks) z)
      (fun i (m : Fin n) ↦ (mhtssSeqs (k :: ks) z)[i] ((m : ℕ) + 1))).trans ?_
  refine sum_congr rfl fun u _ ↦ ?_
  simpa using prod_mhtssSeqs k ks z (fun i ↦ (u.1 i : ℕ))

/-- The $k$-th alternating generalized harmonic number of order $p$:
$\bar{H}_k^{(p)} = \sum_{j=1}^k \frac{(-1)^{j - 1}}{j^p}$. -/
noncomputable def altGenHarmonic (k p : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ) ^ p

/-- Definitional unfolding of `altGenHarmonic`. -/
theorem altGenHarmonic_def (k p : ℕ) :
    altGenHarmonic k p = ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ) ^ p := rfl

/-- At $k = 0$, $\bar{H}_0^{(p)} = 0$. -/
@[simp, grind =]
theorem altGenHarmonic_zero_left (p : ℕ) : altGenHarmonic 0 p = 0 := by simp [altGenHarmonic_def]

/-- Step recurrence for `altGenHarmonic`. -/
theorem altGenHarmonic_succ (k p : ℕ) :
    altGenHarmonic (k + 1) p = altGenHarmonic k p + (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ p := by
  rw [altGenHarmonic_def, sum_Icc_succ_top (Nat.succ_pos k), altGenHarmonic_def,
    Nat.add_sub_cancel]

/-- Bridge relating `altGenHarmonic` to `mhtss` at $z = -1$:
$\bar{H}_k^{(p)} = -\zeta_k^\star([p]; -1)$. -/
theorem altGenHarmonic_eq_neg_mhtss (k p : ℕ) :
    altGenHarmonic k p = -mhtss k [p] (-1) := by
  rw [altGenHarmonic_def, mhtss_singleton, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [Nat.add_sub_cancel, pow_succ', neg_one_mul, neg_div, neg_neg]

/-- Bridge identifying `altGenHarmonic k p` with
`-MultipleZeta.multipleHarmonicStar k [ofNeg hp]`. -/
theorem altGenHarmonic_eq_neg_multipleHarmonicStar (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    altGenHarmonic k p =
      -MultipleZeta.multipleHarmonicStar k [MultipleZeta.SignedIndex.ofNeg hp] := by
  rw [MultipleZeta.multipleHarmonicStar_singleton, MultipleZeta.multipleHarmonic_singleton,
    altGenHarmonic_def, ← sum_neg_distrib]
  refine sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ mem_range.mpr (by have := mem_Icc.mp hj; omega))
    (fun a ha b hb h ↦ by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
    (fun m hm ↦ ⟨m + 1, mem_Icc.mpr ⟨by omega,
      by have := mem_range.mp hm; omega⟩, by omega⟩) fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  simp [pow_succ', neg_div]

end MultipleHarmonicDefs

end Papers.arxiv_2403_17952
