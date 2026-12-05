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

public import Papers.arxiv_2401_15291.BRC

/-!
# Unary Codes, 5-Chunk Block Decomposition, Intermediate Words, and Interpolation

Formalizes the unary code `(unaryEnc, unaryDec)` (`def:unary`), the `blockLen n D = 2 * n + 3 * D`
5-chunk slice/assembly API `(chunkS1, chunkC1, chunkS2, chunkC2, chunkS3, assemble5Chunks)`,
the intermediate code words `encW` and `wWord` (`def:calw`), and coordinate-wise Hamming-path
interpolation `interpWord` along sorted differing positions `diffPosList`.

## Main declarations

- `Papers.arxiv_2401_15291.unaryEnc`, `Papers.arxiv_2401_15291.unaryDec`: unary encoding
  `1^v ∘ 0^{ℓ - v}` and minimum-distance unary decoder on `Fin ℓ → ZMod 2`.
- `Papers.arxiv_2401_15291.blockLen`, `Papers.arxiv_2401_15291.chunkS1`, `chunkC1`,
  `chunkS2`, `chunkC2`, `chunkS3`, `chunkS3Init`, `assemble5Chunks`: exact chunk decomposition of
  length `2 * n + 3 * D`, with additive Hamming distance splitting `hammingDist_eq_sum_chunks`.
- `Papers.arxiv_2401_15291.encW`, `Papers.arxiv_2401_15291.wWord`: intermediate codewords
  `b^D ∘ c ∘ b^D ∘ c ∘ b^D` (`def:calw`) and step distance `2 * ‖a_{z_ℓ}‖ + 3 * D`.
- `Papers.arxiv_2401_15291.diffPosList`, `Papers.arxiv_2401_15291.interpWord`: sorted
  differing-coordinate path interpolation matching `pref_{h}(v) ∘ suff_{h+1}(u)`.

## Source correspondence

Corresponds to `arxiv_version.tex` (`arXiv:2401.15291v1`):
- Unary code definition (`L129–L134`): `unaryEnc`, `unaryDec`, `hammingDist_unaryEnc_unaryDec_le`,
  `hammingDist_unaryEnc_unaryEnc`, `unaryDec_unaryEnc`.
- `\label{def:calw}` (`L182–L192`): `blockLen`, `parityBit`, `encW`, `wWord`,
  `hammingDist_wWord_succ`.
- Chunk decomposition (`L271–L278`) and `pref`/`suff` crossover (`L209`): `chunkS1`, `chunkC1`,
  `chunkS2`, `chunkC2`, `chunkS3`, `diffPosList`, `interpWord`, `interpWord_eq_pref_suff`.

## Formalization Notes

None in this module (`L110` 0-vs-1-indexed `pref_i` notation is formalized consistently as `p ≤ h`).
-/

public section

namespace Papers.arxiv_2401_15291

/-! ### Unary Code -/

private lemma hammingDist_eq_card_filter {d : ℕ} (x y : Fin d → ZMod 2) :
    hammingDist x y = (Finset.univ.filter fun p : Fin d ↦ x p ≠ y p).card := by
  rw [TauCeti.hammingDist_eq_ncard_setOf_ne, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

private lemma natAbs_sub_eq_of_le {a b : ℕ} (h : a ≤ b) :
    ((a : ℤ) - (b : ℤ)).natAbs = b - a := by
  have hsub : ((a : ℤ) - (b : ℤ)) = -((b - a : ℕ) : ℤ) := by omega
  rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]

private lemma natAbs_sub_symm (a b : ℕ) :
    ((a : ℤ) - (b : ℤ)).natAbs = ((b : ℤ) - (a : ℤ)).natAbs := by
  rw [← Int.natAbs_neg, neg_sub]

/-- Unary codeword `1^v ∘ 0^{ℓ - v}` in `Fin ℓ → ZMod 2`. -/
def unaryEnc (ℓ v : ℕ) : Fin ℓ → ZMod 2 :=
  fun p ↦ if p.val < v then 1 else 0

lemma unaryEnc_def (ℓ v : ℕ) (p : Fin ℓ) :
    unaryEnc ℓ v p = if p.val < v then 1 else 0 := (rfl)

@[simp]
lemma unaryEnc_apply_lt {ℓ v : ℕ} (p : Fin ℓ) (hp : p.val < v) :
    unaryEnc ℓ v p = 1 := by
  simp [unaryEnc_def, hp]

@[simp]
lemma unaryEnc_apply_ge {ℓ v : ℕ} (p : Fin ℓ) (hp : v ≤ p.val) :
    unaryEnc ℓ v p = 0 := by
  have hnot : ¬ (p.val < v) := by omega
  simp [unaryEnc_def, hnot]

private def unaryDecAux (ℓ : ℕ) (x : Fin ℓ → ZMod 2) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let best := unaryDecAux ℓ x m
    if m + 1 ≤ ℓ ∧
        hammingDist x (unaryEnc ℓ (m + 1)) < hammingDist x (unaryEnc ℓ best) then
      m + 1
    else best

private lemma unaryDecAux_le (ℓ : ℕ) (x : Fin ℓ → ZMod 2) (m : ℕ) :
    unaryDecAux ℓ x m ≤ ℓ := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    dsimp [unaryDecAux]
    split_ifs with h
    · exact h.1
    · exact ih

private lemma hammingDist_unaryEnc_unaryDecAux_le (ℓ : ℕ) (x : Fin ℓ → ZMod 2) (m : ℕ) :
    ∀ v ≤ min m ℓ,
      hammingDist x (unaryEnc ℓ (unaryDecAux ℓ x m)) ≤ hammingDist x (unaryEnc ℓ v) := by
  induction m with
  | zero =>
    intro v hv
    have hv0 : v = 0 := by omega
    subst hv0
    simp [unaryDecAux]
  | succ m ih =>
    intro v hv
    dsimp [unaryDecAux]
    split_ifs with h
    · by_cases hv_eq : v = m + 1
      · subst hv_eq; exact le_rfl
      · have hv' : v ≤ min m ℓ := by omega
        exact h.2.le.trans (ih v hv')
    · by_cases hv_eq : v = m + 1
      · subst hv_eq
        have hm1 : m + 1 ≤ ℓ := by omega
        have hnot : ¬ (hammingDist x (unaryEnc ℓ (m + 1)) <
            hammingDist x (unaryEnc ℓ (unaryDecAux ℓ x m))) := fun hlt ↦ h ⟨hm1, hlt⟩
        exact Nat.not_lt.mp hnot
      · exact ih v (by omega)

/-- Minimum-distance unary decoder returning `v ≤ ℓ` minimizing `hammingDist x (unaryEnc ℓ v)`
(breaking ties by smallest `v`). -/
def unaryDec (ℓ : ℕ) (x : Fin ℓ → ZMod 2) : ℕ :=
  unaryDecAux ℓ x ℓ

lemma unaryDec_le (ℓ : ℕ) (x : Fin ℓ → ZMod 2) : unaryDec ℓ x ≤ ℓ :=
  unaryDecAux_le ℓ x ℓ

lemma hammingDist_unaryEnc_unaryDec_le (ℓ : ℕ) (x : Fin ℓ → ZMod 2) {v : ℕ} (hv : v ≤ ℓ) :
    hammingDist x (unaryEnc ℓ (unaryDec ℓ x)) ≤ hammingDist x (unaryEnc ℓ v) :=
  hammingDist_unaryEnc_unaryDecAux_le ℓ x ℓ v (by omega)

private lemma unaryDecAux_le_self (ℓ : ℕ) (x : Fin ℓ → ZMod 2) (m : ℕ) :
    unaryDecAux ℓ x m ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ a ih => dsimp [unaryDecAux]; split_ifs <;> omega

/-- Tie-breaking property of `unaryDec`: if `v < w ≤ ℓ` and `v` is at least as close to `x`
as `w`, `unaryDec` never returns `w`. -/
lemma unaryDec_ne_of_lt_of_le {ℓ v w : ℕ} (x : Fin ℓ → ZMod 2) (hvw : v < w) (hw : w ≤ ℓ)
    (hdist : hammingDist x (unaryEnc ℓ v) ≤ hammingDist x (unaryEnc ℓ w)) :
    unaryDec ℓ x ≠ w := by
  have h1 : ∀ m, w ≤ m → unaryDecAux ℓ x m ≠ w := by
    intro m hm
    induction m with
    | zero => omega
    | succ n ih =>
      dsimp [unaryDecAux]
      split_ifs with h
      · by_cases hn : n + 1 = w
        · subst hn
          have hbest := hammingDist_unaryEnc_unaryDecAux_le ℓ x n v (by omega)
          omega
        · exact hn
      · by_cases hn : n + 1 = w
        · subst hn
          have hle := unaryDecAux_le_self ℓ x n
          omega
        · exact ih (by omega)
  exact h1 ℓ hw

/-- Exact Hamming distance between two unary codewords: `Δ(Enc_U(v₁), Enc_U(v₂)) = |v₁ - v₂|`. -/
lemma hammingDist_unaryEnc_unaryEnc {ℓ v₁ v₂ : ℕ} (h1 : v₁ ≤ ℓ) (h2 : v₂ ≤ ℓ) :
    hammingDist (unaryEnc ℓ v₁) (unaryEnc ℓ v₂) = ((v₁ : ℤ) - (v₂ : ℤ)).natAbs := by
  suffices hle : ∀ a b : ℕ, a ≤ b → b ≤ ℓ →
      hammingDist (unaryEnc ℓ a) (unaryEnc ℓ b) = b - a by
    rcases le_total v₁ v₂ with hab | hba
    · rw [hle v₁ v₂ hab h2, natAbs_sub_eq_of_le hab]
    · rw [hammingDist_comm, hle v₂ v₁ hba h1, natAbs_sub_symm, natAbs_sub_eq_of_le hba]
  intro a b hab hbℓ
  rw [hammingDist_eq_card_filter]
  have hcard :
      (Finset.univ.filter fun p : Fin ℓ ↦ unaryEnc ℓ a p ≠ unaryEnc ℓ b p).card =
        (Finset.Ico a b).card := by
    apply Finset.card_bij (fun p _ ↦ p.val)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, unaryEnc_def] at hp
      simp only [Finset.mem_Ico]
      by_cases hpa : p.val < a <;> by_cases hpb : p.val < b
      · simp [hpa, hpb] at hp
      · omega
      · exact ⟨by omega, hpb⟩
      · simp [hpa, hpb] at hp
    · intro p₁ _ p₂ _ h
      exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, unaryEnc_def]
      have h1' : ¬ (m < a) := by omega
      have h2' : m < b := hm.2
      simp [h1', h2']
  rw [hcard, Nat.card_Ico]

lemma unaryDec_unaryEnc {ℓ v : ℕ} (hv : v ≤ ℓ) : unaryDec ℓ (unaryEnc ℓ v) = v := by
  have hle := hammingDist_unaryEnc_unaryDec_le ℓ (unaryEnc ℓ v) hv
  rw [hammingDist_self, Nat.le_zero, hammingDist_eq_zero] at hle
  have hd : hammingDist (unaryEnc ℓ v) (unaryEnc ℓ (unaryDec ℓ (unaryEnc ℓ v))) = 0 := by
    rw [← hle, hammingDist_self]
  rw [hammingDist_unaryEnc_unaryEnc hv (unaryDec_le _ _)] at hd
  have hsub : ((v : ℤ) - (unaryDec ℓ (unaryEnc ℓ v) : ℤ)) = 0 := Int.natAbs_eq_zero.mp hd
  omega

/-! ### 5-Chunk Block Coordinates and Assembly -/

/-- Block length `d = 2 * n + 3 * D` of intermediate and final Gray codewords (`def:calw`). -/
def blockLen (n D : ℕ) : ℕ := 2 * n + 3 * D

lemma blockLen_def (n D : ℕ) : blockLen n D = 2 * n + 3 * D := (rfl)

/-- First repetition chunk `s_1(x) = x[0 : D]`. -/
def chunkS1 {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) : Fin D → ZMod 2 :=
  fun j ↦ x ⟨j.val, by rw [blockLen_def]; omega⟩

lemma chunkS1_def {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) (j : Fin D) :
    chunkS1 x j = x ⟨j.val, by rw [blockLen_def]; omega⟩ := (rfl)

/-- First base-code chunk `c̃_1(x) = x[D : D + n]`. -/
def chunkC1 {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) : Fin n → ZMod 2 :=
  fun j ↦ x ⟨D + j.val, by rw [blockLen_def]; omega⟩

lemma chunkC1_def {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) (j : Fin n) :
    chunkC1 x j = x ⟨D + j.val, by rw [blockLen_def]; omega⟩ := (rfl)

/-- Middle repetition chunk `s_2(x) = x[D + n : 2 * D + n]`. -/
def chunkS2 {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) : Fin D → ZMod 2 :=
  fun j ↦ x ⟨D + n + j.val, by rw [blockLen_def]; omega⟩

lemma chunkS2_def {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) (j : Fin D) :
    chunkS2 x j = x ⟨D + n + j.val, by rw [blockLen_def]; omega⟩ := (rfl)

/-- Second base-code chunk `c̃_2(x) = x[2 * D + n : 2 * D + 2 * n]`. -/
def chunkC2 {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) : Fin n → ZMod 2 :=
  fun j ↦ x ⟨2 * D + n + j.val, by rw [blockLen_def]; omega⟩

lemma chunkC2_def {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) (j : Fin n) :
    chunkC2 x j = x ⟨2 * D + n + j.val, by rw [blockLen_def]; omega⟩ := (rfl)

/-- Final repetition chunk `s_3(x) = x[2 * D + 2 * n : 3 * D + 2 * n]`. -/
def chunkS3 {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) : Fin D → ZMod 2 :=
  fun j ↦ x ⟨2 * D + 2 * n + j.val, by rw [blockLen_def]; omega⟩

lemma chunkS3_def {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) (j : Fin D) :
    chunkS3 x j = x ⟨2 * D + 2 * n + j.val, by rw [blockLen_def]; omega⟩ := (rfl)

/-- Initial `D - 1` coordinates of `s_3(x)`, i.e. `x[2 * D + 2 * n : 3 * D + 2 * n - 1)`. -/
def chunkS3Init {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) : Fin (D - 1) → ZMod 2 :=
  fun j ↦ x ⟨2 * D + 2 * n + j.val, by rw [blockLen_def]; omega⟩

lemma chunkS3Init_def {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) (j : Fin (D - 1)) :
    chunkS3Init x j = x ⟨2 * D + 2 * n + j.val, by rw [blockLen_def]; omega⟩ := (rfl)

/-- Concatenate five chunks `s_1, c̃_1, s_2, c̃_2, s_3` into `Fin (blockLen n D) → ZMod 2`. -/
def assemble5Chunks {n D : ℕ} (s1 : Fin D → ZMod 2) (c1 : Fin n → ZMod 2)
    (s2 : Fin D → ZMod 2) (c2 : Fin n → ZMod 2) (s3 : Fin D → ZMod 2) :
    Fin (blockLen n D) → ZMod 2 :=
  fun p ↦
    if h1 : p.val < D then s1 ⟨p.val, h1⟩
    else if h2 : p.val < D + n then c1 ⟨p.val - D, by omega⟩
    else if h3 : p.val < 2 * D + n then s2 ⟨p.val - (D + n), by omega⟩
    else if h4 : p.val < 2 * D + 2 * n then c2 ⟨p.val - (2 * D + n), by omega⟩
    else s3 ⟨p.val - (2 * D + 2 * n), by
      have hp : p.val < 2 * n + 3 * D := by simpa [blockLen_def] using p.isLt
      omega⟩

@[simp]
lemma chunkS1_assemble5Chunks {n D : ℕ} (s1 : Fin D → ZMod 2) (c1 : Fin n → ZMod 2)
    (s2 : Fin D → ZMod 2) (c2 : Fin n → ZMod 2) (s3 : Fin D → ZMod 2) :
    chunkS1 (assemble5Chunks s1 c1 s2 c2 s3) = s1 := by
  ext j; simp [chunkS1, assemble5Chunks, j.isLt]

@[simp]
lemma chunkC1_assemble5Chunks {n D : ℕ} (s1 : Fin D → ZMod 2) (c1 : Fin n → ZMod 2)
    (s2 : Fin D → ZMod 2) (c2 : Fin n → ZMod 2) (s3 : Fin D → ZMod 2) :
    chunkC1 (assemble5Chunks s1 c1 s2 c2 s3) = c1 := by
  ext j
  have h1 : ¬ (D + j.val < D) := by omega
  have h2 : D + j.val < D + n := by omega
  simp [chunkC1, assemble5Chunks, h1, h2]

@[simp]
lemma chunkS2_assemble5Chunks {n D : ℕ} (s1 : Fin D → ZMod 2) (c1 : Fin n → ZMod 2)
    (s2 : Fin D → ZMod 2) (c2 : Fin n → ZMod 2) (s3 : Fin D → ZMod 2) :
    chunkS2 (assemble5Chunks s1 c1 s2 c2 s3) = s2 := by
  ext j
  have h1 : ¬ (D + n + j.val < D) := by omega
  have h2 : ¬ (D + n + j.val < D + n) := by omega
  have h3 : D + n + j.val < 2 * D + n := by omega
  simp [chunkS2, assemble5Chunks, h1, h2, h3]

@[simp]
lemma chunkC2_assemble5Chunks {n D : ℕ} (s1 : Fin D → ZMod 2) (c1 : Fin n → ZMod 2)
    (s2 : Fin D → ZMod 2) (c2 : Fin n → ZMod 2) (s3 : Fin D → ZMod 2) :
    chunkC2 (assemble5Chunks s1 c1 s2 c2 s3) = c2 := by
  ext j
  have h1 : ¬ (2 * D + n + j.val < D) := by omega
  have h2 : ¬ (2 * D + n + j.val < D + n) := by omega
  have h3 : ¬ (2 * D + n + j.val < 2 * D + n) := by omega
  have h4 : 2 * D + n + j.val < 2 * D + 2 * n := by omega
  simp [chunkC2, assemble5Chunks, h1, h2, h3, h4]

@[simp]
lemma chunkS3_assemble5Chunks {n D : ℕ} (s1 : Fin D → ZMod 2) (c1 : Fin n → ZMod 2)
    (s2 : Fin D → ZMod 2) (c2 : Fin n → ZMod 2) (s3 : Fin D → ZMod 2) :
    chunkS3 (assemble5Chunks s1 c1 s2 c2 s3) = s3 := by
  ext j
  have h1 : ¬ (2 * D + 2 * n + j.val < D) := by omega
  have h2 : ¬ (2 * D + 2 * n + j.val < D + n) := by omega
  have h3 : ¬ (2 * D + 2 * n + j.val < 2 * D + n) := by omega
  have h4 : ¬ (2 * D + 2 * n + j.val < 2 * D + 2 * n) := by omega
  simp [chunkS3, assemble5Chunks, h1, h2, h3, h4]

@[simp]
lemma chunkS1_add {n D : ℕ} (x y : Fin (blockLen n D) → ZMod 2) :
    chunkS1 (x + y) = chunkS1 x + chunkS1 y := (rfl)

@[simp]
lemma chunkC1_add {n D : ℕ} (x y : Fin (blockLen n D) → ZMod 2) :
    chunkC1 (x + y) = chunkC1 x + chunkC1 y := (rfl)

@[simp]
lemma chunkS2_add {n D : ℕ} (x y : Fin (blockLen n D) → ZMod 2) :
    chunkS2 (x + y) = chunkS2 x + chunkS2 y := (rfl)

@[simp]
lemma chunkC2_add {n D : ℕ} (x y : Fin (blockLen n D) → ZMod 2) :
    chunkC2 (x + y) = chunkC2 x + chunkC2 y := (rfl)

@[simp]
lemma chunkS3_add {n D : ℕ} (x y : Fin (blockLen n D) → ZMod 2) :
    chunkS3 (x + y) = chunkS3 x + chunkS3 y := (rfl)

@[simp]
lemma chunkS3Init_add {n D : ℕ} (x y : Fin (blockLen n D) → ZMod 2) :
    chunkS3Init (x + y) = chunkS3Init x + chunkS3Init y := (rfl)

@[simp]
lemma assemble5Chunks_chunks {n D : ℕ} (x : Fin (blockLen n D) → ZMod 2) :
    assemble5Chunks (chunkS1 x) (chunkC1 x) (chunkS2 x) (chunkC2 x) (chunkS3 x) = x := by
  ext p
  dsimp [assemble5Chunks, chunkS1, chunkC1, chunkS2, chunkC2, chunkS3]
  split_ifs <;> congr 1 <;> ext <;> dsimp <;> omega

lemma ext_chunks {n D : ℕ} {x y : Fin (blockLen n D) → ZMod 2} :
    x = y ↔ chunkS1 x = chunkS1 y ∧ chunkC1 x = chunkC1 y ∧
      chunkS2 x = chunkS2 y ∧ chunkC2 x = chunkC2 y ∧ chunkS3 x = chunkS3 y := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [← assemble5Chunks_chunks x, ← assemble5Chunks_chunks y, h1, h2, h3, h4, h5]

private def chunkSumEquiv (n D : ℕ) :
    Fin D ⊕ (Fin n ⊕ (Fin D ⊕ (Fin n ⊕ Fin D))) ≃ Fin (blockLen n D) where
  toFun s := match s with
    | .inl j => ⟨j.val, by rw [blockLen_def]; omega⟩
    | .inr (.inl j) => ⟨D + j.val, by rw [blockLen_def]; omega⟩
    | .inr (.inr (.inl j)) => ⟨D + n + j.val, by rw [blockLen_def]; omega⟩
    | .inr (.inr (.inr (.inl j))) => ⟨2 * D + n + j.val, by rw [blockLen_def]; omega⟩
    | .inr (.inr (.inr (.inr j))) => ⟨2 * D + 2 * n + j.val, by rw [blockLen_def]; omega⟩
  invFun p :=
    if h1 : p.val < D then .inl ⟨p.val, h1⟩
    else if h2 : p.val < D + n then .inr (.inl ⟨p.val - D, by omega⟩)
    else if h3 : p.val < 2 * D + n then .inr (.inr (.inl ⟨p.val - (D + n), by omega⟩))
    else if h4 : p.val < 2 * D + 2 * n then
      .inr (.inr (.inr (.inl ⟨p.val - (2 * D + n), by omega⟩)))
    else .inr (.inr (.inr (.inr ⟨p.val - (2 * D + 2 * n), by
      have hp : p.val < 2 * n + 3 * D := by simpa [blockLen_def] using p.isLt
      omega⟩)))
  left_inv s := by
    rcases s with j | j | j | j | j
    · simp [j.isLt]
    · simp [show ¬ (D + j.val < D) from by omega, show D + j.val < D + n from by omega]
    · simp [show ¬ (D + n + j.val < D) from by omega,
        show ¬ (D + n + j.val < D + n) from by omega, show D + n + j.val < 2 * D + n from by omega]
    · simp [show ¬ (2 * D + n + j.val < D) from by omega,
        show ¬ (2 * D + n + j.val < D + n) from by omega,
        show ¬ (2 * D + n + j.val < 2 * D + n) from by omega,
        show 2 * D + n + j.val < 2 * D + 2 * n from by omega]
    · simp [show ¬ (2 * D + 2 * n + j.val < D) from by omega,
        show ¬ (2 * D + 2 * n + j.val < D + n) from by omega,
        show ¬ (2 * D + 2 * n + j.val < 2 * D + n) from by omega,
        show ¬ (2 * D + 2 * n + j.val < 2 * D + 2 * n) from by omega]
  right_inv p := by
    dsimp only
    split_ifs <;> ext <;> dsimp <;> omega

lemma hammingDist_eq_sum_chunks {n D : ℕ} (x y : Fin (blockLen n D) → ZMod 2) :
    hammingDist x y =
      hammingDist (chunkS1 x) (chunkS1 y) + hammingDist (chunkC1 x) (chunkC1 y) +
        hammingDist (chunkS2 x) (chunkS2 y) + hammingDist (chunkC2 x) (chunkC2 y) +
        hammingDist (chunkS3 x) (chunkS3 y) := by
  have hx : x ∘ chunkSumEquiv n D =
      Sum.elim (chunkS1 x) (Sum.elim (chunkC1 x)
        (Sum.elim (chunkS2 x) (Sum.elim (chunkC2 x) (chunkS3 x)))) := by
    ext s
    rcases s with j | j | j | j | j <;> rfl
  have hy : y ∘ chunkSumEquiv n D =
      Sum.elim (chunkS1 y) (Sum.elim (chunkC1 y)
        (Sum.elim (chunkS2 y) (Sum.elim (chunkC2 y) (chunkS3 y)))) := by
    ext s
    rcases s with j | j | j | j | j <;> rfl
  rw [← Equiv.hammingDist_comp (chunkSumEquiv n D) x y, hx, hy]
  simp only [TauCeti.hammingDist_sumElim]
  ring

/-! ### Intermediate Code `W` (`def:calw`) -/

/-- Parity bit `0` if `i` is even, `1` if `i` is odd. -/
def parityBit (i : ℕ) : ZMod 2 :=
  if i % 2 = 0 then 0 else 1

lemma parityBit_def (i : ℕ) : parityBit i = if i % 2 = 0 then 0 else 1 := (rfl)

lemma parityBit_succ_ne (i : ℕ) : parityBit i ≠ parityBit (i + 1) := by
  rw [parityBit_def, parityBit_def, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

/-- Intermediate codeword `b^D ∘ c ∘ b^D ∘ c ∘ b^D` (`def:calw`). -/
def encW (n D : ℕ) (b : ZMod 2) (c : Fin n → ZMod 2) : Fin (blockLen n D) → ZMod 2 :=
  assemble5Chunks (Function.const _ b) c (Function.const _ b) c (Function.const _ b)

lemma encW_def (n D : ℕ) (b : ZMod 2) (c : Fin n → ZMod 2) :
    encW n D b c =
      assemble5Chunks (Function.const _ b) c (Function.const _ b) c (Function.const _ b) := (rfl)

@[simp]
lemma chunkS1_encW (n D : ℕ) (b : ZMod 2) (c : Fin n → ZMod 2) :
    chunkS1 (encW n D b c) = Function.const _ b := by
  rw [encW_def, chunkS1_assemble5Chunks]

@[simp]
lemma chunkC1_encW (n D : ℕ) (b : ZMod 2) (c : Fin n → ZMod 2) :
    chunkC1 (encW n D b c) = c := by
  rw [encW_def, chunkC1_assemble5Chunks]

@[simp]
lemma chunkS2_encW (n D : ℕ) (b : ZMod 2) (c : Fin n → ZMod 2) :
    chunkS2 (encW n D b c) = Function.const _ b := by
  rw [encW_def, chunkS2_assemble5Chunks]

@[simp]
lemma chunkC2_encW (n D : ℕ) (b : ZMod 2) (c : Fin n → ZMod 2) :
    chunkC2 (encW n D b c) = c := by
  rw [encW_def, chunkC2_assemble5Chunks]

@[simp]
lemma chunkS3_encW (n D : ℕ) (b : ZMod 2) (c : Fin n → ZMod 2) :
    chunkS3 (encW n D b c) = Function.const _ b := by
  rw [encW_def, chunkS3_assemble5Chunks]

lemma hammingDist_encW_of_ne {n D : ℕ} {b₁ b₂ : ZMod 2} (hb : b₁ ≠ b₂)
    (c₁ c₂ : Fin n → ZMod 2) :
    hammingDist (encW n D b₁ c₁) (encW n D b₂ c₂) = 2 * hammingDist c₁ c₂ + 3 * D := by
  rw [hammingDist_eq_sum_chunks]
  simp only [chunkS1_encW, chunkC1_encW, chunkS2_encW, chunkC2_encW, chunkS3_encW]
  have hconst : hammingDist (Function.const (Fin D) b₁) (Function.const (Fin D) b₂) = D := by
    rw [TauCeti.hammingDist_eq_hammingNorm_sub]
    have hsub : Function.const (Fin D) b₁ - Function.const (Fin D) b₂ =
        Function.const (Fin D) (b₁ - b₂) := rfl
    rw [hsub, TauCeti.hammingNorm_const,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (sub_ne_zero.mpr hb)), Fintype.card_fin]
  rw [hconst]
  ring

/-- `i`-th codeword `w_i` of the intermediate code `W` (`def:calw`), returning `0` off
`i < 2 ^ k`. -/
def wWord {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (i : ℕ) :
    Fin (blockLen n D) → ZMod 2 :=
  if h : i < 2 ^ k then encW n D (parityBit i) (grayCodeword A ⟨i, h⟩) else 0

lemma wWord_def {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    {i : ℕ} (hi : i < 2 ^ k) :
    wWord D A i = encW n D (parityBit i) (grayCodeword A ⟨i, hi⟩) := by
  simp [wWord, hi]

@[simp]
lemma chunkS1_wWord {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    {i : ℕ} (hi : i < 2 ^ k) :
    chunkS1 (wWord D A i) = Function.const _ (parityBit i) := by
  rw [wWord_def D A hi, chunkS1_encW]

@[simp]
lemma chunkC1_wWord {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    {i : ℕ} (hi : i < 2 ^ k) :
    chunkC1 (wWord D A i) = grayCodeword A ⟨i, hi⟩ := by
  rw [wWord_def D A hi, chunkC1_encW]

@[simp]
lemma chunkS2_wWord {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    {i : ℕ} (hi : i < 2 ^ k) :
    chunkS2 (wWord D A i) = Function.const _ (parityBit i) := by
  rw [wWord_def D A hi, chunkS2_encW]

@[simp]
lemma chunkC2_wWord {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    {i : ℕ} (hi : i < 2 ^ k) :
    chunkC2 (wWord D A i) = grayCodeword A ⟨i, hi⟩ := by
  rw [wWord_def D A hi, chunkC2_encW]

@[simp]
lemma chunkS3_wWord {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    {i : ℕ} (hi : i < 2 ^ k) :
    chunkS3 (wWord D A i) = Function.const _ (parityBit i) := by
  rw [wWord_def D A hi, chunkS3_encW]

/-- Exact distance between consecutive intermediate codewords (`eq:diff`, `L377`). -/
lemma hammingDist_wWord_succ {k n ℓ : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (h : ℓ + 1 < 2 ^ k) :
    hammingDist (wWord D A ℓ) (wWord D A (ℓ + 1)) =
      2 * hammingNorm (A.row (brcFlipIndex k ℓ h)) + 3 * D := by
  rw [wWord_def D A (Nat.lt_of_succ_lt h), wWord_def D A h,
    hammingDist_encW_of_ne (parityBit_succ_ne ℓ), grayCodeword_succ A h]
  have hdist : hammingDist (grayCodeword A ⟨ℓ, Nat.lt_of_succ_lt h⟩)
      (grayCodeword A ⟨ℓ, Nat.lt_of_succ_lt h⟩ + A.row (brcFlipIndex k ℓ h)) =
      hammingNorm (A.row (brcFlipIndex k ℓ h)) := by
    rw [TauCeti.hammingDist_eq_hammingNorm_sub', add_sub_cancel_left]
  rw [hdist]

lemma wWord_last_coord_ne_succ {k n D ℓ : ℕ} (hD : 0 < D)
    (A : Matrix (Fin k) (Fin n) (ZMod 2)) (h : ℓ + 1 < 2 ^ k) :
    let last : Fin (blockLen n D) := ⟨blockLen n D - 1, by rw [blockLen_def]; omega⟩
    wWord D A ℓ last ≠ wWord D A (ℓ + 1) last := by
  intro last
  have hs3 : ∀ i (hi : i < 2 ^ k),
      wWord D A i last = chunkS3 (wWord D A i) ⟨D - 1, by omega⟩ := by
    intro i _
    simp only [chunkS3]
    congr 1
    ext
    dsimp [last]
    rw [blockLen_def]
    omega
  rw [hs3 ℓ (Nat.lt_of_succ_lt h), hs3 (ℓ + 1) h,
    chunkS3_wWord D A (Nat.lt_of_succ_lt h), chunkS3_wWord D A h]
  exact parityBit_succ_ne ℓ

/-! ### Sorted Differing Coordinates and Gray Interpolation -/

/-- Sorted list of coordinates in `Fin d` where `u` and `v` differ. -/
def diffPosList {d : ℕ} (u v : Fin d → ZMod 2) : List (Fin d) :=
  (List.finRange d).filter fun p ↦ decide (u p ≠ v p)

lemma diffPosList_def {d : ℕ} (u v : Fin d → ZMod 2) :
    diffPosList u v = (List.finRange d).filter fun p ↦ decide (u p ≠ v p) := (rfl)

lemma mem_diffPosList_iff {d : ℕ} {u v : Fin d → ZMod 2} {p : Fin d} :
    p ∈ diffPosList u v ↔ u p ≠ v p := by
  simp [diffPosList]

lemma pairwise_lt_diffPosList {d : ℕ} (u v : Fin d → ZMod 2) :
    (diffPosList u v).Pairwise (· < ·) := by
  unfold diffPosList
  exact (List.pairwise_lt_finRange d).filter _

lemma nodup_diffPosList {d : ℕ} (u v : Fin d → ZMod 2) : (diffPosList u v).Nodup := by
  unfold diffPosList
  exact (List.nodup_finRange d).filter _

lemma length_diffPosList {d : ℕ} (u v : Fin d → ZMod 2) :
    (diffPosList u v).length = hammingDist u v := by
  unfold diffPosList
  rw [hammingDist_eq_card_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange d).filter _)]
  congr 1
  ext p
  simp

lemma diffPosList_comm {d : ℕ} (u v : Fin d → ZMod 2) :
    diffPosList u v = diffPosList v u := by
  unfold diffPosList
  congr 1
  ext p
  simp [ne_comm]

/-- `t`-step Hamming interpolation from `u` to `v` flipping the first `t` differing
coordinates in `diffPosList u v`. -/
def interpWord {d : ℕ} (u v : Fin d → ZMod 2) (t : ℕ) : Fin d → ZMod 2 :=
  fun p ↦ if p ∈ (diffPosList u v).take t then v p else u p

lemma interpWord_def {d : ℕ} (u v : Fin d → ZMod 2) (t : ℕ) (p : Fin d) :
    interpWord u v t p = if p ∈ (diffPosList u v).take t then v p else u p := (rfl)

@[simp]
lemma interpWord_zero {d : ℕ} (u v : Fin d → ZMod 2) : interpWord u v 0 = u := by
  ext p; simp [interpWord]

lemma interpWord_of_le_length {d : ℕ} (u v : Fin d → ZMod 2) {t : ℕ}
    (ht : hammingDist u v ≤ t) : interpWord u v t = v := by
  ext p
  have htake : (diffPosList u v).take t = diffPosList u v :=
    List.take_of_length_le (by rw [length_diffPosList]; exact ht)
  dsimp [interpWord]
  rw [htake]
  by_cases hp : u p = v p
  · split_ifs <;> simp [hp]
  · simp [mem_diffPosList_iff.mpr hp]

lemma interpWord_apply_getElem_lt {d : ℕ} (u v : Fin d → ZMod 2) {t m : ℕ}
    (hm : m < t) (hlt : m < (diffPosList u v).length) :
    interpWord u v t ((diffPosList u v)[m]'hlt) = v ((diffPosList u v)[m]'hlt) := by
  have hmem : (diffPosList u v)[m]'hlt ∈ (diffPosList u v).take t := by
    rw [List.mem_iff_getElem]
    have ht_min : m < ((diffPosList u v).take t).length := by
      rw [List.length_take]; omega
    exact ⟨m, ht_min, by rw [List.getElem_take]⟩
  simp [interpWord, hmem]

lemma interpWord_apply_getElem_ge {d : ℕ} (u v : Fin d → ZMod 2) {t m : ℕ}
    (hm : t ≤ m) (hlt : m < (diffPosList u v).length) :
    interpWord u v t ((diffPosList u v)[m]'hlt) = u ((diffPosList u v)[m]'hlt) := by
  have hnot : ¬ ((diffPosList u v)[m]'hlt ∈ (diffPosList u v).take t) := by
    rw [List.mem_iff_getElem]
    rintro ⟨j, hj, heq⟩
    rw [List.getElem_take] at heq
    have hlt_j : j < (diffPosList u v).length := by
      rw [List.length_take] at hj; omega
    have hj_lt_t : j < t := by rw [List.length_take] at hj; omega
    have hinj := (nodup_diffPosList u v).getElem_inj_iff.mp heq
    omega
  simp [interpWord, hnot]

/-- Equivalence between `interpWord u v t` (`0 < t ≤ Δ(u, v)`) and the prefix-suffix splice
`pref_{h}(v) ∘ suff_{h+1}(u)` where `h = (diffPosList u v)[t - 1]`. -/
lemma interpWord_eq_pref_suff {d : ℕ} (u v : Fin d → ZMod 2) {t : ℕ}
    (ht0 : 0 < t) (ht : t ≤ hammingDist u v) :
    let h := (diffPosList u v)[t - 1]'(by rw [length_diffPosList]; omega)
    ∀ p : Fin d, interpWord u v t p = if p.val ≤ h.val then v p else u p := by
  intro h p
  by_cases hp : u p = v p
  · dsimp [interpWord]
    split_ifs <;> simp [hp]
  · have hmem : p ∈ diffPosList u v := mem_diffPosList_iff.mpr hp
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hpair := List.pairwise_iff_getElem.mp (pairwise_lt_diffPosList u v)
    by_cases hmt : m < t
    · have hm_le : m ≤ t - 1 := by omega
      have hval_le : ((diffPosList u v)[m]'hm).val ≤ h.val := by
        rcases hm_le.eq_or_lt with rfl | hlt'
        · exact le_rfl
        · have hlt_idx : t - 1 < (diffPosList u v).length := by
            rw [length_diffPosList]; omega
          exact (Fin.lt_def.mp (hpair m (t - 1) hm hlt_idx hlt')).le
      rw [interpWord_apply_getElem_lt u v hmt hm]
      simp only [hval_le, ↓reduceIte]
    · have hlt_m : t - 1 < m := by omega
      have hval_gt : ¬ (((diffPosList u v)[m]'hm).val ≤ h.val) := by
        rw [not_le]
        have hlt_idx : t - 1 < (diffPosList u v).length := by
          rw [length_diffPosList]; omega
        exact Fin.lt_def.mp (hpair (t - 1) m hlt_idx hm hlt_m)
      rw [interpWord_apply_getElem_ge u v (by omega) hm]
      simp only [hval_gt, ↓reduceIte]

/-- Exact Hamming distance between two points along the interpolation path `u → v`. -/
lemma hammingDist_interpWord_interpWord {d : ℕ} (u v : Fin d → ZMod 2)
    {t₁ t₂ : ℕ} (h1 : t₁ ≤ hammingDist u v) (h2 : t₂ ≤ hammingDist u v) :
    hammingDist (interpWord u v t₁) (interpWord u v t₂) = ((t₁ : ℤ) - (t₂ : ℤ)).natAbs := by
  suffices hle : ∀ a b : ℕ, a ≤ b → b ≤ hammingDist u v →
      hammingDist (interpWord u v a) (interpWord u v b) = b - a by
    rcases le_total t₁ t₂ with hab | hba
    · rw [hle t₁ t₂ hab h2, natAbs_sub_eq_of_le hab]
    · rw [hammingDist_comm, hle t₂ t₁ hba h1, natAbs_sub_symm, natAbs_sub_eq_of_le hba]
  intro a b hab hb
  rw [hammingDist_eq_card_filter]
  have hlen : (diffPosList u v).length = hammingDist u v := length_diffPosList u v
  have hcard :
      (Finset.univ.filter fun p : Fin d ↦ interpWord u v a p ≠ interpWord u v b p).card =
        (Finset.Ico a b).card := by
    apply Finset.card_bij (fun p _ ↦ (diffPosList u v).idxOf p)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hup : u p ≠ v p := by
        intro heq
        apply hp
        dsimp [interpWord]
        split_ifs <;> simp [heq]
      have hmem : p ∈ diffPosList u v := mem_diffPosList_iff.mpr hup
      have hidx_lt : (diffPosList u v).idxOf p < (diffPosList u v).length :=
        List.idxOf_lt_length_of_mem hmem
      have hp_eq : (diffPosList u v)[(diffPosList u v).idxOf p]'hidx_lt = p :=
        List.getElem_idxOf hidx_lt
      simp only [Finset.mem_Ico]
      by_cases ha_le : (diffPosList u v).idxOf p < a
      · have h1 := interpWord_apply_getElem_lt u v ha_le hidx_lt
        have h2 := interpWord_apply_getElem_lt u v (lt_of_lt_of_le ha_le hab) hidx_lt
        rw [hp_eq] at h1 h2
        exact absurd (h1.trans h2.symm) hp
      · by_cases hb_lt : (diffPosList u v).idxOf p < b
        · exact ⟨by omega, hb_lt⟩
        · have h1 := interpWord_apply_getElem_ge u v (t := a) (by omega) hidx_lt
          have h2 := interpWord_apply_getElem_ge u v (t := b) (by omega) hidx_lt
          rw [hp_eq] at h1 h2
          exact absurd (h1.trans h2.symm) hp
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hup₁ : u p₁ ≠ v p₁ := fun e ↦ hp₁ (by dsimp [interpWord]; split_ifs <;> simp [e])
      have hup₂ : u p₂ ≠ v p₂ := fun e ↦ hp₂ (by dsimp [interpWord]; split_ifs <;> simp [e])
      have h1_lt : (diffPosList u v).idxOf p₁ < (diffPosList u v).length :=
        List.idxOf_lt_length_of_mem (mem_diffPosList_iff.mpr hup₁)
      have h2_lt : (diffPosList u v).idxOf p₂ < (diffPosList u v).length :=
        List.idxOf_lt_length_of_mem (mem_diffPosList_iff.mpr hup₂)
      have gp₁ := List.getElem_idxOf h1_lt
      have gp₂ := List.getElem_idxOf h2_lt
      rw [← gp₁, ← gp₂]
      congr 1
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      have hm_len : m < (diffPosList u v).length := by rw [hlen]; omega
      refine ⟨(diffPosList u v)[m]'hm_len, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [interpWord_apply_getElem_ge u v hm.1 hm_len,
          interpWord_apply_getElem_lt u v hm.2 hm_len]
        exact mem_diffPosList_iff.mp (List.getElem_mem hm_len)
      · exact (nodup_diffPosList u v).idxOf_getElem m hm_len
  rw [hcard, Nat.card_Ico]

lemma hammingDist_interpWord_left {d : ℕ} (u v : Fin d → ZMod 2) {t : ℕ}
    (ht : t ≤ hammingDist u v) :
    hammingDist u (interpWord u v t) = t := by
  simpa using hammingDist_interpWord_interpWord u v (Nat.zero_le _) ht

end Papers.arxiv_2401_15291
