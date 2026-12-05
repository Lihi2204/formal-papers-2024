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

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Combinatorics.Words.GrayCode
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Hamming

/-!
# Binary Reflected Code, Linear Code Ordering, and Fast Prefix Offset Computation

Formalizes the Binary Reflected Code (`brc`), its bijection with `Fin k → ZMod 2`,
the exact single-coordinate flip index `brcFlipIndex` and flip-count identity, the Gray-ordered
enumeration `grayCodeword` of a binary linear code (`def:order-c`), and the repaired `compute-r`
offset sum (`alg:compr`).

## Main declarations

- `Papers.arxiv_2401_15291.brc`: `k`-bit Binary Reflected Code `Fin (2 ^ k) → Fin k → ZMod 2`
  indexed with bit `0` as the least significant bit.
- `Papers.arxiv_2401_15291.brcEquiv`: equivalence `Fin (2 ^ k) ≃ (Fin k → ZMod 2)`.
- `Papers.arxiv_2401_15291.brcFlipIndex`: unique coordinate where `brc k ℓ` and `brc k (ℓ + 1)`
  differ, with exact flip count `(i + 2 ^ z) / 2 ^ (z + 1)` over `ℓ < i`.
- `Papers.arxiv_2401_15291.grayCodeword`: Gray-ordered codeword `c_i = brc k i ᵥ* A`, with
  step recurrence `c_{ℓ + 1} = c_ℓ + A.row z_ℓ` and bijection onto `C`.
- `Papers.arxiv_2401_15291.computeR`: repaired prefix offset computation
  `3 * i * D + ∑ z, 2 * ((i + 2 ^ z) / 2 ^ (z + 1)) * ‖A.row z‖`.

## Source correspondence

Corresponds to `arxiv_version.tex` (`arXiv:2401.15291v1`):
- Preliminaries (`L107–L108`): `codeMinDist` (`Set.hammingMinDist`).
- `\label{def:BRC}` (`L117–L127`): `brc`, `brcEquiv`, `brc_one_zero`, `brc_one_one`, `brc_succ_lt`,
  `brc_succ_ge`.
- `\label{def:order-c}` and Lemma (`L159–L178`): `brcFlipIndex`, `grayCodeword`,
  `grayCodeword_zero`, `grayCodeword_succ`, `grayCodeword_bij`.
- `\label{alg:compr}` (`L359–L371`): `computeR`, `computeR_eq_sum`.

## Formalization Notes

- In `def:BRC` (`L124`), the recursive formula writes `1 ∘ \overline{R}_{k-1}(2^k - i)`; the
  reflection without bitwise complement at `2^k - 1 - i` is used to preserve the Gray property.
- In `def:order-c` (`L163`), `c_i = c_{i-1} + a_{z_i}` is indexed as `c_{ℓ+1} = c_ℓ + a_{z_ℓ}`.
- In `alg:compr` (`L365`), `3 * D` inside the `z`-loop and `⌊max(i - 2^z, 0) / 2^{z+1}⌋` are
  repaired to `3 * i * D` outside the loop and `⌊(i + 2^z) / 2^{z+1}⌋`.
-/

public section

namespace Papers.arxiv_2401_15291

open PaperLib

/-! ### Bit Conversions and Code Minimum Distance -/

/-- Equivalence between `Bool` and `ZMod 2` (`false ↔ 0`, `true ↔ 1`). -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> rfl

@[simp]
lemma boolEquivZMod2_false : boolEquivZMod2 false = 0 := (rfl)

@[simp]
lemma boolEquivZMod2_true : boolEquivZMod2 true = 1 := (rfl)

@[simp]
lemma boolEquivZMod2_symm_zero : boolEquivZMod2.symm 0 = false := (rfl)

@[simp]
lemma boolEquivZMod2_symm_one : boolEquivZMod2.symm 1 = true := (rfl)

/-- Minimum Hamming distance `D(C)` of a binary linear code `C ⊆ 𝔽_2^n`. -/
noncomputable def codeMinDist {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin n)) : ℕ :=
  Set.hammingMinDist (C : Set (Fin n → ZMod 2))

lemma codeMinDist_def {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    codeMinDist C = Set.hammingMinDist (C : Set (Fin n → ZMod 2)) := (rfl)

/-- Any nontrivial binary linear code has strictly positive minimum distance. -/
lemma codeMinDist_pos {n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C ≠ ⊥) :
    0 < codeMinDist C := by
  rw [codeMinDist_def, Set.hammingMinDist_pos_iff]
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : C)
  exact ⟨0, C.zero_mem, x, hx, fun h ↦ hx0 (Subtype.ext h.symm)⟩

/-- Minimum distance of a code of length `n` is at most `n`. -/
lemma codeMinDist_le {n : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    codeMinDist C ≤ n := by
  simpa [codeMinDist_def, Fintype.card_fin] using
    (Set.hammingMinDist_le_card (C := (C : Set (Fin n → ZMod 2))))

/-- If `C` has a generator matrix `A : Matrix (Fin k) (Fin n) (ZMod 2)` with linearly
independent rows and `1 ≤ k`, then `C ≠ ⊥` and hence `0 < codeMinDist C`. -/
lemma codeMinDist_pos_of_isGeneratorMatrix {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) : 0 < codeMinDist C := by
  apply codeMinDist_pos
  have hrow : A.row ⟨0, hk⟩ ∈ C := by
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C A).mp hG]
    exact Matrix.row_mem_generatedBy A ⟨0, hk⟩
  intro hbot
  rw [hbot, Submodule.mem_bot] at hrow
  exact hli.ne_zero ⟨0, hk⟩ hrow

/-! ### Binary Reflected Code via `List.brgc` -/

private lemma brgc_getElem_length {k i : ℕ} (hi : i < 2 ^ k) :
    ((List.brgc k)[i]'(by rw [List.length_brgc]; exact hi)).length = k := by
  have hmem : (List.brgc k)[i]'(by rw [List.length_brgc]; exact hi) ∈ List.brgc k :=
    List.getElem_mem (by rw [List.length_brgc]; exact hi)
  exact List.length_mem_brgc hmem

private lemma brgc_getElem_lt {k i : ℕ} (hi : i < 2 ^ k) :
    have hi' : i < 2 ^ (k + 1) := by rw [pow_succ]; omega
    (List.brgc (k + 1))[i]'(by rw [List.length_brgc]; exact hi') =
      false :: (List.brgc k)[i]'(by rw [List.length_brgc]; exact hi) := by
  simp only [List.brgc_succ]
  rw [List.getElem_append_left (by simp [hi]), List.getElem_map]

private lemma brgc_getElem_ge {k i : ℕ} (hi : 2 ^ k ≤ i) (hi' : i < 2 ^ (k + 1)) :
    have hsub : 2 ^ (k + 1) - 1 - i < 2 ^ k := by rw [pow_succ] at hi' ⊢; omega
    (List.brgc (k + 1))[i]'(by rw [List.length_brgc]; exact hi') =
      true :: (List.brgc k)[2 ^ (k + 1) - 1 - i]'(by rw [List.length_brgc]; exact hsub) := by
  have hi_ge : ((List.brgc k).map (false :: ·)).length ≤ i := by simpa using hi
  simp only [List.brgc_succ]
  rw [List.getElem_append_right hi_ge, List.getElem_map, List.getElem_reverse]
  simp only [List.length_map, List.length_brgc]
  congr 2
  rw [pow_succ] at hi' ⊢
  omega

/-- Binary Reflected Code `brc k i : Fin k → ZMod 2`, indexed LSB-first so coordinate `0`
is the least significant bit and coordinate `k - 1` is the most significant bit. -/
def brc (k : ℕ) (i : Fin (2 ^ k)) : Fin k → ZMod 2 :=
  fun z ↦
    boolEquivZMod2 (((List.brgc k).get ⟨i.val, by rw [List.length_brgc]; exact i.isLt⟩).get
      ⟨k - 1 - z.val, by rw [List.get_eq_getElem, brgc_getElem_length i.isLt]; omega⟩)

lemma brc_def (k : ℕ) (i : Fin (2 ^ k)) (z : Fin k) :
    brc k i z =
      boolEquivZMod2
        (((List.brgc k)[i.val]'(by rw [List.length_brgc]; exact i.isLt))[
          k - 1 - z.val]'(by rw [brgc_getElem_length i.isLt]; omega)) := (rfl)

@[simp]
lemma brc_zero_dim (i : Fin (2 ^ 0)) : brc 0 i = fun z ↦ z.elim0 := by
  ext z; exact z.elim0

@[simp]
lemma brc_one_zero : brc 1 0 0 = 0 := by
  simp [brc_def]

@[simp]
lemma brc_one_one : brc 1 1 0 = 1 := by
  simp [brc_def]

/-- At `0`, every coordinate of `brc k 0` is `0`. -/
@[simp]
lemma brc_zero (k : ℕ) : brc k 0 = 0 := by
  ext z
  rw [brc_def]
  have hhead : (List.brgc k).head? = some (List.replicate k false) := List.brgc_head? k
  obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hhead
  simp [htl]

/-- Recursive specification of `brc (k + 1)` on the lower half `i < 2 ^ k`. -/
lemma brc_succ_lt {k i : ℕ} (hi : i < 2 ^ k) :
    brc (k + 1) ⟨i, by rw [pow_succ]; omega⟩ =
      Fin.snoc (brc k ⟨i, hi⟩) 0 := by
  ext z
  rcases Fin.eq_castSucc_or_eq_last z with ⟨r, rfl⟩ | rfl
  · rw [Fin.snoc_castSucc, brc_def, brc_def]
    simp only [Fin.val_castSucc]
    have hget := brgc_getElem_lt hi
    have hidx : k + 1 - 1 - r.val = (k - 1 - r.val) + 1 := by omega
    simp only [hget, hidx, List.getElem_cons_succ]
  · rw [Fin.snoc_last, brc_def]
    have hget := brgc_getElem_lt hi
    have hidx : k + 1 - 1 - (Fin.last k).val = 0 := by simp
    simp only [hget, hidx, List.getElem_cons_zero, boolEquivZMod2_false]

/-- Recursive specification of `brc (k + 1)` on the upper half `2 ^ k ≤ i < 2 ^ (k + 1)`. -/
lemma brc_succ_ge {k i : ℕ} (hi : 2 ^ k ≤ i) (hi' : i < 2 ^ (k + 1)) :
    brc (k + 1) ⟨i, hi'⟩ =
      Fin.snoc (brc k ⟨2 ^ (k + 1) - 1 - i, by rw [pow_succ] at hi' ⊢; omega⟩) 1 := by
  ext z
  rcases Fin.eq_castSucc_or_eq_last z with ⟨r, rfl⟩ | rfl
  · rw [Fin.snoc_castSucc, brc_def, brc_def]
    simp only [Fin.val_castSucc]
    have hget := brgc_getElem_ge hi hi'
    have hidx : k + 1 - 1 - r.val = (k - 1 - r.val) + 1 := by omega
    simp only [hget, hidx, List.getElem_cons_succ]
  · rw [Fin.snoc_last, brc_def]
    have hget := brgc_getElem_ge hi hi'
    have hidx : k + 1 - 1 - (Fin.last k).val = 0 := by simp
    simp only [hget, hidx, List.getElem_cons_zero, boolEquivZMod2_true]

/-- Injectivity of `brc k`. -/
lemma brc_injective (k : ℕ) : Function.Injective (brc k) := by
  intro i j hij
  have heq : (List.brgc k)[i.val]'(by rw [List.length_brgc]; exact i.isLt) =
      (List.brgc k)[j.val]'(by rw [List.length_brgc]; exact j.isLt) := by
    apply List.ext_getElem
    · rw [brgc_getElem_length i.isLt, brgc_getElem_length j.isLt]
    · intro p hp1 hp2
      have hpk : p < k := by rw [brgc_getElem_length i.isLt] at hp1; exact hp1
      let z : Fin k := ⟨k - 1 - p, by omega⟩
      have hz := congrFun hij z
      rw [brc_def, brc_def] at hz
      have hz_eq : k - 1 - z.val = p := by dsimp [z]; omega
      simp only [hz_eq] at hz
      exact boolEquivZMod2.injective hz
  have hinj := List.nodup_iff_injective_getElem.mp (List.brgc_nodup k)
  have hval : (⟨i.val, by rw [List.length_brgc]; exact i.isLt⟩ : Fin (List.brgc k).length) =
      ⟨j.val, by rw [List.length_brgc]; exact j.isLt⟩ := hinj heq
  exact Fin.ext (Fin.mk.inj hval)

/-- Bijection `Fin (2 ^ k) ≃ (Fin k → ZMod 2)` induced by `brc k`. -/
noncomputable def brcEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
  Equiv.ofBijective (brc k)
    ((Fintype.bijective_iff_injective_and_card (brc k)).mpr
      ⟨brc_injective k, by simp⟩)

@[simp]
lemma brcEquiv_apply (k : ℕ) (i : Fin (2 ^ k)) : brcEquiv k i = brc k i := by
  simp [brcEquiv]

@[simp]
lemma brc_brcEquiv_symm (k : ℕ) (v : Fin k → ZMod 2) : brc k ((brcEquiv k).symm v) = v :=
  (brcEquiv k).apply_symm_apply v

@[simp]
lemma brcEquiv_symm_brc (k : ℕ) (i : Fin (2 ^ k)) : (brcEquiv k).symm (brc k i) = i :=
  (brcEquiv k).symm_apply_apply i

/-! ### Exact Flip Index and Prefix Flip Counts -/

/-- Unique coordinate `z_ℓ : Fin k` at which `brc k ⟨ℓ, _⟩` and `brc k ⟨ℓ + 1, _⟩` differ,
for `ℓ + 1 < 2 ^ k`. -/
def brcFlipIndex : (k ℓ : ℕ) → ℓ + 1 < 2 ^ k → Fin k
  | 0, _, h => absurd h (by simp)
  | k + 1, ℓ, h =>
    if h1 : ℓ + 1 < 2 ^ k then
      (brcFlipIndex k ℓ h1).castSucc
    else if h2 : ℓ + 1 = 2 ^ k then
      Fin.last k
    else
      have hm : (2 ^ (k + 1) - 2 - ℓ) + 1 < 2 ^ k := by
        rw [pow_succ] at h
        have hlt : 2 ^ k < ℓ + 1 := by omega
        omega
      (brcFlipIndex k (2 ^ (k + 1) - 2 - ℓ) hm).castSucc

lemma brcFlipIndex_succ_lt {k ℓ : ℕ} (h1 : ℓ + 1 < 2 ^ k)
    (h : ℓ + 1 < 2 ^ (k + 1)) :
    brcFlipIndex (k + 1) ℓ h = (brcFlipIndex k ℓ h1).castSucc := by
  rw [brcFlipIndex]
  split_ifs
  rfl

lemma brcFlipIndex_succ_mid {k : ℕ} (h : (2 ^ k - 1) + 1 < 2 ^ (k + 1)) :
    brcFlipIndex (k + 1) (2 ^ k - 1) h = Fin.last k := by
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [brcFlipIndex]
  split_ifs
  · omega
  · rfl
  · omega

lemma brcFlipIndex_succ_ge {k ℓ : ℕ} (hge : 2 ^ k ≤ ℓ) (h : ℓ + 1 < 2 ^ (k + 1)) :
    have hm : (2 ^ (k + 1) - 2 - ℓ) + 1 < 2 ^ k := by
      rw [pow_succ] at h ⊢; omega
    brcFlipIndex (k + 1) ℓ h =
      (brcFlipIndex k (2 ^ (k + 1) - 2 - ℓ) hm).castSucc := by
  rw [brcFlipIndex]
  split_ifs
  · omega
  · omega
  · rfl

/-- `brc k ⟨ℓ, _⟩` and `brc k ⟨ℓ + 1, _⟩` differ at coordinate `z` if and only if
`z = brcFlipIndex k ℓ h`. -/
lemma brc_succ_ne_iff_eq_brcFlipIndex :
    ∀ {k ℓ : ℕ} (h : ℓ + 1 < 2 ^ k) (z : Fin k),
      brc k ⟨ℓ, Nat.lt_of_succ_lt h⟩ z ≠ brc k ⟨ℓ + 1, h⟩ z ↔ z = brcFlipIndex k ℓ h
  | 0, _, h, _ => absurd h (by simp)
  | k + 1, ℓ, h, z => by
    by_cases h1 : ℓ + 1 < 2 ^ k
    · have h0 : ℓ < 2 ^ k := Nat.lt_of_succ_lt h1
      rw [brc_succ_lt h0, brc_succ_lt h1, brcFlipIndex_succ_lt h1 h]
      rcases Fin.eq_castSucc_or_eq_last z with ⟨r, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
        exact brc_succ_ne_iff_eq_brcFlipIndex h1 r
      · simp [(Fin.castSucc_ne_last _).symm]
    · by_cases heq : ℓ + 1 = 2 ^ k
      · have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h0 : ℓ < 2 ^ k := by omega
        have hge : 2 ^ k ≤ ℓ + 1 := by omega
        have hℓ_eq : ℓ = 2 ^ k - 1 := by omega
        subst hℓ_eq
        rw [brc_succ_lt h0, brc_succ_ge hge h, brcFlipIndex_succ_mid h]
        have hmid : 2 ^ (k + 1) - 1 - (2 ^ k - 1 + 1) = 2 ^ k - 1 := by
          rw [pow_succ]; omega
        have hfin : (⟨2 ^ (k + 1) - 1 - (2 ^ k - 1 + 1),
            by rw [pow_succ] at h ⊢; omega⟩ : Fin (2 ^ k)) = ⟨2 ^ k - 1, h0⟩ :=
          Fin.ext hmid
        rw [hfin]
        rcases Fin.eq_castSucc_or_eq_last z with ⟨r, rfl⟩ | rfl
        · simp [Fin.castSucc_ne_last]
        · simp
      · have hge0 : 2 ^ k ≤ ℓ := by omega
        have hge1 : 2 ^ k ≤ ℓ + 1 := by omega
        let m := 2 ^ (k + 1) - 2 - ℓ
        have hm : m + 1 < 2 ^ k := by
          change (2 ^ (k + 1) - 2 - ℓ) + 1 < 2 ^ k
          rw [pow_succ] at h
          omega
        have hℓ_sub : 2 ^ (k + 1) - 1 - ℓ = m + 1 := by
          dsimp [m]; rw [pow_succ] at h; omega
        have hℓ1_sub : 2 ^ (k + 1) - 1 - (ℓ + 1) = m := by
          dsimp [m]; rw [pow_succ] at h; omega
        rw [brc_succ_ge hge0 (Nat.lt_of_succ_lt h), brc_succ_ge hge1 h,
          brcFlipIndex_succ_ge hge0 h]
        have hfa : (⟨2 ^ (k + 1) - 1 - ℓ, by rw [pow_succ] at h ⊢; omega⟩ : Fin (2 ^ k)) =
            ⟨m + 1, hm⟩ := Fin.ext hℓ_sub
        have hfb : (⟨2 ^ (k + 1) - 1 - (ℓ + 1), by rw [pow_succ] at h ⊢; omega⟩ : Fin (2 ^ k)) =
            ⟨m, Nat.lt_of_succ_lt hm⟩ := Fin.ext hℓ1_sub
        rw [hfa, hfb]
        rcases Fin.eq_castSucc_or_eq_last z with ⟨r, rfl⟩ | rfl
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          rw [ne_comm]
          exact brc_succ_ne_iff_eq_brcFlipIndex hm r
        · simp [(Fin.castSucc_ne_last _).symm]

/-- Over `ZMod 2`, adding the indicator vector `Pi.single (brcFlipIndex k ℓ h) 1` advances
`brc k ℓ` to `brc k (ℓ + 1)`. -/
lemma brc_succ_eq_add_single {k ℓ : ℕ} (h : ℓ + 1 < 2 ^ k) :
    brc k ⟨ℓ + 1, h⟩ =
      brc k ⟨ℓ, Nat.lt_of_succ_lt h⟩ + Pi.single (brcFlipIndex k ℓ h) (1 : ZMod 2) := by
  ext z
  by_cases hz : z = brcFlipIndex k ℓ h
  · subst hz
    have hne := (brc_succ_ne_iff_eq_brcFlipIndex h (brcFlipIndex k ℓ h)).mpr rfl
    simp only [Pi.add_apply, Pi.single_eq_same]
    have htwo : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
      fin_cases x
      · left; rfl
      · right; rfl
    rcases htwo (brc k ⟨ℓ, Nat.lt_of_succ_lt h⟩ (brcFlipIndex k ℓ h)) with ha | ha <;>
      rcases htwo (brc k ⟨ℓ + 1, h⟩ (brcFlipIndex k ℓ h)) with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb]; decide
    · rw [ha, hb]; decide
    · exact absurd (ha.trans hb.symm) hne
  · have heq : brc k ⟨ℓ, Nat.lt_of_succ_lt h⟩ z = brc k ⟨ℓ + 1, h⟩ z := by
      by_contra hne
      exact hz ((brc_succ_ne_iff_eq_brcFlipIndex h z).mp hne)
    simp [Pi.add_apply, Pi.single_eq_of_ne hz, heq]

private lemma card_filter_flip_lt_pow_div {k z : ℕ} (hz : z < k) :
    (2 ^ k - 1 + 2 ^ z) / 2 ^ (z + 1) = 2 ^ (k - z - 1) := by
  have hk_eq : k = (k - z - 1) + (z + 1) := by omega
  have h2k : 2 ^ k = 2 ^ (k - z - 1) * 2 ^ (z + 1) := by
    conv_lhs => rw [hk_eq, pow_add]
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2z_pos : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  have h2z1 : 2 ^ (z + 1) = 2 * 2 ^ z := by rw [pow_succ]; ring
  have hnum : 2 ^ k - 1 + 2 ^ z = (2 ^ z - 1) + 2 ^ (k - z - 1) * 2 ^ (z + 1) := by omega
  rw [hnum, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]

private lemma div_pow_complement {k z i : ℕ} (hz : z < k) (hi : i < 2 ^ (k + 1)) :
    (2 ^ (k + 1) - 1 - i + 2 ^ z) / 2 ^ (z + 1) =
      2 ^ (k - z) - (i + 2 ^ z) / 2 ^ (z + 1) := by
  set q := 2 ^ (z + 1)
  have hq_pos : 0 < q := by positivity
  have hk_eq : k + 1 = (k - z) + (z + 1) := by omega
  have hpow : 2 ^ (k + 1) = 2 ^ (k - z) * q := by
    dsimp [q]; conv_lhs => rw [hk_eq, pow_add]
  have h2z_lt : 2 ^ z < q := by dsimp [q]; rw [pow_succ]; omega
  set a := i + 2 ^ z
  have ha_lt : a < 2 ^ (k - z) * q + q := by
    calc
      a = i + 2 ^ z := rfl
      _ < 2 ^ (k + 1) + q := Nat.add_lt_add hi h2z_lt
      _ = 2 ^ (k - z) * q + q := by rw [hpow]
  have hdiv_lt : a / q ≤ 2 ^ (k - z) := by
    rw [Nat.div_le_iff_le_mul_add_pred hq_pos, mul_comm q, ← Nat.add_sub_assoc hq_pos]
    exact Nat.le_sub_one_of_lt ha_lt
  set d := a / q
  set m := a % q
  have ha_mod : a = d * q + m := by dsimp [d, m]; rw [mul_comm]; exact (Nat.div_add_mod a q).symm
  have hrem_lt : m < q := Nat.mod_lt a hq_pos
  have hdecomp :
      2 ^ (k + 1) - 1 - i + 2 ^ z =
        (q - 1 - m) + (2 ^ (k - z) - d) * q := by
    have hmul : 2 ^ (k - z) * q = (2 ^ (k - z) - d) * q + d * q := by
      rw [← add_mul, Nat.sub_add_cancel hdiv_lt]
    have hsum_nat :
        (q - 1 - m) + (2 ^ (k - z) - d) * q + a = 2 ^ (k - z) * q + q - 1 := by
      have h1 : q - 1 - m + m = q - 1 := by omega
      calc
        (q - 1 - m) + (2 ^ (k - z) - d) * q + a
            = (q - 1 - m) + (2 ^ (k - z) - d) * q + (d * q + m) := by rw [ha_mod]
        _ = ((q - 1 - m) + m) + ((2 ^ (k - z) - d) * q + d * q) := by ring
        _ = (q - 1) + 2 ^ (k - z) * q := by rw [h1, ← hmul]
        _ = 2 ^ (k - z) * q + q - 1 := by omega
    have hleft_nat : 2 ^ (k + 1) - 1 - i + 2 ^ z + a = 2 ^ (k - z) * q + q - 1 := by
      have h1i : 1 + i ≤ 2 ^ (k + 1) := by omega
      rw [← hpow]
      dsimp [a]
      omega
    exact Nat.add_right_cancel (hleft_nat.trans hsum_nat.symm)
  rw [hdecomp, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt (by omega), zero_add]

/-- Exact flip-count formula: for any `i < 2 ^ k` and coordinate `z : Fin k`, the number of steps
`ℓ ∈ {0, ..., i - 1}` where bit `z` flips equals `⌊(i + 2 ^ z.val) / 2 ^ (z.val + 1)⌋`. -/
lemma card_filter_brcFlipIndex_eq :
    ∀ {k i : ℕ}, i < 2 ^ k → ∀ (z : Fin k),
      ((Finset.range i).filter fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ k, brcFlipIndex k ℓ h = z).card =
        (i + 2 ^ z.val) / 2 ^ (z.val + 1)
  | 0, _, _, z => z.elim0
  | k + 1, i, hi, z => by
    rcases Fin.eq_castSucc_or_eq_last z with ⟨r, rfl⟩ | rfl
    · have hrk : r.val < k := r.isLt
      by_cases hi1 : i ≤ 2 ^ k - 1
      · have hi_lt : i < 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
        have heq_set :
            (Finset.range i).filter (fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ (k + 1),
              brcFlipIndex (k + 1) ℓ h = r.castSucc) =
            (Finset.range i).filter (fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ k,
              brcFlipIndex k ℓ h = r) := by
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_range]
          refine and_congr_right fun hℓ ↦ ?_
          have hℓ1 : ℓ + 1 < 2 ^ k := by omega
          constructor
          · rintro ⟨h, hb⟩
            rw [brcFlipIndex_succ_lt hℓ1 h, Fin.castSucc_inj] at hb
            exact ⟨hℓ1, hb⟩
          · rintro ⟨h, hb⟩
            have h' : ℓ + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
            exact ⟨h', by rw [brcFlipIndex_succ_lt h h', Fin.castSucc_inj]; exact hb⟩
        rw [heq_set]
        exact card_filter_brcFlipIndex_eq hi_lt r
      · have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hi_ge : 2 ^ k ≤ i := by omega
        let j := 2 ^ (k + 1) - 1 - i
        have hj_lt : j < 2 ^ k := by dsimp [j]; rw [pow_succ] at hi ⊢; omega
        have hpart :
            Finset.range i =
              Finset.range (2 ^ k - 1) ∪ ({2 ^ k - 1} ∪ Finset.Ico (2 ^ k) i) := by
          ext ℓ
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
          omega
        have hdisj1 : Disjoint (Finset.range (2 ^ k - 1)) ({2 ^ k - 1} ∪ Finset.Ico (2 ^ k) i) := by
          rw [Finset.disjoint_left]
          intro x hx hmem
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_Ico] at hx hmem
          omega
        have hdisj2 : Disjoint ({2 ^ k - 1} : Finset ℕ) (Finset.Ico (2 ^ k) i) := by
          rw [Finset.disjoint_left]
          intro x hx hmem
          simp only [Finset.mem_singleton, Finset.mem_Ico] at hx hmem
          omega
        rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        have hmid_zero :
            (({2 ^ k - 1} : Finset ℕ).filter fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ (k + 1),
              brcFlipIndex (k + 1) ℓ h = r.castSucc).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ℓ hℓ
          simp only [Finset.mem_singleton] at hℓ
          subst hℓ
          rintro ⟨h, hb⟩
          rw [brcFlipIndex_succ_mid h] at hb
          exact Fin.castSucc_ne_last r hb.symm
        have hleft_eq :
            ((Finset.range (2 ^ k - 1)).filter fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ (k + 1),
              brcFlipIndex (k + 1) ℓ h = r.castSucc).card =
            2 ^ (k - r.val - 1) := by
          have hs :
              (Finset.range (2 ^ k - 1)).filter (fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ (k + 1),
                brcFlipIndex (k + 1) ℓ h = r.castSucc) =
              (Finset.range (2 ^ k - 1)).filter (fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ k,
                brcFlipIndex k ℓ h = r) := by
            ext ℓ
            simp only [Finset.mem_filter, Finset.mem_range]
            refine and_congr_right fun hℓ ↦ ?_
            have hℓ1 : ℓ + 1 < 2 ^ k := by omega
            constructor
            · rintro ⟨h, hb⟩
              rw [brcFlipIndex_succ_lt hℓ1 h, Fin.castSucc_inj] at hb
              exact ⟨hℓ1, hb⟩
            · rintro ⟨h, hb⟩
              have h' : ℓ + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
              exact ⟨h', by rw [brcFlipIndex_succ_lt h h', Fin.castSucc_inj]; exact hb⟩
          rw [hs, card_filter_brcFlipIndex_eq (by omega) r,
            card_filter_flip_lt_pow_div hrk]
        have hright_eq :
            ((Finset.Ico (2 ^ k) i).filter fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ (k + 1),
              brcFlipIndex (k + 1) ℓ h = r.castSucc).card =
            2 ^ (k - r.val - 1) - (j + 2 ^ r.val) / 2 ^ (r.val + 1) := by
          let phi : ℕ → ℕ := fun ℓ ↦ 2 ^ (k + 1) - 2 - ℓ
          have hbij :
              ((Finset.Ico (2 ^ k) i).filter fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ (k + 1),
                brcFlipIndex (k + 1) ℓ h = r.castSucc).card =
              ((Finset.Ico j (2 ^ k - 1)).filter fun m ↦ ∃ h : m + 1 < 2 ^ k,
                brcFlipIndex k m h = r).card := by
            apply Finset.card_bij (fun ℓ _ ↦ phi ℓ)
            · intro ℓ hℓ
              simp only [Finset.mem_filter, Finset.mem_Ico] at hℓ ⊢
              rcases hℓ with ⟨⟨hℓ_ge, hℓ_lt⟩, hℓ_succ, hb⟩
              have hm : phi ℓ + 1 < 2 ^ k := by dsimp [phi]; rw [pow_succ] at hi ⊢; omega
              rw [brcFlipIndex_succ_ge hℓ_ge hℓ_succ, Fin.castSucc_inj] at hb
              refine ⟨⟨by dsimp [phi, j]; omega, by dsimp [phi]; rw [pow_succ]; omega⟩, hm, hb⟩
            · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
              simp only [Finset.mem_filter, Finset.mem_Ico] at hℓ₁ hℓ₂
              dsimp [phi] at heq
              rw [pow_succ] at hi
              omega
            · intro m hm
              simp only [Finset.mem_filter, Finset.mem_Ico] at hm
              rcases hm with ⟨⟨hm_ge, hm_lt⟩, hm_succ, hb⟩
              refine ⟨phi m, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_Ico]
                have hge' : 2 ^ k ≤ phi m := by dsimp [phi]; rw [pow_succ]; omega
                have hlt' : phi m < i := by dsimp [phi, j] at hm_ge ⊢; rw [pow_succ] at hi ⊢; omega
                have hs' : phi m + 1 < 2 ^ (k + 1) := by omega
                have hinv : 2 ^ (k + 1) - 2 - phi m = m := by
                  dsimp [phi]; rw [pow_succ]; omega
                refine ⟨⟨hge', hlt'⟩, hs', ?_⟩
                rw [brcFlipIndex_succ_ge hge' hs', Fin.castSucc_inj]
                convert hb using 2
              · dsimp [phi]; rw [pow_succ]; omega
          rw [hbij]
          have hsub_part :
              Finset.range (2 ^ k - 1) = Finset.range j ∪ Finset.Ico j (2 ^ k - 1) := by
            ext m
            simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
            omega
          have hdisj_sub : Disjoint (Finset.range j) (Finset.Ico j (2 ^ k - 1)) := by
            rw [Finset.disjoint_left]
            intro m hm1 hm2
            simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2
            omega
          have hsum_card :
              ((Finset.range j).filter fun m ↦ ∃ h : m + 1 < 2 ^ k, brcFlipIndex k m h = r).card +
                ((Finset.Ico j (2 ^ k - 1)).filter fun m ↦
                  ∃ h : m + 1 < 2 ^ k, brcFlipIndex k m h = r).card =
                ((Finset.range (2 ^ k - 1)).filter fun m ↦
                  ∃ h : m + 1 < 2 ^ k, brcFlipIndex k m h = r).card := by
            rw [hsub_part, Finset.filter_union, Finset.card_union_of_disjoint
              (hdisj_sub.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          rw [card_filter_brcFlipIndex_eq hj_lt r,
            card_filter_brcFlipIndex_eq (by omega) r, card_filter_flip_lt_pow_div hrk] at hsum_card
          omega
        have hcomp := div_pow_complement hrk hi
        have hj_le_pow : (j + 2 ^ r.val) / 2 ^ (r.val + 1) ≤ 2 ^ (k - r.val - 1) := by
          have hsub_ico :
              (Finset.range j).filter (fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ k, brcFlipIndex k ℓ h = r) ⊆
              (Finset.range (2 ^ k - 1)).filter
                (fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ k, brcFlipIndex k ℓ h = r) :=
            Finset.filter_subset_filter _ (Finset.range_mono (by omega))
          have hcard_le := Finset.card_le_card hsub_ico
          rw [card_filter_brcFlipIndex_eq hj_lt r,
            card_filter_brcFlipIndex_eq (by omega) r, card_filter_flip_lt_pow_div hrk] at hcard_le
          exact hcard_le
        have hi_le_pow : (i + 2 ^ r.val) / 2 ^ (r.val + 1) ≤ 2 ^ (k - r.val) := by
          have hk_eq : k + 1 = (k - r.val) + (r.val + 1) := by omega
          have hpow : 2 ^ (k + 1) = 2 ^ (k - r.val) * 2 ^ (r.val + 1) := by
            conv_lhs => rw [hk_eq, pow_add]
          have h2r_lt : 2 ^ r.val < 2 ^ (r.val + 1) := by
            have := Nat.one_le_two_pow (n := r.val)
            rw [pow_succ]; omega
          have hq_pos : 0 < 2 ^ (r.val + 1) := by positivity
          have halt : i + 2 ^ r.val < 2 ^ (k - r.val) * 2 ^ (r.val + 1) + 2 ^ (r.val + 1) := by
            calc
              i + 2 ^ r.val < 2 ^ (k + 1) + 2 ^ (r.val + 1) := Nat.add_lt_add hi h2r_lt
              _ = 2 ^ (k - r.val) * 2 ^ (r.val + 1) + 2 ^ (r.val + 1) := by rw [hpow]
          rw [Nat.div_le_iff_le_mul_add_pred hq_pos, mul_comm (2 ^ (r.val + 1)),
            ← Nat.add_sub_assoc hq_pos]
          exact Nat.le_sub_one_of_lt halt
        have h2pow_eq : 2 ^ (k - r.val) = 2 * 2 ^ (k - r.val - 1) := by
          have : k - r.val = (k - r.val - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [hleft_eq, hmid_zero, hright_eq]
        simp only [Fin.val_castSucc]
        dsimp [j] at hright_eq hcomp hj_le_pow ⊢
        omega
    · have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      by_cases hi_lt : i ≤ 2 ^ k - 1
      · have hzero :
            ((Finset.range i).filter fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ (k + 1),
              brcFlipIndex (k + 1) ℓ h = Fin.last k).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ℓ hℓ
          simp only [Finset.mem_range] at hℓ
          rintro ⟨h, hb⟩
          have hℓ1 : ℓ + 1 < 2 ^ k := by omega
          rw [brcFlipIndex_succ_lt hℓ1 h] at hb
          exact Fin.castSucc_ne_last _ hb
        have hdiv : (i + 2 ^ (Fin.last k).val) / 2 ^ ((Fin.last k).val + 1) = 0 := by
          simp only [Fin.val_last]
          exact Nat.div_eq_of_lt (by rw [pow_succ]; omega)
        rw [hzero, hdiv]
      · have hi_ge : 2 ^ k ≤ i := by omega
        have hone :
            (Finset.range i).filter (fun ℓ ↦ ∃ h : ℓ + 1 < 2 ^ (k + 1),
              brcFlipIndex (k + 1) ℓ h = Fin.last k) = {2 ^ k - 1} := by
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hℓ, h, hb⟩
            by_cases h1 : ℓ + 1 < 2 ^ k
            · rw [brcFlipIndex_succ_lt h1 h] at hb
              exact absurd hb (Fin.castSucc_ne_last _)
            · by_cases h2 : ℓ + 1 = 2 ^ k
              · omega
              · have hge : 2 ^ k ≤ ℓ := by omega
                rw [brcFlipIndex_succ_ge hge h] at hb
                exact absurd hb (Fin.castSucc_ne_last _)
          · rintro rfl
            have hmid : (2 ^ k - 1) + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
            exact ⟨by omega, hmid, brcFlipIndex_succ_mid hmid⟩
        have hdiv : (i + 2 ^ (Fin.last k).val) / 2 ^ ((Fin.last k).val + 1) = 1 := by
          simp only [Fin.val_last]
          have hlow : 1 * 2 ^ (k + 1) ≤ i + 2 ^ k := by rw [one_mul, pow_succ]; omega
          have hhigh : i + 2 ^ k < 2 * 2 ^ (k + 1) := by rw [pow_succ] at hi ⊢; omega
          exact le_antisymm
            (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hhigh))
            ((Nat.le_div_iff_mul_le (by positivity)).mpr hlow)
        rw [hone, Finset.card_singleton, hdiv]

/-! ### Gray-Ordered Linear Code `c_i` and `compute-r` -/

open scoped Matrix in
/-- `i`-th codeword `c_i = brc k i ᵥ* A` of the binary linear code generated by
`A : Matrix (Fin k) (Fin n) (ZMod 2)` (`def:order-c`). -/
def grayCodeword {k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (i : Fin (2 ^ k)) : Fin n → ZMod 2 :=
  brc k i ᵥ* A

open scoped Matrix in
lemma grayCodeword_def {k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (i : Fin (2 ^ k)) : grayCodeword A i = brc k i ᵥ* A := (rfl)

@[simp]
lemma grayCodeword_zero {k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) :
    grayCodeword A 0 = 0 := by
  rw [grayCodeword_def, brc_zero, Matrix.zero_vecMul]

/-- Recurrence `c_{ℓ + 1} = c_ℓ + a_{z_ℓ}` (`def:order-c`, with `ℓ`-indexed step). -/
lemma grayCodeword_succ {k n ℓ : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (h : ℓ + 1 < 2 ^ k) :
    grayCodeword A ⟨ℓ + 1, h⟩ =
      grayCodeword A ⟨ℓ, Nat.lt_of_succ_lt h⟩ + A.row (brcFlipIndex k ℓ h) := by
  rw [grayCodeword_def, grayCodeword_def, brc_succ_eq_add_single h, Matrix.add_vecMul]
  congr 1
  ext j
  simp [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.row_apply]

/-- Every codeword `c_i` lies in the linear code generated by `A`. -/
lemma grayCodeword_mem {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hG : C.IsGeneratorMatrix A)
    (i : Fin (2 ^ k)) : grayCodeword A i ∈ C := by
  rw [grayCodeword_def, ← (TauCeti.LinearCode.isGeneratorMatrix_def C A).mp hG,
    Matrix.mem_generatedBy_iff]
  exact ⟨brc k i, rfl⟩

/-- `grayCodeword A` gives a bijection `Fin (2 ^ k) ≃ C` when `A` is a full-rank generator
matrix for `C` (Lemma in `sec:basecode`). -/
noncomputable def grayCodewordEquiv {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) : Fin (2 ^ k) ≃ C :=
  (brcEquiv k).trans (hG.encodingEquiv hli).toEquiv

@[simp]
lemma coe_grayCodewordEquiv_apply {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (i : Fin (2 ^ k)) :
    (grayCodewordEquiv hG hli i : Fin n → ZMod 2) = grayCodeword A i := by
  rw [grayCodewordEquiv, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
    TauCeti.LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply, brcEquiv_apply, grayCodeword_def]

/-- Bijection statement (`L169–L172`): every codeword `c ∈ C` equals `grayCodeword A i` for a
unique index `i : Fin (2 ^ k)`. -/
lemma grayCodeword_bij {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) (c : Fin n → ZMod 2) (hc : c ∈ C) :
    ∃! i : Fin (2 ^ k), grayCodeword A i = c := by
  let e := grayCodewordEquiv hG hli
  refine ⟨e.symm ⟨c, hc⟩, ?_, ?_⟩
  · calc
      grayCodeword A (e.symm ⟨c, hc⟩) = (e (e.symm ⟨c, hc⟩) : Fin n → ZMod 2) :=
        (coe_grayCodewordEquiv_apply hG hli _).symm
      _ = c := by rw [e.apply_symm_apply]
  · intro i hi
    apply e.injective
    apply Subtype.ext
    rw [coe_grayCodewordEquiv_apply, e.apply_symm_apply]
    exact hi

/-- Repaired `compute-r` prefix offset (`alg:compr`): computes
`3 * i * D + ∑ z : Fin k, 2 * ((i + 2 ^ z.val) / 2 ^ (z.val + 1)) * hammingNorm (A.row z)`. -/
def computeR {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (i : ℕ) : ℕ :=
  3 * i * D + ∑ z : Fin k, 2 * ((i + 2 ^ z.val) / 2 ^ (z.val + 1)) * hammingNorm (A.row z)

lemma computeR_def {k n : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2)) (i : ℕ) :
    computeR D A i =
      3 * i * D +
        ∑ z : Fin k, 2 * ((i + 2 ^ z.val) / 2 ^ (z.val + 1)) * hammingNorm (A.row z) := (rfl)

/-- Step-sum identity for `computeR`: for any `i < 2 ^ k`, `computeR D A i` equals the sum over
`ℓ ∈ Finset.range i` of `2 * hammingNorm (A.row z_ℓ) + 3 * D`. -/
lemma computeR_eq_sum {k n i : ℕ} (D : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (hi : i < 2 ^ k) :
    computeR D A i =
      ∑ ℓ ∈ (Finset.range i).attach,
        (2 * hammingNorm (A.row (brcFlipIndex k ℓ.1
          (by have := Finset.mem_range.mp ℓ.2; omega))) + 3 * D) := by
  rw [computeR_def]
  have hsum_split :
      ∑ ℓ ∈ (Finset.range i).attach,
          (2 * hammingNorm (A.row (brcFlipIndex k ℓ.1
            (by have := Finset.mem_range.mp ℓ.2; omega))) + 3 * D) =
        3 * i * D +
          ∑ ℓ ∈ (Finset.range i).attach,
            2 * hammingNorm (A.row (brcFlipIndex k ℓ.1
              (by have := Finset.mem_range.mp ℓ.2; omega))) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, Finset.card_range]
    ring
  rw [hsum_split]
  congr 1
  have hgroup :
      ∑ ℓ ∈ (Finset.range i).attach,
          2 * hammingNorm (A.row (brcFlipIndex k ℓ.1
            (by have := Finset.mem_range.mp ℓ.2; omega))) =
        ∑ z : Fin k,
          ((Finset.range i).filter fun ℓ ↦
            ∃ h : ℓ + 1 < 2 ^ k, brcFlipIndex k ℓ h = z).card *
            (2 * hammingNorm (A.row z)) := by
    let g : {x // x ∈ Finset.range i} → Fin k :=
      fun ℓ ↦ brcFlipIndex k ℓ.1 (by have := Finset.mem_range.mp ℓ.2; omega)
    let w : Fin k → ℕ := fun z ↦ 2 * hammingNorm (A.row z)
    have hfib :
        ∑ ℓ ∈ (Finset.range i).attach, w (g ℓ) =
          ∑ z : Fin k, ((Finset.range i).attach.filter fun ℓ ↦ g ℓ = z).card * w z := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hcongr :
          ∑ ℓ ∈ (Finset.range i).attach with g ℓ = z, w (g ℓ) =
            ∑ _ ∈ (Finset.range i).attach with g _ = z, w z :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    rw [hfib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    congr 1
    apply Finset.card_bij (fun ℓ _ ↦ ℓ.1)
    · intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_range] at hℓ ⊢
      exact ⟨Finset.mem_range.mp ℓ.2, by have := Finset.mem_range.mp ℓ.2; omega, hℓ⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_range] at hℓ
      rcases hℓ with ⟨hℓ_lt, hℓ_succ, hb⟩
      exact ⟨⟨ℓ, Finset.mem_range.mpr hℓ_lt⟩, by simpa [g] using hb, rfl⟩
  rw [hgroup]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [card_filter_brcFlipIndex_eq hi z]
  ring

end Papers.arxiv_2401_15291
