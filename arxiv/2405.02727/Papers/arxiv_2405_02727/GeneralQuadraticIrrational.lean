module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02727.Defs
public import Papers.arxiv_2405_02727.OstrowskiBeatty
public import Papers.arxiv_2405_02727.ZeckendorfDigits
public import Papers.arxiv_2405_02727.QuadIrrCarry
public import PaperLib.Algebra.ContinuedFractions.PurePeriodic
public import PaperLib.Dynamics.Circle.OstrowskiBirkhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Base-`b` Automata for Quadratic Irrationals and `β`-Synchronized Numbers

Formalizes the Abstract, Section 1 (line 133), Section 4 (line 365), and Section 4.2
(lines 484–514) of Aaron Barnoff, Curtis Bright, and Jeffrey Shallit, *"Using finite automata to
compute the base-`b` representation of the golden ratio and other quadratic irrationals"*
(`arXiv:2405.02727v1`), under standard Lean axioms:

1. **Canonical `OstrowskiBirkhoff` bridge**: equivalence between `IsValidOstrowski` and
   `Dynamics.IsOstrowskiAdmissible`, and agreement between `Dynamics.ostrowskiDigit` /
   `Dynamics.ostrowskiEquiv` and `ostrowskiWordEval` / `ostrowskiWordAux`.
2. **Explicit canonical Ostrowski word function `quadIrrOstWord`** and the **general base-`b`
   DFAO theorem** for every quadratic irrational `α : ℝ` and base `b ≥ 2`
   (`exists_dfao_baseBDigit_of_isQuadraticIrrational`).
3. **Section 4.2 Equations (1)–(2) `β`-synchronized theorem**
   (`exists_dfao_baseBDigit_of_purelyPeriodic_ratLinear`) for every `β ∈ (0, 1)` with purely
   periodic continued fraction `[0, \overline{d_1, ..., d_m}]` (equivalently
   `Real.IsPurelyPeriodic β⁻¹`) and every `α = (a + b₀ β) / c` with `1 ≤ b₀`, `1 ≤ c`.
4. **Concrete instantiations from the paper**: `√2` in base `3`, `φ` in base `4`,
   `α = √3 + 1` in base `2` via `β = (√3 - 1) / 2`, and `α = (√17 + 3) / 2` in base `2`
   via `β = (√17 - 3) / 4`.

## Main declarations

* `Papers.arxiv_2405_02727.isValidOstrowski_cfPartQuotNat_iff_isOstrowskiAdmissible`
* `Papers.arxiv_2405_02727.ostrowskiWordAux_eq_map_ostrowskiDigit`
* `Papers.arxiv_2405_02727.ostrowskiWordEval_map_ostrowskiDigit_eq`
* `Papers.arxiv_2405_02727.ostrowskiWordEval_map_ostrowskiEquiv_eq`
* `Papers.arxiv_2405_02727.quadIrrOstWord`
* `Papers.arxiv_2405_02727.exists_dfao_baseBDigit_quadIrrOstWord_of_isQuadraticIrrational`
* `Papers.arxiv_2405_02727.exists_dfao_baseBDigit_of_isQuadraticIrrational`
* `Papers.arxiv_2405_02727.exists_dfao_baseBDigit_ratLinear_of_isQuadraticIrrational`
* `Papers.arxiv_2405_02727.exists_dfao_baseBDigit_of_purelyPeriodic_ratLinear`
* `Papers.arxiv_2405_02727.exists_dfao_sqrtTwo_base3`
* `Papers.arxiv_2405_02727.exists_dfao_phi_base4`
* `Papers.arxiv_2405_02727.exists_dfao_sqrtThreeAddOne_beta_base2`
* `Papers.arxiv_2405_02727.exists_dfao_sqrt17AddThreeDivTwo_beta_base2`
-/

public section

namespace Papers.arxiv_2405_02727

open scoped BigOperators

/-! ### Part 1: Canonical `OstrowskiBirkhoff` Bridge -/

/-- Exact equivalence between paper-local `IsValidOstrowski` on `Dynamics.cfPartQuotNat α` and
canonical `Dynamics.IsOstrowskiAdmissible α K b`. -/
theorem isValidOstrowski_cfPartQuotNat_iff_isOstrowskiAdmissible
    (α : ℝ) (b : ℕ → ℕ) (K : ℕ) :
    IsValidOstrowski (Dynamics.cfPartQuotNat α) b K ↔ Dynamics.IsOstrowskiAdmissible α K b := by
  rw [isValidOstrowski_iff, Dynamics.isOstrowskiAdmissible_iff]
  refine ⟨fun ⟨h0, hle, hrule⟩ ↦ ⟨h0, fun ℓ hℓ ↦ ?_, fun ℓ hℓ hmax ↦ ?_⟩,
    fun ⟨h0, hle, hrule⟩ ↦ ⟨h0, fun i hi _ ↦ hle i hi, fun i hi h1 hmax ↦ ?_⟩⟩
  · rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
    · exact Nat.le_of_lt (h0 hℓ)
    · exact hle ℓ hℓ hpos
  · exact hrule (ℓ + 1) hℓ (by omega) hmax
  · rcases i with _ | ℓ
    · omega
    · exact hrule ℓ hi hmax

private theorem ostrowskiWordAux_succ_eq (d : ℕ → ℕ) (k N : ℕ) :
    ostrowskiWordAux d (k + 1) N =
      (N / GenContFract.cfDen (fun j ↦ d (j + 1)) k) ::
        ostrowskiWordAux d k (N % GenContFract.cfDen (fun j ↦ d (j + 1)) k) := rfl

private theorem ostrowskiWordAux_eq_map_ostrowskiDigitAux (α : ℝ) (K N : ℕ) :
    ostrowskiWordAux (Dynamics.cfPartQuotNat α) K N =
      (List.range K).reverse.map (Dynamics.ostrowskiDigitAux α K N) := by
  induction K generalizing N with
  | zero => rfl
  | succ K ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, Dynamics.ostrowskiDigitAux_succ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ostrowskiWordAux_succ_eq, ← Dynamics.convDen_def, ih (N % Dynamics.convDen α K)]
    congr 1
    apply List.map_congr_left
    intro ℓ hℓ
    have hlt : ℓ < K := by simpa using hℓ
    rw [Dynamics.ostrowskiDigitAux_succ, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- For any `(K : ℕ∞) ≤ Dynamics.cfLength α` and `N < Dynamics.convDen α K`, the greedy word
`ostrowskiWordAux (Dynamics.cfPartQuotNat α) K N` equals the reversed map of
`Dynamics.ostrowskiDigit α N` over `List.range K`. -/
theorem ostrowskiWordAux_eq_map_ostrowskiDigit {α : ℝ} {K N : ℕ}
    (hK : (K : ℕ∞) ≤ Dynamics.cfLength α) (hN : N < Dynamics.convDen α K) :
    ostrowskiWordAux (Dynamics.cfPartQuotNat α) K N =
      (List.range K).reverse.map (Dynamics.ostrowskiDigit α N) := by
  rw [ostrowskiWordAux_eq_map_ostrowskiDigitAux]
  exact List.map_congr_left fun ℓ _ ↦ (Dynamics.ostrowskiDigit_eq_aux hK hN ℓ).symm

private theorem ostWordDigit_eq (w : List ℕ) (i : ℕ) :
    ostrowskiWordDigit w i = w.reverse.getD i 0 := rfl

/-- Canonical bridge connecting `Dynamics.ostrowskiDigit α N` to `ostrowskiWordEval`,
`IsValidOstrowskiWord`, and `ostrowskiWordAux` on `Dynamics.cfPartQuotNat α`. -/
theorem ostrowskiWordEval_map_ostrowskiDigit_eq {α : ℝ} {K N : ℕ}
    (hK : (K : ℕ∞) ≤ Dynamics.cfLength α) (hN : N < Dynamics.convDen α K) :
    ostrowskiWordEval (Dynamics.cfPartQuotNat α)
        ((List.range K).reverse.map (Dynamics.ostrowskiDigit α N)) = N ∧
      IsValidOstrowskiWord (Dynamics.cfPartQuotNat α)
        ((List.range K).reverse.map (Dynamics.ostrowskiDigit α N)) ∧
      (List.range K).reverse.map (Dynamics.ostrowskiDigit α N) =
        ostrowskiWordAux (Dynamics.cfPartQuotNat α) K N := by
  set w := (List.range K).reverse.map (Dynamics.ostrowskiDigit α N)
  have hwlen : w.length = K := by simp [w]
  have hdig : ∀ i < K, ostrowskiWordDigit w i = Dynamics.ostrowskiDigit α N i := by
    intro i hi
    rw [ostWordDigit_eq]
    simp only [w, List.map_reverse, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hi : i < ((List.range K).map _).length),
      Option.getD_some, List.getElem_map, List.getElem_range]
  refine ⟨?_, ?_, (ostrowskiWordAux_eq_map_ostrowskiDigit hK hN).symm⟩
  · rw [ostrowskiWordEval_def, hwlen, ostrowskiEval_congr hdig, ostrowskiEval_def]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦
      Dynamics.ostrowskiDigit α N i *
        GenContFract.cfDen (fun j ↦ Dynamics.cfPartQuotNat α (j + 1)) i) K]
    have hcongr : ∑ i ∈ Finset.range K,
        Dynamics.ostrowskiDigit α N i *
          GenContFract.cfDen (fun j ↦ Dynamics.cfPartQuotNat α (j + 1)) i =
        ∑ i ∈ Finset.range K, Dynamics.ostrowskiDigit α N i * Dynamics.convDen α i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Dynamics.convDen_def]
    rw [hcongr]
    exact Dynamics.sum_ostrowskiDigit_mul_convDen_eq hK hN
  · rw [isValidOstrowskiWord_iff, hwlen, isValidOstrowski_congr hdig,
      isValidOstrowski_cfPartQuotNat_iff_isOstrowskiAdmissible]
    exact Dynamics.isOstrowskiAdmissible_ostrowskiDigit hK hN

/-- Direct bridge connecting `Dynamics.ostrowskiEquiv` to `ostrowskiWordEval`. -/
theorem ostrowskiWordEval_map_ostrowskiEquiv_eq {α : ℝ} {K : ℕ}
    (hK : (K : ℕ∞) ≤ Dynamics.cfLength α) (n : Fin (Dynamics.convDen α K)) :
    ostrowskiWordEval (Dynamics.cfPartQuotNat α)
        ((List.range K).reverse.map (Dynamics.ostrowskiEquiv hK n).1) = n.val := by
  rw [Dynamics.ostrowskiEquiv_apply]
  exact (ostrowskiWordEval_map_ostrowskiDigit_eq hK n.isLt).1

/-! ### Part 2: Canonical Ostrowski Word Function `quadIrrOstWord` -/

private theorem ostrowskiWordEval_dropWhile_zero (d : ℕ → ℕ) (w : List ℕ) :
    ostrowskiWordEval d (w.dropWhile (· == 0)) = ostrowskiWordEval d w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha; simpa [List.dropWhile_cons] using ih
    · have hne : (a == 0) = false := by simp [ha]
      simp [hne]

private theorem isValidOstrowskiWord_dropWhile_zero {d : ℕ → ℕ} {w : List ℕ}
    (hw : IsValidOstrowskiWord d w) : IsValidOstrowskiWord d (w.dropWhile (· == 0)) := by
  induction w with
  | nil => exact hw
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha; simpa [List.dropWhile_cons] using ih hw.of_cons
    · have hne : (a == 0) = false := by simp [ha]
      simpa [List.dropWhile_cons, hne] using hw

private theorem head_dropWhile_zero_ne_zero (w : List ℕ) (h : w.dropWhile (· == 0) ≠ []) :
    (w.dropWhile (· == 0)).head h ≠ 0 := by
  induction w with
  | nil => exact (h rfl).elim
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha
      have h' : t.dropWhile (· == 0) ≠ [] := by simpa [List.dropWhile_cons] using h
      simpa [List.dropWhile_cons] using ih h'
    · have hne : (a == 0) = false := by simp [ha]
      simpa [List.dropWhile_cons, hne] using ha

/-- Explicit canonical MSB-first Ostrowski `α`-word of `N : ℕ` over the bounded alphabet
`Fin (C + 1)`, obtained by stripping leading zeros from `ostrowskiWordAux` of length `N + 1`. -/
noncomputable def quadIrrOstWord (α : ℝ) (C N : ℕ) : List (Fin (C + 1)) :=
  ((ostrowskiWordAux (Dynamics.cfPartQuotNat α) (N + 1) N).dropWhile (· == 0)).map
    fun x ↦ if h : x ≤ C then ⟨x, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ C⟩

/-- Definitional formula for `quadIrrOstWord`. -/
theorem quadIrrOstWord_def (α : ℝ) (C N : ℕ) :
    quadIrrOstWord α C N =
      ((ostrowskiWordAux (Dynamics.cfPartQuotNat α) (N + 1) N).dropWhile (· == 0)).map
        fun x ↦ if h : x ≤ C then ⟨x, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ C⟩ := by
  rfl

private theorem map_val_quadIrrOstWord {α : ℝ} (hα : Irrational α) {C : ℕ}
    (hC : ∀ k ≥ 1, Dynamics.cfPartQuotNat α k ≤ C) (N : ℕ) :
    (quadIrrOstWord α C N).map Fin.val =
      (ostrowskiWordAux (Dynamics.cfPartQuotNat α) (N + 1) N).dropWhile (· == 0) := by
  have hK : ((N + 1 : ℕ) : ℕ∞) ≤ Dynamics.cfLength α := by
    rw [Dynamics.cfLength_eq_top_iff.mpr hα]; exact le_top
  have hN : N < Dynamics.convDen α (N + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self N) (Dynamics.le_convDen_of_le_cfLength hK)
  have hraw := ostrowskiWordEval_map_ostrowskiDigit_eq hK hN
  set raw := (ostrowskiWordAux (Dynamics.cfPartQuotNat α) (N + 1) N).dropWhile (· == 0)
  have hvalid : IsValidOstrowskiWord (Dynamics.cfPartQuotNat α) raw :=
    isValidOstrowskiWord_dropWhile_zero (hraw.2.2 ▸ hraw.2.1)
  have hle : ∀ x ∈ raw, x ≤ C := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have hidx : raw.length - 1 - j < raw.length := by omega
    have hdig : ostrowskiWordDigit raw (raw.length - 1 - j) = raw[j] := by
      rw [ostWordDigit_eq]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hidx : raw.length - 1 - j < raw.reverse.length),
        Option.getD_some, List.getElem_reverse]
      congr 1; omega
    rw [← hdig]
    have hv := (isValidOstrowski_iff _ _ _).mp ((isValidOstrowskiWord_iff _ _).mp hvalid)
    rcases Nat.eq_zero_or_pos (raw.length - 1 - j) with h0 | hpos
    · rw [h0]; exact le_trans (Nat.le_of_lt (hv.1 (by omega))) (hC 1 (by omega))
    · exact le_trans (hv.2.1 _ hidx hpos) (hC _ (by omega))
  simp only [quadIrrOstWord, List.map_map]
  have hmap_id : ∀ l : List ℕ, (∀ x ∈ l, x ≤ C) →
      l.map (Fin.val ∘ fun x ↦ if h : x ≤ C then ⟨x, Nat.lt_succ_of_le h⟩
        else ⟨0, Nat.zero_lt_succ C⟩) = l := by
    intro l hl; induction l with
    | nil => rfl
    | cons y ys ih =>
      have hy : y ≤ C := hl y (by simp)
      simp only [List.map_cons, Function.comp_apply, hy, ↓reduceDIte]
      exact congrArg (y :: ·) (ih fun z hz ↦ hl z (by simp [hz]))
  exact hmap_id raw hle

/-- For irrational `α` with partial quotients bounded by `C`, `quadIrrOstWord α C N` is canonical
and evaluates to `N`. -/
theorem quadIrrOstWord_spec {α : ℝ} (hα : Irrational α) {C : ℕ}
    (hC : ∀ k ≥ 1, Dynamics.cfPartQuotNat α k ≤ C) (N : ℕ) :
    IsCanonicalOstrowskiWord (Dynamics.cfPartQuotNat α) ((quadIrrOstWord α C N).map Fin.val) ∧
      ostrowskiFinWordEval (Dynamics.cfPartQuotNat α) (quadIrrOstWord α C N) = N := by
  have hK : ((N + 1 : ℕ) : ℕ∞) ≤ Dynamics.cfLength α := by
    rw [Dynamics.cfLength_eq_top_iff.mpr hα]; exact le_top
  have hN : N < Dynamics.convDen α (N + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self N) (Dynamics.le_convDen_of_le_cfLength hK)
  have hraw := ostrowskiWordEval_map_ostrowskiDigit_eq hK hN
  rw [map_val_quadIrrOstWord hα hC N, ostrowskiFinWordEval_eq, map_val_quadIrrOstWord hα hC N,
    isCanonicalOstrowskiWord_iff, ostrowskiWordEval_dropWhile_zero]
  refine ⟨⟨isValidOstrowskiWord_dropWhile_zero (hraw.2.2 ▸ hraw.2.1),
    head_dropWhile_zero_ne_zero _⟩, ?_⟩
  rw [← hraw.2.2]; exact hraw.1

/-! ### Part 3: General Base-`b` DFAO Theorems for Quadratic Irrationals -/

/-- **General base-`b` DFAO theorem for any quadratic irrational `α : ℝ`** (deterministic
`quadIrrOstWord` form): for every quadratic irrational `α` and base `b ≥ 2`, there exists a
finite-state DFAO over a bounded Ostrowski alphabet `Fin (C + 1)` with a leading-zero self-loop
computing `⌊b [w]_α Int.fract α⌋₊ - b ⌊[w]_α Int.fract α⌋₊` on every valid Ostrowski `α`-word `w`,
and in particular `baseBDigit b α n` on `quadIrrOstWord α C (b ^ n)`. -/
theorem exists_dfao_baseBDigit_quadIrrOstWord_of_isQuadraticIrrational (α : ℝ)
    (hα : Real.IsQuadraticIrrational α) (b : ℕ) (hb : 2 ≤ b) :
    ∃ (C : ℕ) (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin (C + 1)) σ (Fin b)),
      A.step A.start 0 = A.start ∧
      (∀ w : List (Fin (C + 1)), IsValidOstrowskiFinWord (Dynamics.cfPartQuotNat α) w →
        (A.output (A.eval w)).val =
          ⌊(b : ℝ) * (ostrowskiFinWordEval (Dynamics.cfPartQuotNat α) w : ℝ) * Int.fract α⌋₊ -
            b * ⌊(ostrowskiFinWordEval (Dynamics.cfPartQuotNat α) w : ℝ) * Int.fract α⌋₊) ∧
      (∀ n : ℕ,
        IsCanonicalOstrowskiWord (Dynamics.cfPartQuotNat α)
          ((quadIrrOstWord α C (b ^ n)).map Fin.val) ∧
        ostrowskiFinWordEval (Dynamics.cfPartQuotNat α) (quadIrrOstWord α C (b ^ n)) = b ^ n ∧
        (A.output (A.eval (quadIrrOstWord α C (b ^ n)))).val = baseBDigit b α n) := by
  rcases PaperLib.Dynamics.exists_cfPartQuotNat_bound_of_badlyApproximable
      hα.badlyApproximable with ⟨C, hC⟩
  rcases exists_mulCarryDFAO hα hC (M := b) (by omega) with ⟨σ, hfin, A, hloop, hA⟩
  refine ⟨C, σ, hfin, A, hloop, hA, fun n ↦ ?_⟩
  rcases quadIrrOstWord_spec hα.irrational hC (b ^ n) with ⟨hcan, heval⟩
  refine ⟨hcan, heval, ?_⟩
  have hval : IsValidOstrowskiFinWord (Dynamics.cfPartQuotNat α) (quadIrrOstWord α C (b ^ n)) :=
    (isValidOstrowskiFinWord_iff _ _).mpr ((isCanonicalOstrowskiWord_iff _ _).mp hcan).1
  rw [hA _ hval, heval]
  have hfract : baseBDigit b α n = baseBDigit b (Int.fract α) n := by
    have := baseBDigit_add_int (b := b) (Int.fract α) ⌊α⌋ n
    rwa [Int.fract_add_floor] at this
  rw [hfract, baseBDigit_eq_natSub (Int.fract_nonneg α) n]
  simp only [Nat.cast_pow, pow_succ', mul_assoc]

/-- **General base-`b` DFAO theorem for any quadratic irrational `α : ℝ`** (Abstract, Section 1
line 133, Section 4 line 365). -/
theorem exists_dfao_baseBDigit_of_isQuadraticIrrational (α : ℝ)
    (hα : Real.IsQuadraticIrrational α) (b : ℕ) (hb : 2 ≤ b) :
    ∃ (C : ℕ) (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin (C + 1)) σ (Fin b)),
      A.step A.start 0 = A.start ∧
      (∀ w : List (Fin (C + 1)), IsValidOstrowskiFinWord (Dynamics.cfPartQuotNat α) w →
        (A.output (A.eval w)).val =
          ⌊(b : ℝ) * (ostrowskiFinWordEval (Dynamics.cfPartQuotNat α) w : ℝ) * Int.fract α⌋₊ -
            b * ⌊(ostrowskiFinWordEval (Dynamics.cfPartQuotNat α) w : ℝ) * Int.fract α⌋₊) ∧
      (∀ n : ℕ, ∃ w : List (Fin (C + 1)),
        IsCanonicalOstrowskiWord (Dynamics.cfPartQuotNat α) (w.map Fin.val) ∧
        ostrowskiFinWordEval (Dynamics.cfPartQuotNat α) w = b ^ n ∧
        (A.output (A.eval w)).val = baseBDigit b α n) := by
  rcases exists_dfao_baseBDigit_quadIrrOstWord_of_isQuadraticIrrational α hα b hb with
    ⟨C, σ, hfin, A, hloop, hA, hdet⟩
  exact ⟨C, σ, hfin, A, hloop, hA, fun n ↦ ⟨quadIrrOstWord α C (b ^ n), hdet n⟩⟩

private theorem ratLinear_digit_comb (β₀ : ℝ) (hβ0 : 0 ≤ β₀) (a : ℤ) {b₀ c b : ℕ}
    (hc : 1 ≤ c) (q : ℕ) :
    let α : ℝ := ((a : ℝ) + (b₀ : ℝ) * β₀) / (c : ℝ)
    let d₁ : ℤ := ((⌊(b₀ : ℝ) * (q : ℝ) * β₀⌋₊ - b₀ * ⌊(q : ℝ) * β₀⌋₊ : ℕ) : ℤ)
    let d₂ : ℤ := ((⌊((b * b₀ : ℕ) : ℝ) * (q : ℝ) * β₀⌋₊ -
      (b * b₀) * ⌊(q : ℝ) * β₀⌋₊ : ℕ) : ℤ)
    let R₁ : ℤ := ((b₀ : ℤ) * ((⌊(q : ℝ) * β₀⌋₊ % c : ℕ) : ℤ) + d₁ +
      a * ((q % c : ℕ) : ℤ)) % (c : ℤ)
    ((d₂ - (b : ℤ) * d₁) + (b : ℤ) * R₁) / (c : ℤ) =
      ⌊(b : ℝ) * (q : ℝ) * α⌋ - (b : ℤ) * ⌊(q : ℝ) * α⌋ := by
  intro α d₁ d₂ R₁
  set F : ℤ := (⌊(q : ℝ) * β₀⌋₊ : ℤ)
  have hq0 : 0 ≤ (q : ℝ) * β₀ := mul_nonneg (Nat.cast_nonneg q) hβ0
  have hb0q0 : 0 ≤ (b₀ : ℝ) * (q : ℝ) * β₀ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg b₀) (Nat.cast_nonneg q)) hβ0
  have hbb0q0 : 0 ≤ ((b * b₀ : ℕ) : ℝ) * (q : ℝ) * β₀ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg q)) hβ0
  have hle1 : b₀ * ⌊(q : ℝ) * β₀⌋₊ ≤ ⌊(b₀ : ℝ) * (q : ℝ) * β₀⌋₊ := by
    rw [Nat.le_floor_iff hb0q0]; push_cast; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hq0) (Nat.cast_nonneg b₀)
  have hle2 : (b * b₀) * ⌊(q : ℝ) * β₀⌋₊ ≤ ⌊((b * b₀ : ℕ) : ℝ) * (q : ℝ) * β₀⌋₊ := by
    rw [Nat.le_floor_iff hbb0q0]; push_cast
    have := mul_le_mul_of_nonneg_left (Nat.floor_le hq0)
      (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg b₀))
    linarith
  set M₁ : ℤ := ⌊((b₀ : ℤ) * (q : ℤ) : ℝ) * β₀⌋
  set M₂ : ℤ := ⌊((b₀ : ℤ) * ((b * q : ℕ) : ℤ) : ℝ) * β₀⌋
  have hd1_eq : d₁ = M₁ - (b₀ : ℤ) * F := by
    simp only [d₁, F, M₁, Nat.cast_sub hle1, Nat.cast_mul, Int.natCast_floor_eq_floor hb0q0]
    push_cast; rfl
  have hd2_eq : d₂ = M₂ - ((b * b₀ : ℕ) : ℤ) * F := by
    dsimp only [d₂, F, M₂]
    rw [Nat.cast_sub hle2, Int.natCast_floor_eq_floor hbb0q0, Nat.cast_mul]
    congr 2; push_cast; ring
  have hR1_eq : R₁ = (M₁ + a * (q : ℤ)) % (c : ℤ) := by
    have hFmod : ((⌊(q : ℝ) * β₀⌋₊ % c : ℕ) : ℤ) = F % (c : ℤ) := by
      simp [F, Int.natCast_emod]
    have hqmod : ((q % c : ℕ) : ℤ) = (q : ℤ) % (c : ℤ) := by simp [Int.natCast_emod]
    have hM1 : M₁ = (b₀ : ℤ) * F + d₁ := by linarith
    dsimp only [R₁]
    rw [hFmod, hqmod, hM1, Int.add_emod, Int.add_emod ((b₀ : ℤ) * F + d₁),
      Int.add_emod ((b₀ : ℤ) * (F % (c : ℤ))), Int.add_emod ((b₀ : ℤ) * F),
      Int.mul_emod (b₀ : ℤ), Int.emod_emod, ← Int.mul_emod,
      Int.mul_emod a, Int.emod_emod, ← Int.mul_emod]
  have hfl1 : ⌊(q : ℝ) * α⌋ = (M₁ + a * (q : ℤ)) / (c : ℤ) := by
    simpa [α, M₁] using floor_mul_ratLinear_eq_div β₀ a (b₀ : ℤ) (c := (c : ℤ)) (by omega) (q : ℤ)
  have hfl2 : ⌊(b : ℝ) * (q : ℝ) * α⌋ = (M₂ + a * ((b * q : ℕ) : ℤ)) / (c : ℤ) := by
    have := floor_mul_ratLinear_eq_div β₀ a (b₀ : ℤ) (c := (c : ℤ)) (by omega) ((b * q : ℕ) : ℤ)
    simpa [α, M₂, Nat.cast_mul, mul_assoc] using this
  rw [hfl1, hfl2, hR1_eq]
  set Q₁ := (M₁ + a * (q : ℤ)) / (c : ℤ)
  have hdiv : (c : ℤ) * Q₁ + (M₁ + a * (q : ℤ)) % (c : ℤ) = M₁ + a * (q : ℤ) :=
    Int.mul_ediv_add_emod _ _
  have hnum : M₂ + a * ((b * q : ℕ) : ℤ) =
      ((d₂ - (b : ℤ) * d₁) + (b : ℤ) * ((M₁ + a * (q : ℤ)) % (c : ℤ))) +
        (c : ℤ) * ((b : ℤ) * Q₁) := by
    rw [hd1_eq, hd2_eq]; push_cast; linear_combination -(b : ℤ) * hdiv
  rw [hnum, Int.add_mul_ediv_left _ _ (by omega : (c : ℤ) ≠ 0)]; ring

/-- General `β`-synchronized rational-linear DFAO theorem for any quadratic irrational `β`:
for `α = (a + b₀ * Int.fract β) / c` (`1 ≤ b₀`, `1 ≤ c`) and `2 ≤ b`, there is a finite-state DFAO
over the bounded Ostrowski `β`-alphabet computing the base-`b` digits of `α`. -/
theorem exists_dfao_baseBDigit_ratLinear_of_isQuadraticIrrational (β : ℝ)
    (hβ : Real.IsQuadraticIrrational β) (a : ℤ) {b₀ c b : ℕ}
    (hb₀ : 1 ≤ b₀) (hc : 1 ≤ c) (hb : 2 ≤ b) :
    let α : ℝ := ((a : ℝ) + (b₀ : ℝ) * Int.fract β) / (c : ℝ)
    ∃ (C : ℕ) (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin (C + 1)) σ (Fin b)),
      A.step A.start 0 = A.start ∧
      (∀ w : List (Fin (C + 1)), IsValidOstrowskiFinWord (Dynamics.cfPartQuotNat β) w →
        (A.output (A.eval w)).val =
          (⌊(b : ℝ) * (ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) w : ℝ) * α⌋ -
            (b : ℤ) * ⌊(ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) w : ℝ) * α⌋).toNat) ∧
      (∀ n : ℕ,
        IsCanonicalOstrowskiWord (Dynamics.cfPartQuotNat β)
          ((quadIrrOstWord β C (b ^ n)).map Fin.val) ∧
        ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) (quadIrrOstWord β C (b ^ n)) = b ^ n ∧
        (A.output (A.eval (quadIrrOstWord β C (b ^ n)))).val = baseBDigit b α n) := by
  intro α
  rcases PaperLib.Dynamics.exists_cfPartQuotNat_bound_of_badlyApproximable
      hβ.badlyApproximable with ⟨C, hC⟩
  rcases exists_mulCarryDFAO hβ hC (M := b₀) hb₀ with ⟨σ₁, hfin₁, A₁, hloop₁, hA₁⟩
  rcases exists_mulCarryDFAO hβ hC (M := b * b₀) (Nat.mul_pos (by omega) hb₀) with
    ⟨σ₂, hfin₂, A₂, hloop₂, hA₂⟩
  rcases exists_modFloorDFAO hβ C hc with ⟨τ, hfinτ, B, hloopB, hB⟩
  let comb : (Fin b₀ × Fin (b * b₀)) × (Fin c × Fin c) → Fin b := fun ⟨⟨o₁, o₂⟩, ⟨qR, fR⟩⟩ ↦
    let R₁ : ℤ := ((b₀ : ℤ) * (fR.val : ℤ) + (o₁.val : ℤ) + a * (qR.val : ℤ)) % (c : ℤ)
    let val : ℤ := (((o₂.val : ℤ) - (b : ℤ) * (o₁.val : ℤ)) + (b : ℤ) * R₁) / (c : ℤ)
    if h : 0 ≤ val ∧ val < (b : ℤ) then ⟨val.toNat, by omega⟩ else ⟨0, by omega⟩
  let P := ((A₁.prod A₂).prod B).mapOutput comb
  have hPvalid : ∀ w : List (Fin (C + 1)), IsValidOstrowskiFinWord (Dynamics.cfPartQuotNat β) w →
      (P.output (P.eval w)).val =
        (⌊(b : ℝ) * (ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) w : ℝ) * α⌋ -
          (b : ℤ) * ⌊(ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) w : ℝ) * α⌋).toNat := by
    intro w hw
    have h1 := hA₁ w hw
    have h2 := hA₂ w hw
    have h3 := hB w hw
    set q := ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) w
    have hcomb := ratLinear_digit_comb (Int.fract β) (Int.fract_nonneg β) a (b₀ := b₀) (b := b) hc q
    have hPout : P.output (P.eval w) =
        comb ((A₁.output (A₁.eval w), A₂.output (A₂.eval w)), B.output (B.eval w)) := by
      simp [P, TauCeti.DFAO.mapOutput_output, TauCeti.DFAO.eval_mapOutput,
        TauCeti.DFAO.prod_output, TauCeti.DFAO.eval_prod]
    rw [hPout]
    dsimp only [comb]
    dsimp only at hcomb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hlo : 0 ≤ ⌊(b : ℝ) * (q : ℝ) * α⌋ - (b : ℤ) * ⌊(q : ℝ) * α⌋ := by
      rw [sub_nonneg, Int.le_floor]; push_cast; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Int.floor_le _) hb_pos.le
    have hhi : ⌊(b : ℝ) * (q : ℝ) * α⌋ - (b : ℤ) * ⌊(q : ℝ) * α⌋ < (b : ℤ) := by
      rw [sub_lt_iff_lt_add, Int.floor_lt]; push_cast
      have := mul_lt_mul_of_pos_left (Int.lt_floor_add_one ((q : ℝ) * α)) hb_pos
      linarith
    dsimp only [α] at hlo hhi ⊢
    simp only [h1, h2, h3.1, h3.2, hcomb, hlo, hhi, and_self, ↓reduceDIte]
  refine ⟨C, (σ₁ × σ₂) × τ, inferInstance, P, ?_, hPvalid, fun n ↦ ?_⟩
  · simp only [P, TauCeti.DFAO.mapOutput_step, TauCeti.DFAO.mapOutput_start,
      TauCeti.DFAO.prod_step, TauCeti.DFAO.prod_start]
    exact Prod.ext (Prod.ext hloop₁ hloop₂) hloopB
  · rcases quadIrrOstWord_spec hβ.irrational hC (b ^ n) with ⟨hcan, heval⟩
    refine ⟨hcan, heval, ?_⟩
    have hval : IsValidOstrowskiFinWord (Dynamics.cfPartQuotNat β) (quadIrrOstWord β C (b ^ n)) :=
      (isValidOstrowskiFinWord_iff _ _).mpr ((isCanonicalOstrowskiWord_iff _ _).mp hcan).1
    rw [hPvalid _ hval, heval, baseBDigit_def, baseBDigitInt_def]
    congr 1; push_cast; rw [pow_succ', mul_assoc]

/-- **Section 4.2 Equations (1)–(2) `β`-synchronized theorem**: for any `β ∈ (0, 1)` with purely
periodic continued fraction `[0, \overline{d_1, ..., d_m}]` (expressed canonically via
`Real.IsPurelyPeriodic β⁻¹`, since `Real.IsPurelyPeriodic` requires `> 1`), any
`α = (a + b₀ β) / c` with `1 ≤ b₀`, `1 ≤ c`, and any base `2 ≤ b`, there exists a finite-state
DFAO over the Ostrowski `β`-alphabet computing `baseBDigit b α n` on the canonical Ostrowski
`β`-word of `b ^ n`. -/
theorem exists_dfao_baseBDigit_of_purelyPeriodic_ratLinear (β : ℝ)
    (hβ : Real.IsPurelyPeriodic β⁻¹) (a : ℤ) {b₀ c b : ℕ}
    (hb₀ : 1 ≤ b₀) (hc : 1 ≤ c) (hb : 2 ≤ b) :
    let α : ℝ := ((a : ℝ) + (b₀ : ℝ) * β) / (c : ℝ)
    ∃ (C : ℕ) (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin (C + 1)) σ (Fin b)),
      A.step A.start 0 = A.start ∧
      (∀ w : List (Fin (C + 1)), IsValidOstrowskiFinWord (Dynamics.cfPartQuotNat β) w →
        (A.output (A.eval w)).val =
          (⌊(b : ℝ) * (ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) w : ℝ) * α⌋ -
            (b : ℤ) * ⌊(ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) w : ℝ) * α⌋).toNat) ∧
      (∀ n : ℕ,
        IsCanonicalOstrowskiWord (Dynamics.cfPartQuotNat β)
          ((quadIrrOstWord β C (b ^ n)).map Fin.val) ∧
        ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) (quadIrrOstWord β C (b ^ n)) = b ^ n ∧
        (A.output (A.eval (quadIrrOstWord β C (b ^ n)))).val = baseBDigit b α n) := by
  have hgt1 : 1 < β⁻¹ := hβ.isPurelyPeriodicWith_minPeriod.one_lt
  have hβ0 : 0 < β := inv_pos.mp (lt_trans zero_lt_one hgt1)
  have hβ1 : β < 1 := by
    have := (one_lt_inv₀ hβ0).mp hgt1; exact this
  have hfr : Int.fract β = β := Int.fract_eq_self.mpr ⟨hβ0.le, hβ1⟩
  have hqβ : Real.IsQuadraticIrrational β :=
    Real.isQuadraticIrrational_inv_iff.mp hβ.isQuadraticIrrational
  simpa only [hfr] using
    exists_dfao_baseBDigit_ratLinear_of_isQuadraticIrrational β hqβ a hb₀ hc hb

/-! ### Part 4: Concrete Instantiations from `arXiv:2405.02727v1` -/

/-- Section 4.1 (`arxiv2.tex:400`): existence of a finite-state Ostrowski-alphabet DFAO computing
the base-3 digits of `√2`. -/
theorem exists_dfao_sqrtTwo_base3 :
    ∃ (C : ℕ) (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin (C + 1)) σ (Fin 3)),
      A.step A.start 0 = A.start ∧
      (∀ n : ℕ,
        IsCanonicalOstrowskiWord (Dynamics.cfPartQuotNat (Real.sqrt 2))
          ((quadIrrOstWord (Real.sqrt 2) C (3 ^ n)).map Fin.val) ∧
        ostrowskiFinWordEval (Dynamics.cfPartQuotNat (Real.sqrt 2))
          (quadIrrOstWord (Real.sqrt 2) C (3 ^ n)) = 3 ^ n ∧
        (A.output (A.eval (quadIrrOstWord (Real.sqrt 2) C (3 ^ n)))).val =
          baseBDigit 3 (Real.sqrt 2) n) := by
  rcases exists_dfao_baseBDigit_quadIrrOstWord_of_isQuadraticIrrational (Real.sqrt 2)
      Real.isQuadraticIrrational_sqrt_two 3 (by omega) with ⟨C, σ, hfin, A, hloop, _, hdet⟩
  exact ⟨C, σ, hfin, A, hloop, hdet⟩

/-- Section 5 / Table 4 (`arxiv2.tex:902`): existence of a finite-state Ostrowski-alphabet DFAO
computing the base-4 digits of the golden ratio `φ`. -/
theorem exists_dfao_phi_base4 :
    ∃ (C : ℕ) (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin (C + 1)) σ (Fin 4)),
      A.step A.start 0 = A.start ∧
      (∀ n : ℕ,
        IsCanonicalOstrowskiWord (Dynamics.cfPartQuotNat Real.goldenRatio)
          ((quadIrrOstWord Real.goldenRatio C (4 ^ n)).map Fin.val) ∧
        ostrowskiFinWordEval (Dynamics.cfPartQuotNat Real.goldenRatio)
          (quadIrrOstWord Real.goldenRatio C (4 ^ n)) = 4 ^ n ∧
        (A.output (A.eval (quadIrrOstWord Real.goldenRatio C (4 ^ n)))).val =
          baseBDigit 4 Real.goldenRatio n) := by
  have hphi : Real.IsQuadraticIrrational Real.goldenRatio := by
    have hpp : Real.IsPurelyPeriodic ((1 + Real.sqrt 5) / 2) :=
      (Real.isPurelyPeriodic_iff _).mpr ⟨1, Real.goldenRatio_isPurelyPeriodicWith_one.1⟩
    simpa [Real.goldenRatio] using hpp.isQuadraticIrrational
  rcases exists_dfao_baseBDigit_quadIrrOstWord_of_isQuadraticIrrational Real.goldenRatio
      hphi 4 (by omega) with ⟨C, σ, hfin, A, hloop, _, hdet⟩
  exact ⟨C, σ, hfin, A, hloop, hdet⟩

private theorem isPurelyPeriodic_inv_of_periodic_cfPartQuotNat {β : ℝ} (hβ : Irrational β)
    (hβ0 : 0 < β) (hβ1 : β < 1) {m : ℕ} (hm : 1 ≤ m)
    (hper : ∀ k ≥ 1, Dynamics.cfPartQuotNat β (k + m) = Dynamics.cfPartQuotNat β k) :
    Real.IsPurelyPeriodic β⁻¹ := by
  rw [Real.isPurelyPeriodic_iff]
  refine ⟨m, (Real.isPurelyPeriodicWith_def _ _).mpr ⟨hβ.inv, hm, fun n ↦ ?_⟩⟩
  rw [← one_div, ← PaperLib.Dynamics.cfPartQuot_succ_eq_one_div hβ0 hβ1 (n + m),
    ← PaperLib.Dynamics.cfPartQuot_succ_eq_one_div hβ0 hβ1 n]
  have h1 : (1 : ℤ) ≤ Dynamics.cfPartQuot β (n + m + 1) :=
    Dynamics.one_le_cfPartQuot_succ hβ (n + m)
  have h2 : (1 : ℤ) ≤ Dynamics.cfPartQuot β (n + 1) := Dynamics.one_le_cfPartQuot_succ hβ n
  have hnat : Dynamics.cfPartQuotNat β (n + m + 1) = Dynamics.cfPartQuotNat β (n + 1) := by
    rw [show n + m + 1 = (n + 1) + m by omega]; exact hper (n + 1) (by omega)
  rw [Dynamics.cfPartQuotNat_def, Dynamics.cfPartQuotNat_def] at hnat
  omega

/-- Section 4.4.2 (`PV12`): existence of a finite-state Ostrowski `β`-alphabet DFAO for
`β = (√3 - 1) / 2` computing the base-2 digits of `α = √3 + 1 = (2 + 2β) / 1`. -/
theorem exists_dfao_sqrtThreeAddOne_beta_base2 :
    let β : ℝ := (Real.sqrt 3 - 1) / 2
    ∃ (C : ℕ) (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin (C + 1)) σ (Fin 2)),
      A.step A.start 0 = A.start ∧
      (∀ n : ℕ,
        IsCanonicalOstrowskiWord (Dynamics.cfPartQuotNat β)
          ((quadIrrOstWord β C (2 ^ n)).map Fin.val) ∧
        ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) (quadIrrOstWord β C (2 ^ n)) = 2 ^ n ∧
        (A.output (A.eval (quadIrrOstWord β C (2 ^ n)))).val =
          baseBDigit 2 (Real.sqrt 3 + 1) n) := by
  set β : ℝ := (Real.sqrt 3 - 1) / 2
  have hlo : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hβ1 : β < 1 := by dsimp only [β]; linarith
  have hpp : Real.IsPurelyPeriodic β⁻¹ :=
    isPurelyPeriodic_inv_of_periodic_cfPartQuotNat irrational_sqrtThreeSubOneDivTwo
      hβ0 hβ1 (m := 2) (by omega) fun k hk ↦ by
        rw [cfPartQuotNat_sqrtThreeSubOneDivTwo, cfPartQuotNat_sqrtThreeSubOneDivTwo]
        rcases k with _ | n; · omega
        change (if (n + 2) % 2 = 0 then 2 else 1) = (if n % 2 = 0 then 2 else 1)
        rw [Nat.add_mod_right]
  have hα : Real.sqrt 3 + 1 = (((2 : ℤ) : ℝ) + ((2 : ℕ) : ℝ) * β) / ((1 : ℕ) : ℝ) := by
    simp only [β]; push_cast; ring
  rcases exists_dfao_baseBDigit_of_purelyPeriodic_ratLinear β hpp 2 (b₀ := 2) (c := 1) (b := 2)
      (by omega) (by omega) (by omega) with ⟨C, σ, hfin, A, hloop, _, hdet⟩
  rw [← hα] at hdet
  exact ⟨C, σ, hfin, A, hloop, hdet⟩

/-- Section 4.4.3 (`PV22`): existence of a finite-state Ostrowski `β`-alphabet DFAO for
`β = (√17 - 3) / 4` computing the base-2 digits of `α = (√17 + 3) / 2 = (3 + 2β) / 1`. -/
theorem exists_dfao_sqrt17AddThreeDivTwo_beta_base2 :
    let β : ℝ := (Real.sqrt 17 - 3) / 4
    ∃ (C : ℕ) (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin (C + 1)) σ (Fin 2)),
      A.step A.start 0 = A.start ∧
      (∀ n : ℕ,
        IsCanonicalOstrowskiWord (Dynamics.cfPartQuotNat β)
          ((quadIrrOstWord β C (2 ^ n)).map Fin.val) ∧
        ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) (quadIrrOstWord β C (2 ^ n)) = 2 ^ n ∧
        (A.output (A.eval (quadIrrOstWord β C (2 ^ n)))).val =
          baseBDigit 2 ((Real.sqrt 17 + 3) / 2) n) := by
  set β : ℝ := (Real.sqrt 17 - 3) / 4
  have hlo : (4 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hβ1 : β < 1 := by dsimp only [β]; linarith
  have hpp : Real.IsPurelyPeriodic β⁻¹ :=
    isPurelyPeriodic_inv_of_periodic_cfPartQuotNat irrational_cf0311
      hβ0 hβ1 (m := 3) (by omega) fun k hk ↦ by
        rw [cfPartQuotNat_cf0311, cfPartQuotNat_cf0311]
        rcases k with _ | n; · omega
        change (if (n + 3) % 3 = 0 then 3 else 1) = (if n % 3 = 0 then 3 else 1)
        rw [Nat.add_mod_right]
  have hα : (Real.sqrt 17 + 3) / 2 = (((3 : ℤ) : ℝ) + ((2 : ℕ) : ℝ) * β) / ((1 : ℕ) : ℝ) := by
    simp only [β]; push_cast; ring
  rcases exists_dfao_baseBDigit_of_purelyPeriodic_ratLinear β hpp 3 (b₀ := 2) (c := 1) (b := 2)
      (by omega) (by omega) (by omega) with ⟨C, σ, hfin, A, hloop, _, hdet⟩
  rw [← hα] at hdet
  exact ⟨C, σ, hfin, A, hloop, hdet⟩

end Papers.arxiv_2405_02727
