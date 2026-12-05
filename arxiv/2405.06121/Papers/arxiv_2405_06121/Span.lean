module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryann Cartor, Rafael G. L. D'Oliveira,
   Salim El Rouayheb, Daniel Heinlein, David Karpuk, Freeman Slaughter, Alex Sprintson, "Secure
   Distributed Matrix Multiplication with Precomputation", arXiv:2405.06121 (v3),
   https://arxiv.org/abs/2405.06121. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.06121/README.md.
-/

public import Papers.arxiv_2405_06121.Defs
public import Papers.arxiv_2405_06121.Grasp
public import Papers.arxiv_2405_06121.ServerBounds
public import PaperLib.Combinatorics.Additive.DirectSumBlock.Basic
public import PaperLib.Combinatorics.Additive.DirectSumBlock.MixedRadix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Difference-Disjoint Sets for Large $T$, Span Theory, and $s^*(4, L)$

Formalization of Section 5.2–5.3 (`sec:span`, `lem:span_bounds`, `thm:span`, `lem:deBruijn`,
`thm:span_four`, the `(4, L, 4)` bounds `minPrecompServers_4_L_4_bounds`, and the optimal
precomputation server window `minPrecompServers_window`) and Appendix Sections G–I
(`pf:span_bounds`, `pf:span`, `pf:span_four`) of `arXiv:2405.06121v3`, verified under standard
Lean axioms.
-/

public section
open PaperLib
open scoped Pointwise
namespace Papers.arxiv_2405_06121

/-! ### Optimal Integer Precomputation Server Count $\Nint(K, L, T)$ -/

/-- Minimum precomputation server count `\Nint(K, L, T)` over admissible integer degree tables. -/
noncomputable def minPrecompServers (K L T : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ A B R S : Finset ℤ,
    IsAdmissibleTable K L T A B R S ∧ admissiblePrecompServers A B R S = n}
theorem minPrecompServers_def (K L T : ℕ) :
    minPrecompServers K L T = sInf {n : ℕ | ∃ A B R S : Finset ℤ,
      IsAdmissibleTable K L T A B R S ∧ admissiblePrecompServers A B R S = n} := by
  unfold minPrecompServers; rfl

/-- Existence of an admissible `(K, L, T)` integer degree table (`1 ≤ K, L`) via
`\mathsf{GASP}_1`. -/
theorem exists_isAdmissibleTable {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ A B R S : Finset ℤ, IsAdmissibleTable K L T A B R S := by
  have hv := (gasp_isValidDegreeTable (K := K) (L := L) (T := T) (r := 1) (le_refl 1) hK).toPrecomp
  obtain ⟨hadm, _⟩ := isAdmissibleTable_of_isValidPrecompDegreeTable hK hL hv
  exact ⟨_, _, _, _, hadm⟩

/-- Upper bound on `minPrecompServers` from any admissible integer degree table. -/
theorem minPrecompServers_le_admissible {K L T : ℕ} {A B R S : Finset ℤ}
    (hadm : IsAdmissibleTable K L T A B R S) :
    minPrecompServers K L T ≤ admissiblePrecompServers A B R S :=
  Nat.sInf_le ⟨A, B, R, S, hadm, rfl⟩

/-- Upper bound on `minPrecompServers` from any valid precomputation degree table (`1 ≤ K, L`). -/
theorem minPrecompServers_le_precompServerCount {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    minPrecompServers K L T ≤ precompServerCount αI αR βI βR := by
  obtain ⟨hadm, hcount⟩ := isAdmissibleTable_of_isValidPrecompDegreeTable hK hL hvalid
  rw [← hcount]; exact minPrecompServers_le_admissible hadm

/-- Attainment of `minPrecompServers K L T` by an admissible integer degree table (`1 ≤ K, L`). -/
theorem exists_minPrecompServers_admissible {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ A B R S : Finset ℤ, IsAdmissibleTable K L T A B R S ∧
      admissiblePrecompServers A B R S = minPrecompServers K L T := by
  obtain ⟨A, B, R, S, hadm⟩ := exists_isAdmissibleTable (T := T) hK hL
  exact (Nat.sInf_mem ⟨admissiblePrecompServers A B R S, A, B, R, S, hadm, rfl⟩ :
    minPrecompServers K L T ∈ _)

private lemma exists_minPrecompServers_validTable {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ),
      IsValidPrecompDegreeTable αI αR βI βR ∧
      precompServerCount αI αR βI βR = minPrecompServers K L T := by
  obtain ⟨_, _, _, _, hadm, hcount⟩ := exists_minPrecompServers_admissible (T := T) hK hL
  obtain ⟨hvalid, hcnt⟩ := isValidPrecompDegreeTable_of_isAdmissibleTable hadm
  exact ⟨_, _, _, _, hvalid, hcnt.trans hcount⟩

/-- First information-theoretic lower bound on `minPrecompServers` (`1 ≤ K, L, T`). -/
theorem minPrecompServers_ge_bound_one {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    K * L + max K L + T - 1 ≤ minPrecompServers K L T := by
  obtain ⟨_, _, _, _, hvalid, hcount⟩ := exists_minPrecompServers_validTable (T := T) hK hL
  rw [← hcount]; exact precompBound_one hK hL hT hvalid

/-- Second information-theoretic lower bound on `minPrecompServers` (`2 ≤ min K (min L T)`). -/
theorem minPrecompServers_ge_bound_two {K L T : ℕ} (h2 : 2 ≤ min K (min L T)) :
    K * L + max K L + T ≤ minPrecompServers K L T := by
  have hK : 1 ≤ K := by omega
  have hL : 1 ≤ L := by omega
  have hT : 1 ≤ T := by omega
  obtain ⟨_, _, _, _, hvalid, hcount⟩ := exists_minPrecompServers_validTable (T := T) hK hL
  rw [← hcount]; exact precompBound_two hK hL hT h2 hvalid

/-- Third information-theoretic lower bound on `minPrecompServers` (`1 ≤ m ≤ T`). -/
theorem minPrecompServers_ge_bound_three {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    {m : ℕ} (hm1 : 1 ≤ m) (hmT : m ≤ T) :
    K * L + K + L + T + m - 2 - m * min K (min L T) ≤ minPrecompServers K L T := by
  obtain ⟨_, _, _, _, hvalid, hcount⟩ := exists_minPrecompServers_validTable (T := T) hK hL
  rw [← hcount]; exact precompBound_three hK hL hT hvalid hm1 hmT

/-! ### Translation Normalization, Span, and Minimum Span $s^*(K, L)$ -/

/-- Translation normalization `\widehat{X} = X - \min\{X\}` (and `∅` when `X = ∅`). -/
def normalizeFinset (X : Finset ℤ) : Finset ℤ :=
  if h : X.Nonempty then X.image (· - X.min' h) else ∅
theorem normalizeFinset_def (X : Finset ℤ) :
    normalizeFinset X = if h : X.Nonempty then X.image (· - X.min' h) else ∅ := by
  unfold normalizeFinset; rfl

/-- Cardinality is preserved under `normalizeFinset`. -/
@[simp] theorem card_normalizeFinset (X : Finset ℤ) : (normalizeFinset X).card = X.card := by
  rw [normalizeFinset_def]; by_cases h : X.Nonempty <;> simp only [h, ↓reduceDIte]
  · exact Finset.card_image_of_injective X sub_left_injective
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]

/-- `normalizeFinset X` is nonempty iff `X` is nonempty. -/
@[simp] theorem normalizeFinset_nonempty_iff {X : Finset ℤ} :
    (normalizeFinset X).Nonempty ↔ X.Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, card_normalizeFinset]

/-- Every nonempty set satisfies `0 ∈ normalizeFinset X`. -/
theorem zero_mem_normalizeFinset {X : Finset ℤ} (hX : X.Nonempty) :
    (0 : ℤ) ∈ normalizeFinset X := by
  rw [normalizeFinset_def]; simp only [hX, ↓reduceDIte]
  exact Finset.mem_image.mpr ⟨X.min' hX, Finset.min'_mem X hX, sub_self _⟩

/-- Every element of `normalizeFinset X` is nonnegative. -/
theorem normalizeFinset_nonneg {X : Finset ℤ} {x : ℤ} (hx : x ∈ normalizeFinset X) : 0 ≤ x := by
  rw [normalizeFinset_def] at hx; by_cases h : X.Nonempty <;> simp only [h, ↓reduceDIte] at hx
  · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; have := Finset.min'_le X y hy; omega
  · simp at hx

/-- If `0 ∈ X` and `X` is nonnegative, then `normalizeFinset X = X`. -/
theorem normalizeFinset_eq_self {X : Finset ℤ} (hX0 : (0 : ℤ) ∈ X) (hXnn : ∀ x ∈ X, 0 ≤ x) :
    normalizeFinset X = X := by
  have hX : X.Nonempty := ⟨0, hX0⟩
  have hmin : X.min' hX = 0 :=
    le_antisymm (Finset.min'_le X 0 hX0) (hXnn (X.min' hX) (Finset.min'_mem X hX))
  rw [normalizeFinset_def]; simp only [hX, ↓reduceDIte, hmin, sub_zero, Finset.image_id']

private lemma sub_self_normalizeFinset (X : Finset ℤ) :
    normalizeFinset X - normalizeFinset X = X - X := by
  rw [normalizeFinset_def]; by_cases h : X.Nonempty <;> simp only [h, ↓reduceDIte]
  · ext z; simp only [Finset.mem_sub, Finset.mem_image]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x, hx, y, hy, by ring⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x - X.min' h, ⟨x, hx, rfl⟩, y - X.min' h, ⟨y, hy, rfl⟩, by ring⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.empty_sub]

/-- Difference-disjointness is invariant under `normalizeFinset`. -/
theorem diffDisjoint_normalizeFinset (P Q : Finset ℤ) :
    diffDisjoint (normalizeFinset P) (normalizeFinset Q) ↔ diffDisjoint P Q := by
  simp only [diffDisjoint_iff, sub_self_normalizeFinset]

/-- Symmetry of `diffDisjoint`. -/
theorem diffDisjoint_comm (P Q : Finset ℤ) : diffDisjoint P Q ↔ diffDisjoint Q P := by
  simp only [diffDisjoint_iff, Finset.inter_comm]

/-- Span `\max\{\widehat{P} \cup \widehat{Q}\}` of two finite integer sets (`0` if empty). -/
def finsetPairSpan (P Q : Finset ℤ) : ℕ :=
  if h : (normalizeFinset P ∪ normalizeFinset Q).Nonempty then
    ((normalizeFinset P ∪ normalizeFinset Q).max' h).toNat
  else 0
theorem finsetPairSpan_def (P Q : Finset ℤ) :
    finsetPairSpan P Q = if h : (normalizeFinset P ∪ normalizeFinset Q).Nonempty then
      ((normalizeFinset P ∪ normalizeFinset Q).max' h).toNat else 0 := by
  unfold finsetPairSpan; rfl

/-- Symmetry of `finsetPairSpan`. -/
theorem finsetPairSpan_comm (P Q : Finset ℤ) : finsetPairSpan P Q = finsetPairSpan Q P := by
  simp only [finsetPairSpan_def, Finset.union_comm]

/-- Elements of `normalizeFinset P ∪ normalizeFinset Q` are bounded by `finsetPairSpan P Q`. -/
theorem le_finsetPairSpan_of_mem {P Q : Finset ℤ} {x : ℤ}
    (hx : x ∈ normalizeFinset P ∪ normalizeFinset Q) : x ≤ (finsetPairSpan P Q : ℤ) := by
  have hne : (normalizeFinset P ∪ normalizeFinset Q).Nonempty := ⟨x, hx⟩
  rw [finsetPairSpan_def]; simp only [hne, ↓reduceDIte]
  have hm : 0 ≤ (normalizeFinset P ∪ normalizeFinset Q).max' hne := by
    rcases Finset.mem_union.mp (Finset.max'_mem _ hne) with hm | hm <;>
      exact normalizeFinset_nonneg hm
  have hxle := Finset.le_max' _ x hx; omega

/-- For normalized sets `P, Q`, `finsetPairSpan P Q = ((P ∪ Q).max' ...).toNat`. -/
theorem finsetPairSpan_eq_max'_toNat {P Q : Finset ℤ} (hP0 : (0 : ℤ) ∈ P) (hQ0 : (0 : ℤ) ∈ Q)
    (hPnn : ∀ p ∈ P, 0 ≤ p) (hQnn : ∀ q ∈ Q, 0 ≤ q) :
    finsetPairSpan P Q = ((P ∪ Q).max' ⟨0, Finset.mem_union_left Q hP0⟩).toNat := by
  have hne : (P ∪ Q).Nonempty := ⟨0, Finset.mem_union_left Q hP0⟩
  rw [finsetPairSpan_def, normalizeFinset_eq_self hP0 hPnn, normalizeFinset_eq_self hQ0 hQnn]
  simp only [hne, ↓reduceDIte]

/-- Minimum span `s^*(K, L)` over difference-disjoint pairs `(P, Q)` with `|P| = K, |Q| = L`. -/
noncomputable def minSpan (K L : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ P Q : Finset ℤ, P.card = K ∧ Q.card = L ∧
    diffDisjoint P Q ∧ finsetPairSpan P Q = n}
theorem minSpan_def (K L : ℕ) :
    minSpan K L = sInf {n : ℕ | ∃ P Q : Finset ℤ, P.card = K ∧ Q.card = L ∧
      diffDisjoint P Q ∧ finsetPairSpan P Q = n} := by
  unfold minSpan; rfl

/-- Upper bound on `minSpan K L` from any difference-disjoint pair of sizes `(K, L)`. -/
theorem minSpan_le {K L : ℕ} {P Q : Finset ℤ} (hP : P.card = K) (hQ : Q.card = L)
    (hdiff : diffDisjoint P Q) : minSpan K L ≤ finsetPairSpan P Q :=
  Nat.sInf_le ⟨P, Q, hP, hQ, hdiff, rfl⟩

/-- Upper bound on `minSpan K L` from a normalized difference-disjoint pair bounded by `s`. -/
theorem minSpan_le_of_normalized {K L s : ℕ} {P Q : Finset ℤ} (hP : P.card = K) (hQ : Q.card = L)
    (hP0 : (0 : ℤ) ∈ P) (hQ0 : (0 : ℤ) ∈ Q) (hPnn : ∀ p ∈ P, 0 ≤ p) (hQnn : ∀ q ∈ Q, 0 ≤ q)
    (hdiff : diffDisjoint P Q) (hs : ∀ x ∈ P ∪ Q, x ≤ (s : ℤ)) : minSpan K L ≤ s := by
  have hle := minSpan_le hP hQ hdiff
  rw [finsetPairSpan_eq_max'_toNat hP0 hQ0 hPnn hQnn] at hle
  have hmax : (P ∪ Q).max' ⟨0, Finset.mem_union_left Q hP0⟩ ≤ (s : ℤ) :=
    Finset.max'_le _ _ _ hs
  omega

private lemma exists_diffDisjoint_pair {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ P Q : Finset ℤ, P.card = K ∧ Q.card = L ∧ diffDisjoint P Q := by
  refine ⟨(Finset.range K).image (fun k : ℕ ↦ (k : ℤ)),
    (Finset.range L).image (fun ℓ : ℕ ↦ (K : ℤ) * ℓ), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  · rw [Finset.card_image_of_injective _ (fun x y h ↦ by
      have : (K : ℤ) ≠ 0 := by omega
      exact_mod_cast mul_left_cancel₀ this h), Finset.card_range]
  · rw [diffDisjoint_iff]; ext z
    simp only [Finset.mem_inter, Finset.mem_sub, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, ⟨k₁, _, rfl⟩, _, ⟨k₂, _, rfl⟩, h1⟩, ⟨_, ⟨ℓ₁, _, rfl⟩, _, ⟨ℓ₂, _, rfl⟩, h2⟩⟩
      have hd : (K : ℤ) * ((ℓ₁ : ℤ) - ℓ₂) = (k₁ : ℤ) - k₂ := by linarith
      have h0 : (ℓ₁ : ℤ) - ℓ₂ = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (K : ℤ) * ((ℓ₁ : ℤ) - ℓ₂) ≤ -(K : ℤ) := by nlinarith
          omega
        · have : (K : ℤ) ≤ (K : ℤ) * ((ℓ₁ : ℤ) - ℓ₂) := by nlinarith
          omega
      rw [h0, mul_zero] at hd; linarith
    · rintro rfl
      exact ⟨⟨0, ⟨0, hK, by simp⟩, 0, ⟨0, hK, by simp⟩, sub_zero 0⟩,
        ⟨0, ⟨0, hL, by simp⟩, 0, ⟨0, hL, by simp⟩, sub_zero 0⟩⟩

/-- Existence of a normalized difference-disjoint pair attaining `minSpan K L` (`1 ≤ K, L`). -/
theorem exists_minSpan_normalized {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ P Q : Finset ℤ, P.card = K ∧ Q.card = L ∧ (0 : ℤ) ∈ P ∧ (0 : ℤ) ∈ Q ∧
      (∀ p ∈ P, 0 ≤ p) ∧ (∀ q ∈ Q, 0 ≤ q) ∧ diffDisjoint P Q ∧
      finsetPairSpan P Q = minSpan K L := by
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hdiff₀⟩ := exists_diffDisjoint_pair hK hL
  have hmem : minSpan K L ∈ {n : ℕ | ∃ P Q : Finset ℤ, P.card = K ∧ Q.card = L ∧
      diffDisjoint P Q ∧ finsetPairSpan P Q = n} :=
    Nat.sInf_mem ⟨finsetPairSpan P₀ Q₀, P₀, Q₀, hP₀, hQ₀, hdiff₀, rfl⟩
  rcases hmem with ⟨P₁, Q₁, hP₁, hQ₁, hdiff₁, hspan₁⟩
  have hP₁_ne : P₁.Nonempty := Finset.card_pos.mp (by omega)
  have hQ₁_ne : Q₁.Nonempty := Finset.card_pos.mp (by omega)
  have hne : (normalizeFinset P₁ ∪ normalizeFinset Q₁).Nonempty :=
    ⟨0, Finset.mem_union_left _ (zero_mem_normalizeFinset hP₁_ne)⟩
  refine ⟨normalizeFinset P₁, normalizeFinset Q₁, by simpa using hP₁, by simpa using hQ₁,
    zero_mem_normalizeFinset hP₁_ne, zero_mem_normalizeFinset hQ₁_ne,
    fun _ hp ↦ normalizeFinset_nonneg hp, fun _ hq ↦ normalizeFinset_nonneg hq,
    (diffDisjoint_normalizeFinset P₁ Q₁).mpr hdiff₁, ?_⟩
  rw [← hspan₁, finsetPairSpan_eq_max'_toNat (zero_mem_normalizeFinset hP₁_ne)
    (zero_mem_normalizeFinset hQ₁_ne) (fun _ h ↦ normalizeFinset_nonneg h)
    (fun _ h ↦ normalizeFinset_nonneg h), finsetPairSpan_def]
  simp only [hne, ↓reduceDIte]

/-- Symmetry `s^*(K, L) = s^*(L, K)`. -/
theorem minSpan_comm (K L : ℕ) : minSpan K L = minSpan L K := by
  simp only [minSpan_def]; congr 1; ext n; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨P, Q, hP, hQ, hdiff, hspan⟩
    exact ⟨Q, P, hQ, hP, (diffDisjoint_comm P Q).mp hdiff, (finsetPairSpan_comm Q P).trans hspan⟩
  · rintro ⟨Q, P, hQ, hP, hdiff, hspan⟩
    exact ⟨P, Q, hP, hQ, (diffDisjoint_comm Q P).mp hdiff, (finsetPairSpan_comm P Q).trans hspan⟩

/-! ### Bounds on $s^*(K, L)$ (`lem:span_bounds`) -/

/-- Upper bound function `\sigma(K, L)` from `lem:span_bounds`. -/
def sigmaUpperBound (K L : ℕ) : ℕ :=
  min ((K - 1) * ((L + 1) / 2) + L - 1) ((L - 1) * ((K + 1) / 2) + K - 1)
theorem sigmaUpperBound_def (K L : ℕ) :
    sigmaUpperBound K L =
      min ((K - 1) * ((L + 1) / 2) + L - 1) ((L - 1) * ((K + 1) / 2) + K - 1) := by
  unfold sigmaUpperBound; rfl

/-- Equivalence `(K * L) / 2 = ⌈(KL - 1) / 2⌉` relating `ℕ` floor division to the paper's real
ceiling formula. -/
theorem nat_div_two_eq_ceil_half (K L : ℕ) :
    ((K * L / 2 : ℕ) : ℤ) = ⌈((K : ℝ) * L - 1) / 2⌉ := by
  rw [eq_comm, Int.ceil_eq_iff]
  have hr1 : (2 : ℝ) * ((K * L / 2 : ℕ) : ℤ) ≤ (K : ℝ) * L := by
    exact_mod_cast Nat.mul_div_le (K * L) 2
  have hr2 : (K : ℝ) * L ≤ (2 : ℝ) * ((K * L / 2 : ℕ) : ℤ) + 1 := by
    exact_mod_cast (by omega : K * L ≤ 2 * (K * L / 2) + 1)
  constructor <;> linarith

/-- Explicit split pair from `lem:span_bounds`: `P = a · [0 : K - 1]` and
`Q = [0 : a - 1] ∪ (aK + [0 : L - a - 1])` (`a = ⌈L / 2⌉`) are normalized, difference-disjoint,
of sizes `(K, L)`, and bounded by `(K - 1) * a + L - 1`. -/
theorem splitPair_diffDisjoint {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    let a := (L + 1) / 2
    let P : Finset ℤ := (Finset.range K).image (fun k : ℕ ↦ (a : ℤ) * k)
    let Q : Finset ℤ := Finset.Icc (0 : ℤ) ((a : ℤ) - 1) ∪
      Finset.Icc ((a : ℤ) * (K : ℤ)) ((a : ℤ) * (K : ℤ) + ((L - a : ℕ) : ℤ) - 1)
    P.card = K ∧ Q.card = L ∧ (0 : ℤ) ∈ P ∧ (0 : ℤ) ∈ Q ∧
      (∀ p ∈ P, 0 ≤ p) ∧ (∀ q ∈ Q, 0 ≤ q) ∧ diffDisjoint P Q ∧
      (∀ x ∈ P ∪ Q, x ≤ (((K - 1) * a + L - 1 : ℕ) : ℤ)) := by
  intro a P Q
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have haL : a ≤ L := by dsimp [a]; omega
  have hLa_le : L - a ≤ a := by dsimp [a]; omega
  have hQdisj : Disjoint (Finset.Icc (0 : ℤ) ((a : ℤ) - 1))
      (Finset.Icc ((a : ℤ) * (K : ℤ)) ((a : ℤ) * (K : ℤ) + ((L - a : ℕ) : ℤ) - 1)) := by
    rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_Icc] at h1 h2
    have haK : (a : ℤ) ≤ (a : ℤ) * K := by exact_mod_cast Nat.le_mul_of_pos_right a hK
    omega
  have hPcard : P.card = K := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by
      have : (a : ℤ) ≠ 0 := by omega
      exact_mod_cast mul_left_cancel₀ this h), Finset.card_range]
  have hQcard : Q.card = L := by
    dsimp [Q]; rw [Finset.card_union_of_disjoint hQdisj, Int.card_Icc, Int.card_Icc]; omega
  have hP0 : (0 : ℤ) ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hK, by simp⟩
  have hQ0 : (0 : ℤ) ∈ Q := Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hPnn : ∀ p ∈ P, 0 ≤ p := fun _ hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩; positivity
  have hQnn : ∀ q ∈ Q, 0 ≤ q := fun _ hq ↦ by
    rcases Finset.mem_union.mp hq with hq | hq
    · exact (Finset.mem_Icc.mp hq).1
    · have := (Finset.mem_Icc.mp hq).1; have : (0 : ℤ) ≤ (a : ℤ) * K := by positivity
      omega
  have hdiff : diffDisjoint P Q := by
    rw [diffDisjoint_iff]; ext z
    simp only [Finset.mem_inter, Finset.mem_sub, Finset.mem_singleton]; constructor
    · rintro ⟨⟨p₁, hp₁, p₂, hp₂, hzp⟩, ⟨q₁, hq₁, q₂, hq₂, hzq⟩⟩
      rcases Finset.mem_image.mp hp₁ with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨k₂, hk₂, rfl⟩
      rw [Finset.mem_range] at hk₁ hk₂; set d : ℤ := (k₁ : ℤ) - k₂
      have hz_eq : z = (a : ℤ) * d := by dsimp [d]; linarith
      have hd_bd : -((K : ℤ) - 1) ≤ d ∧ d ≤ (K : ℤ) - 1 := by dsimp [d]; omega
      have hmul_lo : -((a : ℤ) * ((K : ℤ) - 1)) ≤ z := by rw [hz_eq]; nlinarith
      have hmul_hi : z ≤ (a : ℤ) * ((K : ℤ) - 1) := by rw [hz_eq]; nlinarith
      have hsmall : -(a : ℤ) < z → z < (a : ℤ) → z = 0 := fun hlo hhi ↦ by
        by_contra hz0; have hd0 : d ≠ 0 := fun h ↦ hz0 (by rw [hz_eq, h, mul_zero])
        rcases lt_or_gt_of_ne hd0 with hdlt | hdgt
        · have : (a : ℤ) * d ≤ -(a : ℤ) := by nlinarith
          omega
        · have : (a : ℤ) ≤ (a : ℤ) * d := by nlinarith
          omega
      rcases Finset.mem_union.mp hq₁ with hq1 | hq1 <;>
        rcases Finset.mem_union.mp hq₂ with hq2 | hq2 <;> simp only [Finset.mem_Icc] at hq1 hq2
      · exact hsmall (by omega) (by omega)
      · have : z ≤ -((a : ℤ) * ((K : ℤ) - 1) + 1) := by linarith
        omega
      · have : (a : ℤ) * ((K : ℤ) - 1) + 1 ≤ z := by linarith
        omega
      · exact hsmall (by omega) (by omega)
    · rintro rfl; exact ⟨⟨0, hP0, 0, hP0, sub_zero 0⟩, ⟨0, hQ0, 0, hQ0, sub_zero 0⟩⟩
  have hbd : ∀ x ∈ P ∪ Q, x ≤ (((K - 1) * a + L - 1 : ℕ) : ℤ) := by
    have hKL1 : 1 ≤ (K - 1) * a + L := by omega
    have hK1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
    have hLa : ((L - a : ℕ) : ℤ) = (L : ℤ) - a := by omega
    have hmul : (((K - 1) * a + L - 1 : ℕ) : ℤ) = ((K : ℤ) - 1) * a + L - 1 := by
      rw [Nat.cast_sub hKL1, Nat.cast_add, Nat.cast_mul, hK1, Nat.cast_one]
    have hpos_Ka : 0 ≤ ((K : ℤ) - 1) * a :=
      mul_nonneg (by omega : (0 : ℤ) ≤ (K : ℤ) - 1) (by positivity)
    have haL_int : (a : ℤ) ≤ L := by exact_mod_cast haL
    intro x hx; rw [hmul]; rcases Finset.mem_union.mp hx with hxP | hxQ
    · rcases Finset.mem_image.mp hxP with ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk
      have : (a : ℤ) * k ≤ (a : ℤ) * ((K : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith
    · rcases Finset.mem_union.mp hxQ with hq | hq <;> simp only [Finset.mem_Icc] at hq <;>
        [linarith; nlinarith]
  exact ⟨hPcard, hQcard, hP0, hQ0, hPnn, hQnn, hdiff, hbd⟩

/-- Lemma (`lem:span_bounds`): `max (K + L - 2) ((K * L) / 2) ≤ minSpan K L ≤ sigmaUpperBound K L`
for all `K, L ≥ 1`. -/
theorem span_bounds {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    max (K + L - 2) ((K * L) / 2) ≤ minSpan K L ∧ minSpan K L ≤ sigmaUpperBound K L := by
  constructor
  · obtain ⟨P, Q, hP, hQ, hP0, hQ0, hPnn, hQnn, hdiff, hspan⟩ := exists_minSpan_normalized hK hL
    set d := minSpan K L
    have hd_bd : ∀ x ∈ P ∪ Q, 0 ≤ x ∧ x ≤ (d : ℤ) := fun x hx ↦ ⟨by
      rcases Finset.mem_union.mp hx with h | h <;> [exact hPnn x h; exact hQnn x h], by
      rw [← hspan]; apply le_finsetPairSpan_of_mem
      rwa [normalizeFinset_eq_self hP0 hPnn, normalizeFinset_eq_self hQ0 hQnn]⟩
    have hlo1 : K + L - 2 ≤ d := by
      set Ppos := P.erase 0; set Qpos := Q.erase 0
      have hdisj : Disjoint Ppos Qpos := Finset.disjoint_left.mpr fun z hzP hzQ ↦ by
        rcases Finset.mem_erase.mp hzP with ⟨hz0, hzP'⟩
        have hz_inter : z ∈ (P - P) ∩ (Q - Q) :=
          Finset.mem_inter.mpr ⟨Finset.mem_sub.mpr ⟨z, hzP', 0, hP0, sub_zero z⟩,
            Finset.mem_sub.mpr ⟨z, (Finset.mem_erase.mp hzQ).2, 0, hQ0, sub_zero z⟩⟩
        rw [(diffDisjoint_iff P Q).mp hdiff, Finset.mem_singleton] at hz_inter; exact hz0 hz_inter
      have hsub : Ppos ∪ Qpos ⊆ Finset.Icc (1 : ℤ) (d : ℤ) := fun z hz ↦ by
        rcases Finset.mem_union.mp hz with hzP | hzQ
        · rcases Finset.mem_erase.mp hzP with ⟨hz0, hzP'⟩
          have := hd_bd z (Finset.mem_union_left Q hzP')
          exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        · rcases Finset.mem_erase.mp hzQ with ⟨hz0, hzQ'⟩
          have := hd_bd z (Finset.mem_union_right P hzQ')
          exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hP0,
        Finset.card_erase_of_mem hQ0, hP, hQ, Int.card_Icc] at hcard; omega
    have hlo2 : (K * L) / 2 ≤ d := by
      have hPQ_card : (P + Q).card = K * L := by
        rw [(diffDisjoint_iff_card_add_eq ⟨0, hP0⟩ ⟨0, hQ0⟩).mp hdiff, hP, hQ]
      have hsub : P + Q ⊆ Finset.Icc (0 : ℤ) (2 * (d : ℤ)) := fun z hz ↦ by
        rcases Finset.mem_add.mp hz with ⟨p, hp, q, hq, rfl⟩
        have := hd_bd p (Finset.mem_union_left Q hp)
        have := hd_bd q (Finset.mem_union_right P hq)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard := Finset.card_le_card hsub; rw [hPQ_card, Int.card_Icc] at hcard; omega
    exact max_le hlo1 hlo2
  · rw [sigmaUpperBound_def]; refine le_min ?_ ?_
    · obtain ⟨hP, hQ, hP0, hQ0, hPnn, hQnn, hdiff, hbd⟩ := splitPair_diffDisjoint hK hL
      exact minSpan_le_of_normalized hP hQ hP0 hQ0 hPnn hQnn hdiff hbd
    · rw [minSpan_comm]
      obtain ⟨hP, hQ, hP0, hQ0, hPnn, hQnn, hdiff, hbd⟩ := splitPair_diffDisjoint hL hK
      exact minSpan_le_of_normalized hP hQ hP0 hQ0 hPnn hQnn hdiff hbd

/-! ### Span Construction (`thm:span`) and Upper Bound on $\Nint(K, L, T)$ -/

private lemma union_add_Icc_eq_biUnion {U : Finset ℤ} {T : ℕ} :
    U + Finset.Icc (0 : ℤ) ((T : ℤ) - 1) = (Finset.univ : Finset (Fin U.card)).biUnion (fun i ↦
      Finset.Icc (U.orderEmbOfFin rfl i) (U.orderEmbOfFin rfl i + (T : ℤ) - 1)) := by
  ext z; simp only [Finset.mem_add, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, t, ⟨_, _⟩, rfl⟩
    rcases (U.range_orderEmbOfFin rfl ▸ hx : x ∈ Set.range (U.orderEmbOfFin rfl)) with ⟨i, rfl⟩
    exact ⟨i, by omega, by omega⟩
  · rintro ⟨i, _, _⟩
    exact ⟨U.orderEmbOfFin rfl i, U.orderEmbOfFin_mem rfl i,
      z - U.orderEmbOfFin rfl i, ⟨by omega, by omega⟩, by ring⟩

private lemma card_prefix_interval_union {U : Finset ℤ} {T : ℕ} (hT : 1 ≤ T) :
    ∀ k (hk : k < U.card),
      ((Finset.range (k + 1)).biUnion (fun i ↦
        if hi : i < U.card then Finset.Icc (U.orderEmbOfFin rfl ⟨i, hi⟩)
          (U.orderEmbOfFin rfl ⟨i, hi⟩ + (T : ℤ) - 1) else ∅)).card =
      T + ∑ i : Fin k, min T (U.orderEmbOfFin rfl ⟨i.1 + 1, by have := i.2; omega⟩ -
        U.orderEmbOfFin rfl ⟨i.1, by have := i.2; omega⟩).toNat := by
  intro k; induction k with
  | zero =>
    intro hk; rw [Nat.zero_add, Finset.range_one, Finset.singleton_biUnion]
    split_ifs; rw [Int.card_Icc, Finset.univ_eq_empty, Finset.sum_empty, add_zero]; omega
  | succ k ih =>
    intro hk1
    have hk : k < U.card := by omega
    set u := U.orderEmbOfFin rfl
    set S : Finset ℤ := (Finset.range (k + 1)).biUnion (fun i ↦
      if hi : i < U.card then Finset.Icc (u ⟨i, hi⟩) (u ⟨i, hi⟩ + (T : ℤ) - 1) else ∅)
    set J : Finset ℤ := Finset.Icc (u ⟨k + 1, hk1⟩) (u ⟨k + 1, hk1⟩ + (T : ℤ) - 1)
    have hsplit : (Finset.range (k + 1 + 1)).biUnion (fun i ↦
        if hi : i < U.card then Finset.Icc (u ⟨i, hi⟩) (u ⟨i, hi⟩ + (T : ℤ) - 1) else ∅) =
        S ∪ J := by
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      simp only [S, J, hk1, ↓reduceDIte]
    have hu_lt : u ⟨k, hk⟩ < u ⟨k + 1, hk1⟩ := u.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hsdiff : J \ S = Finset.Icc (max (u ⟨k + 1, hk1⟩) (u ⟨k, hk⟩ + (T : ℤ)))
        (u ⟨k + 1, hk1⟩ + (T : ℤ) - 1) := by
      ext z; simp only [J, S, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hnot⟩; refine ⟨max_le_iff.mpr ⟨hlo, ?_⟩, hhi⟩
        by_contra hlt; apply hnot
        exact ⟨k, by omega, by simp only [hk, ↓reduceDIte, Finset.mem_Icc]; omega⟩
      · rintro ⟨hlo, hhi⟩; rw [max_le_iff] at hlo; refine ⟨⟨hlo.1, hhi⟩, ?_⟩
        rintro ⟨i, hik, hz_in⟩; have hi : i < U.card := by omega
        simp only [hi, ↓reduceDIte, Finset.mem_Icc] at hz_in
        have := u.monotone (Fin.mk_le_mk.mpr (by omega) : ⟨i, hi⟩ ≤ ⟨k, hk⟩); omega
    have hcard_sdiff : (J \ S).card = min T (u ⟨k + 1, hk1⟩ - u ⟨k, hk⟩).toNat := by
      rw [hsdiff, Int.card_Icc]
      by_cases hgap : u ⟨k + 1, hk1⟩ ≤ u ⟨k, hk⟩ + (T : ℤ)
      · rw [max_eq_right hgap, Nat.min_eq_right (by omega)]; omega
      · rw [max_eq_left (by omega), Nat.min_eq_left (by omega)]; omega
    rw [hsplit, ← Finset.union_sdiff_self_eq_union,
      Finset.card_union_of_disjoint disjoint_sdiff_self_right, ih hk, hcard_sdiff,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; ring_nf

private lemma telescoping_orderEmb_diff {U : Finset ℤ} :
    ∀ k (hk : k < U.card),
      ∑ i : Fin k, (U.orderEmbOfFin rfl ⟨i.1 + 1, by have := i.2; omega⟩ -
        U.orderEmbOfFin rfl ⟨i.1, by have := i.2; omega⟩).toNat =
      (U.orderEmbOfFin rfl ⟨k, hk⟩ - U.orderEmbOfFin rfl ⟨0, by omega⟩).toNat := by
  intro k; induction k with
  | zero => intro hk; simp
  | succ k ih =>
    intro hk1
    have hk : k < U.card := by omega
    set u := U.orderEmbOfFin rfl
    have h0k := u.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k) : ⟨0, by omega⟩ ≤ ⟨k, hk⟩)
    have hkk1 := u.strictMono (Fin.mk_lt_mk.mpr (by omega) : ⟨k, hk⟩ < ⟨k + 1, hk1⟩)
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih hk]; omega

/-- Theorem (`thm:span`): normalized difference-disjoint sets `P, Q ⊆ [0 : s]` yield a valid
common-interval degree table for every `T ≥ 1` and `c > 2s`, with active precomputation server
count `KL + W ≤ KL + s + T`, exact gap-sum formula for `W`, and equality `W = s + T` when all
consecutive gaps of `P ∪ Q` are at most `T`. -/
theorem span_construction {K L T : ℕ} (hT : 1 ≤ T)
    {P Q : Finset ℤ} (hP : P.card = K) (hQ : Q.card = L)
    (hP0 : (0 : ℤ) ∈ P) (hQ0 : (0 : ℤ) ∈ Q)
    (hPnn : ∀ p ∈ P, 0 ≤ p) (hQnn : ∀ q ∈ Q, 0 ≤ q) (hdiff : diffDisjoint P Q)
    {c : ℤ} (hc : 2 * ((P ∪ Q).max' ⟨0, Finset.mem_union_left Q hP0⟩) < c) :
    let U := P ∪ Q
    let s := (U.max' ⟨0, Finset.mem_union_left Q hP0⟩).toNat
    let W := (U + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)).card
    let u := U.orderEmbOfFin rfl
    IsValidDegreeTable (finsetMap hP) (graspCommonBetaR T c) (finsetMap hQ) (graspCommonBetaR T c) ∧
    precompServerCount (finsetMap hP) (graspCommonBetaR T c) (finsetMap hQ)
      (graspCommonBetaR T c) = K * L + W ∧
    W ≤ s + T ∧
    W = T + ∑ i : Fin (U.card - 1),
      min T (u ⟨i.1 + 1, by have := i.2; omega⟩ - u ⟨i.1, by have := i.2; omega⟩).toNat ∧
    ((∀ i : Fin (U.card - 1),
      u ⟨i.1 + 1, by have := i.2; omega⟩ - u ⟨i.1, by have := i.2; omega⟩ ≤ (T : ℤ)) →
      W = s + T) := by
  intro U s W u
  have hU0 : (0 : ℤ) ∈ U := Finset.mem_union_left Q hP0
  have hU : U.Nonempty := ⟨0, hU0⟩
  have hUnn : ∀ x ∈ U, 0 ≤ x := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxP | hxQ <;> [exact hPnn x hxP; exact hQnn x hxQ]
  have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hU
  have hPQ : (P + Q).card = K * L := by
    rw [(diffDisjoint_iff_card_add_eq ⟨0, hP0⟩ ⟨0, hQ0⟩).mp hdiff, hP, hQ]
  have hc' : P.max' ⟨0, hP0⟩ + Q.max' ⟨0, hQ0⟩ < c := by
    have hp := Finset.max'_subset ⟨0, hP0⟩ (Finset.subset_union_left : P ⊆ U)
    have hq := Finset.max'_subset ⟨0, hQ0⟩ (Finset.subset_union_right : Q ⊆ U)
    omega
  have hvalid := graspCommon_isValidDegreeTable (T := T) hP hQ hP0 hQ0 hPnn hQnn hPQ hc'
  have hcount : precompServerCount (finsetMap hP) (graspCommonBetaR T c) (finsetMap hQ)
      (graspCommonBetaR T c) = K * L + W := by
    rw [graspCommon_precompServerCount hP hQ hP0 hQ0 hPnn hQnn hPQ hc']
    dsimp [W, U]; rw [Finset.union_add]
  have hW_eq_biUnion : U + Finset.Icc (0 : ℤ) ((T : ℤ) - 1) =
      (Finset.range (U.card - 1 + 1)).biUnion (fun i ↦
        if hi : i < U.card then Finset.Icc (u ⟨i, hi⟩) (u ⟨i, hi⟩ + (T : ℤ) - 1) else ∅) := by
    rw [union_add_Icc_eq_biUnion, Nat.sub_add_cancel hUpos]; ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range]; constructor
    · rintro ⟨i, hz⟩; exact ⟨i.1, i.2, by simpa [i.2] using hz⟩
    · rintro ⟨i, hi, hz⟩; simp only [hi, ↓reduceDIte] at hz; exact ⟨⟨i, hi⟩, hz⟩
  have hW_formula : W = T + ∑ i : Fin (U.card - 1),
      min T (u ⟨i.1 + 1, by have := i.2; omega⟩ - u ⟨i.1, by have := i.2; omega⟩).toNat := by
    dsimp [W]; rw [hW_eq_biUnion]; exact card_prefix_interval_union hT (U.card - 1) (by omega)
  have hu0 : u ⟨0, by omega⟩ = 0 := by
    rcases (U.range_orderEmbOfFin rfl ▸ hU0 : (0 : ℤ) ∈ Set.range u) with ⟨j, hj⟩
    have h0j : u ⟨0, by omega⟩ ≤ u j := u.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
    rw [hj] at h0j; have hge : 0 ≤ u ⟨0, by omega⟩ := hUnn _ (U.orderEmbOfFin_mem rfl ⟨0, by omega⟩)
    omega
  have hu_last : u ⟨U.card - 1, by omega⟩ = U.max' hU := by
    apply le_antisymm (Finset.le_max' U _ (U.orderEmbOfFin_mem rfl _))
    rcases (U.range_orderEmbOfFin rfl ▸ Finset.max'_mem U hU : U.max' hU ∈ Set.range u) with ⟨j, hj⟩
    rw [← hj]; exact u.monotone (Fin.mk_le_mk.mpr (by omega))
  have hs_sum : ∑ i : Fin (U.card - 1),
      (u ⟨i.1 + 1, by have := i.2; omega⟩ - u ⟨i.1, by have := i.2; omega⟩).toNat = s := by
    rw [telescoping_orderEmb_diff (U.card - 1) (by omega), hu0, hu_last, sub_zero]
  have hW_le : W ≤ s + T := by
    rw [hW_formula, ← hs_sum]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (U.card - 1)))) fun i _ ↦
      Nat.min_le_right T (u ⟨i.1 + 1, by have := i.2; omega⟩ - u ⟨i.1, by have := i.2; omega⟩).toNat
    omega
  have hW_eq : (∀ i : Fin (U.card - 1),
      u ⟨i.1 + 1, by have := i.2; omega⟩ - u ⟨i.1, by have := i.2; omega⟩ ≤ (T : ℤ)) →
      W = s + T := fun hgap ↦ by
    rw [hW_formula, ← hs_sum, Finset.sum_congr rfl (fun i _ ↦ by
      have hi := hgap i; exact Nat.min_eq_right (by omega))]
    omega
  exact ⟨hvalid, hcount, hW_le, hW_formula, hW_eq⟩

/-- Corollary (`thm:span`): `minPrecompServers K L T ≤ K * L + minSpan K L + T`
(`1 ≤ K, L, T`). -/
theorem minPrecompServers_le_span {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    minPrecompServers K L T ≤ K * L + minSpan K L + T := by
  obtain ⟨P, Q, hP, hQ, hP0, hQ0, hPnn, hQnn, hdiff, hspan⟩ := exists_minSpan_normalized hK hL
  set U := P ∪ Q; have hU0 : (0 : ℤ) ∈ U := Finset.mem_union_left Q hP0
  have hs_eq : (U.max' ⟨0, hU0⟩).toNat = minSpan K L := by
    rw [← hspan, finsetPairSpan_eq_max'_toNat hP0 hQ0 hPnn hQnn]
  set c : ℤ := 2 * (minSpan K L : ℤ) + 1
  have hc : 2 * U.max' ⟨0, hU0⟩ < c := by
    have hnn : 0 ≤ U.max' ⟨0, hU0⟩ := by
      rcases Finset.mem_union.mp (Finset.max'_mem U ⟨0, hU0⟩) with h | h <;>
        [exact hPnn _ h; exact hQnn _ h]
    dsimp [c]; omega
  obtain ⟨hvalid, hcount, hW_le, _, _⟩ :=
    span_construction hT hP hQ hP0 hQ0 hPnn hQnn hdiff hc
  change precompServerCount (finsetMap hP) (graspCommonBetaR T c) (finsetMap hQ)
    (graspCommonBetaR T c) = K * L + (U + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)).card at hcount
  change (U + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)).card ≤ (U.max' ⟨0, hU0⟩).toNat + T at hW_le
  rw [hs_eq] at hW_le
  have hle := minPrecompServers_le_precompServerCount hK hL hvalid.toPrecomp
  omega

private lemma image_grasp4L4AlphaI (L : ℕ) :
    Finset.univ.image (grasp4L4AlphaI L) = {0, 1, 2 * (L : ℤ), 2 * (L : ℤ) + 1} := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, grasp4L4AlphaI_eq_vec,
    Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma image_grasp4L4BetaI (L : ℕ) :
    Finset.univ.image (grasp4L4BetaI L) = (Finset.range L).image (fun ℓ : ℕ ↦ 2 * (ℓ : ℤ)) := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, grasp4L4BetaI_apply,
    Finset.mem_range]
  exact ⟨fun ⟨ℓ, h⟩ ↦ ⟨ℓ.1, ℓ.2, h⟩, fun ⟨ℓ, hℓ, h⟩ ↦ ⟨⟨ℓ, hℓ⟩, h⟩⟩

private lemma grasp4L4AlphaI_strictMono {L : ℕ} (hL : 2 ≤ L) : StrictMono (grasp4L4AlphaI L) := by
  intro k₁ k₂ hk; rw [grasp4L4AlphaI_eq_vec]
  fin_cases k₁ <;> fin_cases k₂ <;> simp at hk ⊢ <;> omega

private lemma grasp4L_pair_props {L : ℕ} (hL : 2 ≤ L) :
    let P : Finset ℤ := {0, 1, 2 * (L : ℤ), 2 * (L : ℤ) + 1}
    let Q : Finset ℤ := (Finset.range L).image (fun ℓ : ℕ ↦ 2 * (ℓ : ℤ))
    P.card = 4 ∧ Q.card = L ∧ (0 : ℤ) ∈ P ∧ (0 : ℤ) ∈ Q ∧
      (∀ p ∈ P, 0 ≤ p) ∧ (∀ q ∈ Q, 0 ≤ q) ∧ diffDisjoint P Q ∧
      (∀ x ∈ P ∪ Q, x ≤ 2 * (L : ℤ) + 1) ∧
      (P ∪ Q).max' ⟨0, Finset.mem_union_left Q (by simp [P])⟩ = 2 * (L : ℤ) + 1 := by
  intro P Q
  have hPcard : P.card = 4 := by
    dsimp [P]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hQcard : Q.card = L := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Finset.card_range]
  have hP0 : (0 : ℤ) ∈ P := by simp [P]
  have hQ0 : (0 : ℤ) ∈ Q := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have hPnn : ∀ p ∈ P, 0 ≤ p := fun p hp ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  have hQnn : ∀ q ∈ Q, 0 ≤ q := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨ℓ, _, rfl⟩; omega
  have hdiff : diffDisjoint P Q := by
    rw [diffDisjoint_iff]; ext z
    simp only [Finset.mem_inter, Finset.mem_sub, Finset.mem_singleton]; constructor
    · rintro ⟨⟨p₁, hp₁, p₂, hp₂, hzp⟩, ⟨q₁, hq₁, q₂, hq₂, hzq⟩⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
      rcases Finset.mem_image.mp hq₁ with ⟨ℓ₁, hℓ₁, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨ℓ₂, hℓ₂, rfl⟩
      rw [Finset.mem_range] at hℓ₁ hℓ₂
      rcases hp₁ with rfl | rfl | rfl | rfl <;>
        rcases hp₂ with rfl | rfl | rfl | rfl <;> omega
    · rintro rfl; exact ⟨⟨0, hP0, 0, hP0, sub_zero 0⟩, ⟨0, hQ0, 0, hQ0, sub_zero 0⟩⟩
  have hbd : ∀ x ∈ P ∪ Q, x ≤ 2 * (L : ℤ) + 1 := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxP | hxQ
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP
      rcases hxP with rfl | rfl | rfl | rfl <;> omega
    · rcases Finset.mem_image.mp hxQ with ⟨ℓ, hℓ, rfl⟩; rw [Finset.mem_range] at hℓ; omega
  exact ⟨hPcard, hQcard, hP0, hQ0, hPnn, hQnn, hdiff, hbd,
    le_antisymm (Finset.max'_le _ _ _ hbd)
      (Finset.le_max' _ _ (Finset.mem_union_left Q (by simp [P])))⟩

private lemma grasp4L_union_add_Icc {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T) :
    (({0, 1, 2 * (L : ℤ), 2 * (L : ℤ) + 1} : Finset ℤ) ∪
        (Finset.range L).image (fun ℓ : ℕ ↦ 2 * (ℓ : ℤ))) + Finset.Icc (0 : ℤ) ((T : ℤ) - 1) =
      Finset.Icc (0 : ℤ) (2 * (L : ℤ) + (T : ℤ)) := by
  ext z; simp only [Finset.mem_add, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨_, (rfl | rfl | rfl | rfl) | ⟨ℓ, hℓ, rfl⟩, _, ⟨_, _⟩, rfl⟩ <;> omega
  · intro ⟨hz0, hzhi⟩; by_cases hz2 : z ≤ 2 * (L : ℤ)
    · have hq : (2 * ((z.toNat / 2 : ℕ) : ℤ) = 0 ∨ 2 * ((z.toNat / 2 : ℕ) : ℤ) = 1 ∨
          2 * ((z.toNat / 2 : ℕ) : ℤ) = 2 * (L : ℤ) ∨
          2 * ((z.toNat / 2 : ℕ) : ℤ) = 2 * (L : ℤ) + 1) ∨
          ∃ ℓ < L, 2 * (ℓ : ℤ) = 2 * ((z.toNat / 2 : ℕ) : ℤ) := by
        by_cases hlt : z.toNat / 2 < L
        · exact Or.inr ⟨z.toNat / 2, hlt, rfl⟩
        · have : z.toNat / 2 = L := by omega
          exact Or.inl (Or.inr (Or.inr (Or.inl (by exact_mod_cast (by omega :
            2 * (z.toNat / 2) = 2 * L)))))
      refine ⟨2 * ((z.toNat / 2 : ℕ) : ℤ), hq, z - 2 * ((z.toNat / 2 : ℕ) : ℤ), ⟨?_, ?_⟩, by ring⟩
      · have : 2 * (z.toNat / 2) ≤ z.toNat := Nat.mul_div_le z.toNat 2; omega
      · have : z.toNat ≤ 2 * (z.toNat / 2) + 1 := by omega
        omega
    · exact ⟨2 * (L : ℤ) + 1, Or.inl (Or.inr (Or.inr (Or.inr rfl))),
        z - (2 * (L : ℤ) + 1), ⟨by omega, by omega⟩, by ring⟩

/-- Common-interval construction applied to the `(4, L)` information pair
`P = {0, 1, 2L, 2L + 1}`, `Q = 2 · [0 : L - 1]` (`2 ≤ L, T`, `c > 4L + 2`), giving `6L + T + 1`
servers. -/
theorem grasp4L_commonInterval_precompServerCount {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T)
    {c : ℤ} (hc : 4 * (L : ℤ) + 2 < c) :
    IsValidDegreeTable (grasp4L4AlphaI L) (graspCommonBetaR T c)
      (grasp4L4BetaI L) (graspCommonBetaR T c) ∧
    precompServerCount (grasp4L4AlphaI L) (graspCommonBetaR T c)
      (grasp4L4BetaI L) (graspCommonBetaR T c) = 6 * L + T + 1 := by
  set P : Finset ℤ := {0, 1, 2 * (L : ℤ), 2 * (L : ℤ) + 1}
  set Q : Finset ℤ := (Finset.range L).image (fun ℓ : ℕ ↦ 2 * (ℓ : ℤ))
  obtain ⟨hP, hQ, hP0, hQ0, hPnn, hQnn, hdiff, _, hmax⟩ := grasp4L_pair_props hL
  have hβ_strict : StrictMono (grasp4L4BetaI L) := fun ℓ₁ ℓ₂ h ↦ by
    simp only [grasp4L4BetaI_apply]; exact_mod_cast (by omega : 2 * ℓ₁.1 < 2 * ℓ₂.1)
  have hα_eq : grasp4L4AlphaI L = finsetMap hP := by
    rw [finsetMap_def]
    exact Finset.orderEmbOfFin_unique hP (fun k ↦ by
      rw [← image_grasp4L4AlphaI L]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k))
        (grasp4L4AlphaI_strictMono hL)
  have hβ_eq : grasp4L4BetaI L = finsetMap hQ := by
    rw [finsetMap_def]
    exact Finset.orderEmbOfFin_unique hQ (fun ℓ ↦ by
      rw [← image_grasp4L4BetaI L]; exact Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)) hβ_strict
  have hc' : 2 * ((P ∪ Q).max' ⟨0, Finset.mem_union_left Q hP0⟩) < c := by rw [hmax]; omega
  obtain ⟨hvalid, hcount, _, _, _⟩ :=
    span_construction (by omega : 1 ≤ T) hP hQ hP0 hQ0 hPnn hQnn hdiff hc'
  have hcard : ((P ∪ Q) + Finset.Icc (0 : ℤ) ((T : ℤ) - 1)).card = 2 * L + T + 1 := by
    rw [grasp4L_union_add_Icc hL hT, Int.card_Icc]; omega
  rw [hα_eq, hβ_eq]; refine ⟨hvalid, ?_⟩; rw [hcount, hcard]; omega

/-! ### De Bruijn's Lemma (`lem:deBruijn`) and Exact Value $s^*(4, L)$ (`thm:span_four`) -/

/-- Lemma (`lem:deBruijn`): any direct sum `X ⊕ Y = [0 : n - 1]` with `n ≥ 1` comes from
radices `f_1, ..., f_t ≥ 2` with product `n` and a bipartition `[1 : t] = I_X ⊔ I_Y` as
mixed-radix subsets, with matching cardinality and maximum formulas. -/
theorem deBruijn_interval_tiling {n : ℕ} {X Y : Finset ℕ}
    (hn : 0 < n) (h : Finset.IsRangeAddDirectSum n X Y) :
    ∃ (t : ℕ) (f : Fin t → ℕ) (IX IY : Finset (Fin t)),
      (∀ i, 2 ≤ f i) ∧ (∏ i, f i = n) ∧ Disjoint IX IY ∧ IX ∪ IY = Finset.univ ∧
      X = Finset.mixedRadixSubset f IX ∧ Y = Finset.mixedRadixSubset f IY ∧
      X.card = ∏ i ∈ IX, f i ∧ Y.card = ∏ i ∈ IY, f i ∧
      (∀ hX : X.Nonempty, X.max' hX = ∑ i ∈ IX, Finset.mixedRadixWeights f i * (f i - 1)) ∧
      (∀ hY : Y.Nonempty, Y.max' hY = ∑ i ∈ IY, Finset.mixedRadixWeights f i * (f i - 1)) :=
  h.deBruijn_mixedRadix hn

/-- First case of `thm:span_four`: `s^*(4, 2) = 4`. -/
theorem span_four_two : minSpan 4 2 = 4 := by
  obtain ⟨hlo, hhi⟩ := span_bounds (by omega : 1 ≤ 4) (by omega : 1 ≤ 2)
  have hhi4 : sigmaUpperBound 4 2 = 4 := by rw [sigmaUpperBound_def]; decide
  omega

private lemma deBruijn_last_factor_contradiction {t L K : ℕ} (ht : 0 < t) (hL : 3 ≤ L) (hK : 3 ≤ K)
    {f : Fin t → ℕ} (hf2 : ∀ i, 2 ≤ f i) (hprod_all : ∏ i, f i = 4 * L)
    {I : Finset (Fin t)} (hi_mem : ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ ∈ I)
    (hprod_I : ∏ i ∈ I, f i = K)
    (hmax_I : ∑ i ∈ I, Finset.mixedRadixWeights f i * (f i - 1) ≤ 2 * L) : False := by
  set i_max : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
  set w := Finset.mixedRadixWeights f
  have hf_pos : ∀ i, 0 < f i := fun i ↦ by have := hf2 i; omega
  have hw_pos : ∀ i, 0 < w i := fun i ↦ Finset.mixedRadixWeights_pos hf_pos i
  have hw_mul : w i_max * f i_max = 4 * L := by
    rw [← hprod_all]; exact Finset.mixedRadixWeights_mul_last ht f
  have hterm_le : w i_max * (f i_max - 1) ≤ 2 * L :=
    (Finset.single_le_sum (f := fun i ↦ w i * (f i - 1)) (fun _ _ ↦ Nat.zero_le _) hi_mem).trans
      hmax_I
  have hmul_ineq : 4 * L * (f i_max - 1) ≤ 2 * L * f i_max := by
    calc 4 * L * (f i_max - 1) = (w i_max * f i_max) * (f i_max - 1) := by rw [hw_mul]
      _ = w i_max * (f i_max - 1) * f i_max := by ring
      _ ≤ 2 * L * f i_max := Nat.mul_le_mul_right (f i_max) hterm_le
  have hf_eq2 : f i_max = 2 := by
    have hf_le2 : f i_max ≤ 2 := by
      by_contra hgt; have hf3 : 3 ≤ f i_max := by omega
      have : 2 * L * f i_max < 4 * L * (f i_max - 1) := by
        have : 2 * (f i_max : ℕ) < 4 * (f i_max - 1) := by omega
        nlinarith
      omega
    have := hf2 i_max; omega
  have hterm_eq : w i_max * (f i_max - 1) = 2 * L := by
    have : w i_max = 2 * L := by rw [hf_eq2] at hw_mul; omega
    rw [this, hf_eq2]; ring
  have hprod_erase : f i_max * ∏ i ∈ I.erase i_max, f i = K := by
    rw [Finset.mul_prod_erase I f hi_mem, hprod_I]
  have herase_ne : (I.erase i_max).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.prod_empty, mul_one, hf_eq2]
      at hprod_erase
    omega
  rcases herase_ne with ⟨j, hj⟩
  have hj_term : 1 ≤ w j * (f j - 1) := by
    have hwj := hw_pos j; have hfj : 1 ≤ f j - 1 := by have := hf2 j; omega
    nlinarith
  have hj_le_sum : w j * (f j - 1) ≤ ∑ i ∈ I.erase i_max, w i * (f i - 1) :=
    Finset.single_le_sum (f := fun i ↦ w i * (f i - 1)) (fun _ _ ↦ Nat.zero_le _) hj
  have hsum_split : w i_max * (f i_max - 1) + ∑ i ∈ I.erase i_max, w i * (f i - 1) =
      ∑ i ∈ I, w i * (f i - 1) := Finset.add_sum_erase I (fun i ↦ w i * (f i - 1)) hi_mem
  omega

/-- Second case of `thm:span_four`: `s^*(4, L) = 2 * L + 1` for every `L ≥ 3`. -/
theorem span_four_ge_three {L : ℕ} (hL : 3 ≤ L) : minSpan 4 L = 2 * L + 1 := by
  have hupper : minSpan 4 L ≤ 2 * L + 1 := by
    obtain ⟨hP, hQ, hP0, hQ0, hPnn, hQnn, hdiff, hbd, _⟩ := grasp4L_pair_props (by omega : 2 ≤ L)
    exact minSpan_le_of_normalized hP hQ hP0 hQ0 hPnn hQnn hdiff hbd
  have hlo : 2 * L ≤ minSpan 4 L := by
    have := (span_bounds (by omega : 1 ≤ 4) (by omega : 1 ≤ L)).1; omega
  by_contra hne; have hmin : minSpan 4 L = 2 * L := by omega
  obtain ⟨P, Q, hP, hQ, hP0, hQ0, hPnn, hQnn, hdiff, hspan⟩ :=
    exists_minSpan_normalized (by omega : 1 ≤ 4) (by omega : 1 ≤ L)
  have hP_le : ∀ p ∈ P, p ≤ 2 * (L : ℤ) := fun p hp ↦ by
    have := le_finsetPairSpan_of_mem (P := P) (Q := Q)
      (Finset.mem_union_left _ (by rwa [normalizeFinset_eq_self hP0 hPnn]))
    rw [hspan, hmin] at this; exact_mod_cast this
  have hQ_le : ∀ q ∈ Q, q ≤ 2 * (L : ℤ) := fun q hq ↦ by
    have := le_finsetPairSpan_of_mem (P := P) (Q := Q)
      (Finset.mem_union_right _ (by rwa [normalizeFinset_eq_self hQ0 hQnn]))
    rw [hspan, hmin] at this; exact_mod_cast this
  have hPQ_card : (P + Q).card = 4 * L := by
    rw [(diffDisjoint_iff_card_add_eq ⟨0, hP0⟩ ⟨0, hQ0⟩).mp hdiff, hP, hQ]
  by_cases h4L : 4 * (L : ℤ) ∈ P + Q
  · rcases Finset.mem_add.mp h4L with ⟨p, hp, q, hq, _⟩
    have := hP_le p hp; have := hQ_le q hq
    have hmem : 2 * (L : ℤ) ∈ (P - P) ∩ (Q - Q) :=
      Finset.mem_inter.mpr ⟨Finset.mem_sub.mpr ⟨p, hp, 0, hP0, by omega⟩,
        Finset.mem_sub.mpr ⟨q, hq, 0, hQ0, by omega⟩⟩
    rw [(diffDisjoint_iff P Q).mp hdiff, Finset.mem_singleton] at hmem; omega
  · have hPQ_eq : P + Q = Finset.Icc (0 : ℤ) (4 * (L : ℤ) - 1) :=
      Finset.eq_of_subset_of_card_le (fun z hz ↦ by
        rcases Finset.mem_add.mp hz with ⟨p, hp, q, hq, rfl⟩
        have := hPnn p hp; have := hQnn q hq; have := hP_le p hp; have := hQ_le q hq
        have hne4L : p + q ≠ 4 * (L : ℤ) := fun h ↦ h4L (h ▸ hz)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by rw [hPQ_card, Int.card_Icc]; omega)
    set X : Finset ℕ := P.image Int.toNat; set Y : Finset ℕ := Q.image Int.toNat
    have hX_card : X.card = 4 := by
      rw [Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
        have := hPnn p₁ hp₁; have := hPnn p₂ hp₂; omega), hP]
    have hY_card : Y.card = L := by
      rw [Finset.card_image_of_injOn (fun q₁ hq₁ q₂ hq₂ hEq ↦ by
        have := hQnn q₁ hq₁; have := hQnn q₂ hq₂; omega), hQ]
    have hX_le : ∀ x ∈ X, x ≤ 2 * L := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      have := hPnn p hp; have := hP_le p hp; omega
    have hY_le : ∀ y ∈ Y, y ≤ 2 * L := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      have := hQnn q hq; have := hQ_le q hq; omega
    have hDirect : Finset.IsRangeAddDirectSum (4 * L) X Y := by
      rw [Finset.isRangeAddDirectSum_iff]; refine ⟨fun z hz ↦ ?_, fun a ha b hb ↦ ?_⟩
      · have hz_mem : (z : ℤ) ∈ P + Q := by rw [hPQ_eq, Finset.mem_Icc]; exact ⟨by omega, by omega⟩
        rcases Finset.mem_add.mp hz_mem with ⟨p, hp, q, hq, hpq⟩
        refine ⟨(p.toNat, q.toNat), ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
          Finset.mem_image_of_mem _ hq⟩, by have := hPnn p hp; have := hQnn q hq; omega⟩, ?_⟩
        rintro ⟨a', b'⟩ ⟨hab', hsum'⟩
        rcases Finset.mem_product.mp hab' with ⟨ha', hb'⟩
        rcases Finset.mem_image.mp ha' with ⟨p', hp', rfl⟩
        rcases Finset.mem_image.mp hb' with ⟨q', hq', rfl⟩
        have hinj := (diffDisjoint_iff_injOn_add ⟨0, hP0⟩ ⟨0, hQ0⟩).mp hdiff
        have := hPnn p hp; have := hQnn q hq; have := hPnn p' hp'; have := hQnn q' hq'
        have heq := hinj
          (show (p', q') ∈ ↑(P ×ˢ Q) from Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp', hq'⟩))
          (show (p, q) ∈ ↑(P ×ˢ Q) from Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp, hq⟩))
          (by dsimp only; omega)
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
      · rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
        have hmem := hPQ_eq ▸ Finset.add_mem_add hp hq
        rw [Finset.mem_Icc] at hmem; have := hPnn p hp; have := hQnn q hq; omega
    obtain ⟨t, f, IX, IY, hf2, hprod_all, _, hunion, _, _, hcard_X, hcard_Y, hmax_X, hmax_Y⟩ :=
      deBruijn_interval_tiling (by omega : 0 < 4 * L) hDirect
    have ht : 0 < t := by
      by_contra ht0; have ht_eq : t = 0 := by omega
      subst ht_eq; rw [Finset.univ_eq_empty, Finset.prod_empty] at hprod_all; omega
    have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hY_ne : Y.Nonempty := Finset.card_pos.mp (by omega)
    have himax_mem : ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ ∈ IX ∪ IY :=
      hunion ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp himax_mem with hiX | hiY
    · exact deBruijn_last_factor_contradiction ht hL (by omega : 3 ≤ 4) hf2 hprod_all hiX
        (by rw [← hcard_X, hX_card]) (by rw [← hmax_X hX_ne]; exact Finset.max'_le X hX_ne _ hX_le)
    · exact deBruijn_last_factor_contradiction ht hL hL hf2 hprod_all hiY
        (by rw [← hcard_Y, hY_card]) (by rw [← hmax_Y hY_ne]; exact Finset.max'_le Y hY_ne _ hY_le)

/-- Theorem (`thm:span_four`): `s^*(4, 2) = 4`, and `s^*(4, L) = 2L + 1` for every `L ≥ 3`. -/
theorem span_four {L : ℕ} (hL : 2 ≤ L) :
    minSpan 4 L = if L = 2 then 4 else 2 * L + 1 := by
  by_cases h2 : L = 2
  · subst h2; simp [span_four_two]
  · simp [h2, span_four_ge_three (by omega : 3 ≤ L)]

/-! ### Combined Optimal Precomputation Server Bounds -/

/-- Asymptotic optimality bounds `5 * L + 5 ≤ minPrecompServers 4 L 4 ≤ 5 * L + 7` for
`(4, L, 4)` precomputation degree tables with `3 ≤ L`. -/
theorem minPrecompServers_4_L_4_bounds {L : ℕ} (hL : 3 ≤ L) :
    5 * L + 5 ≤ minPrecompServers 4 L 4 ∧ minPrecompServers 4 L 4 ≤ 5 * L + 7 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, B, R, S, hadm, hcount⟩ :=
      exists_minPrecompServers_admissible (K := 4) (L := L) (T := 4) (by omega) (by omega)
    rw [← hcount]
    exact grasp4L4_lowerBound_admissible hL hadm
  · have hL2 : 2 ≤ L := by omega
    have hle := minPrecompServers_le_precompServerCount (K := 4) (L := L) (T := 4)
      (by omega) (by omega) (grasp4L4_isValidDegreeTable hL2).toPrecomp
    rwa [grasp4L4_precompServerCount hL2] at hle

/-- Optimal server count window `K * L + max K L + T ≤ minPrecompServers K L T ≤
K * L + minSpan K L + T` for `2 ≤ min K (min L T)`. -/
theorem minPrecompServers_window {K L T : ℕ} (h2 : 2 ≤ min K (min L T)) :
    K * L + max K L + T ≤ minPrecompServers K L T ∧
      minPrecompServers K L T ≤ K * L + minSpan K L + T :=
  ⟨minPrecompServers_ge_bound_two h2,
    minPrecompServers_le_span (by omega) (by omega) (by omega)⟩

end Papers.arxiv_2405_06121
