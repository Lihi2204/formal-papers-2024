module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Combinatorics of
   q,r-analogues of Stirling numbers of type B", arXiv:2401.08365,
   https://arxiv.org/abs/2401.08365, DOI: https://doi.org/10.1016/j.disc.2025.114876. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08365.SignedPartitions
public import PaperLib.Combinatorics.TypeBStirling.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Type B $q$- and $q,r$-Stirling Numbers of the Second Kind

This module formalizes the weight statistic $\mathrm{wt}(\omega)$ on type $B$ restricted growth
words of the second kind, the $q$- and $q,r$-Stirling numbers of type $B$ of the second kind
$S_q^B(n, k)$ and $S_q^B(n, k, r)$, their combinatorial recurrences and boundary values, the
specialization $q = 1$ recovering the recurrences for $S^B(n, k)$ and $S^B(n, k, r)$, the
equality with `Nat.stirlingSecondB`, and the falling type $B$ Pochhammer expansion for $X^n$,
following Eli Bagno and David Garber, *Combinatorics of $q,r$-analogues of Stirling numbers of
type $B$* (`arXiv:2401.08365v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_08365.wtStepExp`, `Papers.arxiv_2401_08365.wtExp`,
  `Papers.arxiv_2401_08365.wtStep`, `Papers.arxiv_2401_08365.wt`,
  `Papers.arxiv_2401_08365.wtStepExp_eq_of_isTypeBRGWordSecond`: step weight exponent, total
  weight exponent, step weight, total word weight, and equivalence of prefix-maximum conditions on
  `IsTypeBRGWordSecond`.
- `Papers.arxiv_2401_08365.examQSecondWord`: worked example $\omega = (1, 0, -1, 2, -2, 2)$ in
  $R_{(ii)}^B(6, 2)$ with $\mathrm{wt}(\omega) = q^8$.
- `Papers.arxiv_2401_08365.qStirlingSecondB`,
  `Papers.arxiv_2401_08365.qStirlingSecondB_succ_succ`,
  `Papers.arxiv_2401_08365.qStirlingSecondB_one`,
  `Papers.arxiv_2401_08365.typeBStirlingSecond_succ_succ`,
  `Papers.arxiv_2401_08365.typeBStirlingSecond_eq_stirlingSecondB`,
  `Papers.arxiv_2401_08365.X_pow_eq_sum_typeBStirlingSecond_descPochhammerB`: $S_q^B(n, k)$,
  its boundary conditions and recurrence, specialization to $S^B(n, k)$, identification with
  `Nat.stirlingSecondB`, and the type $B$ falling Pochhammer expansion for $X^n$.
- `Papers.arxiv_2401_08365.qrStirlingSecondB`,
  `Papers.arxiv_2401_08365.qrStirlingSecondB_succ_succ_of_le`,
  `Papers.arxiv_2401_08365.qrStirlingSecondB_one`,
  `Papers.arxiv_2401_08365.typeBRStirlingSecond_succ_succ_of_le`: $S_q^B(n, k, r)$, its
  boundary conditions and recurrence, and specialization to $S^B(n, k, r)$.

## Source correspondence

- `main.tex`, lines 151–154: algebraic expansion of $t^n$ in the
  type $B$ falling Pochhammer basis via $S^B(n, k)$.
- `main.tex`, lines 232–248 (Proposition `\ref{recursion theorem}`):
  boundary values and recurrence for $S^B(n, k)$.
- `main.tex`, lines 325–331
  (Proposition `\ref{recursion r theorem second kind}`): boundary values and recurrence for
  $S^B(n, k, r)$.
- `main.tex`, lines 376–434
  (Definition `\ref{def q stirling second kind}`, Example, and Proposition
  `\ref{recursion q version second kind}`): weight $\mathrm{wt}(\omega)$, $S_q^B(n, k)$, worked
  example on $[6]$, and recurrence for $S_q^B(n, k)$.
- `main.tex`, lines 444–461
  (Proposition `\ref{recursion q r version second kind}`): $S_q^B(n, k, r)$, boundary values, and
  recurrence.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset Polynomial

/-! ### Weight statistic on type $B$ restricted growth words of the second kind -/

/-- Step weight exponent at position `i` of a signed word `ω : Fin n → ℤ`: `0` when `i = 0`,
`ω i = 0`, or `ω i` exceeds all preceding entries; otherwise `2 * |ω i| - 1` if `ω i < 0` and
`2 * |ω i|` if `ω i > 0`. -/
def wtStepExp {n : ℕ} (ω : Fin n → ℤ) (i : Fin n) : ℕ :=
  if h0 : i.val = 0 then 0
  else
    let pmax : ℤ :=
      ((Finset.univ.filter (· < i)).image ω).max'
        ⟨ω ⟨0, Nat.zero_lt_of_lt i.isLt⟩,
          Finset.mem_image_of_mem ω
            (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero h0)⟩)⟩
    if pmax < ω i ∨ ω i = 0 then 0
    else if ω i < 0 then 2 * (ω i).natAbs - 1 else 2 * (ω i).natAbs

/-- Definitional unfolding of `wtStepExp`. -/
theorem wtStepExp_def {n : ℕ} (ω : Fin n → ℤ) (i : Fin n) :
    wtStepExp ω i =
      if h0 : i.val = 0 then 0
      else
        let pmax : ℤ :=
          ((Finset.univ.filter (· < i)).image ω).max'
            ⟨ω ⟨0, Nat.zero_lt_of_lt i.isLt⟩,
              Finset.mem_image_of_mem ω
                (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero h0)⟩)⟩
        if pmax < ω i ∨ ω i = 0 then 0
        else if ω i < 0 then 2 * (ω i).natAbs - 1 else 2 * (ω i).natAbs := by rfl

/-- At the initial index `0 : Fin (n + 1)`, the step weight exponent vanishes. -/
@[simp]
theorem wtStepExp_zero {n : ℕ} (ω : Fin (n + 1) → ℤ) : wtStepExp ω 0 = 0 := by
  simp only [wtStepExp_def, Fin.val_zero, ↓reduceDIte]

/-- Step weight exponent at any index `i` with `i.val = 0`. -/
theorem wtStepExp_of_val_eq_zero {n : ℕ} (ω : Fin n → ℤ) {i : Fin n} (hi : i.val = 0) :
    wtStepExp ω i = 0 := by
  simp only [wtStepExp_def, hi, ↓reduceDIte]

/-- Step weight exponent at a positive index `0 < i.val`. -/
theorem wtStepExp_of_pos {n : ℕ} (ω : Fin n → ℤ) {i : Fin n} (hi : 0 < i.val) :
    wtStepExp ω i =
      let pmax : ℤ :=
        ((Finset.univ.filter (· < i)).image ω).max'
          ⟨ω ⟨0, Nat.zero_lt_of_lt i.isLt⟩,
            Finset.mem_image_of_mem ω
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hi⟩)⟩
      if pmax < ω i ∨ ω i = 0 then 0
      else if ω i < 0 then 2 * (ω i).natAbs - 1 else 2 * (ω i).natAbs := by
  simp only [wtStepExp_def, Nat.ne_of_gt hi, ↓reduceDIte]

private theorem max_prefix_eq_sup_natAbs {n : ℕ} {ω : Fin n → ℤ}
    (hω : IsTypeBRGWordSecond ω) {i : Fin n} (hi : 0 < i.val) :
    ((Finset.univ.filter (· < i)).image ω).max'
        ⟨ω ⟨0, Nat.zero_lt_of_lt i.isLt⟩,
          Finset.mem_image_of_mem ω
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hi⟩)⟩ =
      ((Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs) : ℕ) := by
  set S := (Finset.univ.filter (· < i)).image ω
  let hS : S.Nonempty := ⟨ω ⟨0, Nat.zero_lt_of_lt i.isLt⟩, Finset.mem_image_of_mem ω
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hi⟩)⟩
  set M := (Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs)
  have hsup : (M : ℤ) = (insert (0 : ℤ) S).max' (Finset.insert_nonempty _ _) :=
    hω.sup_lt_natAbs_eq_max_prefix i
  refine le_antisymm (Finset.max'_le S hS _ fun x hx ↦
    hsup ▸ Finset.le_max' _ x (Finset.mem_insert_of_mem hx)) ?_
  by_cases hM : M = 0
  · rw [hM, Nat.cast_zero]; rcases hS with ⟨x, hx⟩
    have hx0 : x = 0 := by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have := Finset.le_sup (f := fun j ↦ (ω j).natAbs) hj; omega
    exact hx0 ▸ Finset.le_max' S x hx
  · have hM_lt : M ≤ typeBRGWordSecondMax ω := by
      rw [typeBRGWordSecondMax_def]; exact Finset.sup_mono (Finset.subset_univ _)
    rcases hω.exists_first_pos_eq (Nat.pos_of_ne_zero hM) hM_lt with ⟨j₀, hj₀, hlt⟩
    have hj₀_lt : j₀ < i := by
      by_contra! hij
      have : M ≤ M - 1 := Finset.sup_le fun j hj ↦ by
        have := hlt j (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hij); omega
      omega
    exact Finset.le_max' S (M : ℤ)
      (Finset.mem_image.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_lt⟩, hj₀⟩)

/-- For a type $B$ restricted growth word of the second kind and `0 < i.val`, the condition
`pmax < ω i` in `wtStepExp` is equivalent to `M < (ω i).natAbs`, where `M` is the prefix
maximum of `|ω j|` (`j < i`). -/
theorem wtStepExp_eq_of_isTypeBRGWordSecond {n : ℕ} {ω : Fin n → ℤ}
    (hω : IsTypeBRGWordSecond ω) {i : Fin n} (hi : 0 < i.val) :
    wtStepExp ω i =
      let M := (Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs)
      if ω i = 0 ∨ M < (ω i).natAbs then 0
      else if ω i < 0 then 2 * (ω i).natAbs - 1 else 2 * (ω i).natAbs := by
  rw [wtStepExp_of_pos ω hi]; dsimp only; rw [max_prefix_eq_sup_natAbs hω hi]
  set M := (Finset.univ.filter (· < i)).sup (fun j ↦ (ω j).natAbs)
  rcases (isTypeBRGWordSecond_iff.mp hω).2.2 i hi with ⟨habs, hpos⟩
  rw [absZeroLE_iff] at habs
  have hnat : ∀ k : ℕ, ((k : ℤ) + 1).natAbs = k + 1 := fun k ↦ by omega
  rw [hnat] at habs
  have hcmp : ((M : ℤ) < ω i ∨ ω i = 0) ↔ (ω i = 0 ∨ M < (ω i).natAbs) := by
    refine ⟨?_, ?_⟩
    · rintro (hlt | heq)
      · exact Or.inr (by omega)
      · exact Or.inl heq
    · rintro (heq | hlt)
      · exact Or.inr heq
      · left; have hp := hpos (by omega : (ω i).natAbs = M + 1); omega
  by_cases hcond : (M : ℤ) < ω i ∨ ω i = 0
  · have hcond' : ω i = 0 ∨ M < (ω i).natAbs := hcmp.mp hcond
    simp only [hcond, hcond', ↓reduceIte]
  · have hcond' : ¬ (ω i = 0 ∨ M < (ω i).natAbs) := fun h ↦ hcond (hcmp.mpr h)
    simp only [hcond, hcond', ↓reduceIte]

/-- Total weight exponent $\sum_{i} \mathrm{wtStepExp}(\omega, i)$ of a signed word `ω`. -/
def wtExp {n : ℕ} (ω : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, wtStepExp ω i

/-- Definitional unfolding of `wtExp`. -/
theorem wtExp_def {n : ℕ} (ω : Fin n → ℤ) : wtExp ω = ∑ i : Fin n, wtStepExp ω i := by rfl

/-- Step weight $\mathrm{wt}_i(\omega) = q^{\mathrm{wtStepExp}(\omega, i)}$ in a semiring `A`. -/
def wtStep {A : Type*} [Semiring A] (q : A) {n : ℕ} (ω : Fin n → ℤ) (i : Fin n) : A :=
  q ^ wtStepExp ω i

/-- Definitional unfolding of `wtStep`. -/
theorem wtStep_def {A : Type*} [Semiring A] (q : A) {n : ℕ} (ω : Fin n → ℤ) (i : Fin n) :
    wtStep q ω i = q ^ wtStepExp ω i := by rfl

/-- Total weight $\mathrm{wt}(\omega) = \prod_{i=1}^n \mathrm{wt}_i(\omega)$ in a semiring `A`. -/
def wt {A : Type*} [Semiring A] (q : A) {n : ℕ} (ω : Fin n → ℤ) : A :=
  ((List.finRange n).map (wtStep q ω)).prod

/-- Definitional unfolding of `wt`. -/
theorem wt_def {A : Type*} [Semiring A] (q : A) {n : ℕ} (ω : Fin n → ℤ) :
    wt q ω = ((List.finRange n).map (wtStep q ω)).prod := by rfl

private theorem list_prod_pow_eq_pow_sum {A : Type*} [Semiring A] (q : A) :
    ∀ (n : ℕ) (f : Fin n → ℕ),
      ((List.finRange n).map fun i ↦ q ^ f i).prod = q ^ (∑ i : Fin n, f i)
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
      list_prod_pow_eq_pow_sum q n (fun i ↦ f i.succ), ← pow_add, ← Fin.sum_univ_succ]

/-- In any semiring `A`, `wt q ω = q ^ wtExp ω`. -/
theorem wt_eq_pow_wtExp {A : Type*} [Semiring A] (q : A) {n : ℕ} (ω : Fin n → ℤ) :
    wt q ω = q ^ wtExp ω :=
  list_prod_pow_eq_pow_sum q n (wtStepExp ω)

/-- Over a commutative semiring `A`, `wt q ω` equals the `Finset.univ` product of `wtStep q ω`. -/
theorem wt_eq_prod {A : Type*} [CommSemiring A] (q : A) {n : ℕ} (ω : Fin n → ℤ) :
    wt q ω = ∏ i : Fin n, wtStep q ω i := by
  rw [wt_eq_pow_wtExp, wtExp_def]
  simp_rw [wtStep_def]
  exact (Finset.prod_pow_eq_pow_sum Finset.univ (wtStepExp ω) q).symm

/-- Specialization of `wt` at `q = 1` equals `1`. -/
@[simp]
theorem wt_one {A : Type*} [Semiring A] {n : ℕ} (ω : Fin n → ℤ) : wt (1 : A) ω = 1 := by
  rw [wt_eq_pow_wtExp, one_pow]

/-- Worked example word $\omega = (1, 0, -1, 2, -2, 2)$ in $R_{(ii)}^B(6, 2)$. -/
def examQSecondWord : Fin 6 → ℤ := ![1, 0, -1, 2, -2, 2]

/-- Definitional unfolding of `examQSecondWord`. -/
theorem examQSecondWord_def : examQSecondWord = ![1, 0, -1, 2, -2, 2] := by rfl

/-- Membership of `examQSecondWord` in `typeBRGWordsSecond 6 2`. -/
theorem examQSecondWord_mem : examQSecondWord ∈ typeBRGWordsSecond 6 2 := by
  rw [mem_typeBRGWordsSecond, typeBRGWordSecondMax_def]
  exact ⟨by decide, by decide⟩

/-- The total weight exponent of `examQSecondWord` is `8`. -/
theorem wtExp_examQSecondWord : wtExp examQSecondWord = 8 := by decide

/-- The weight of `examQSecondWord` is $q^8$ over any semiring `A`. -/
theorem wt_examQSecondWord {A : Type*} [Semiring A] (q : A) : wt q examQSecondWord = q ^ 8 := by
  rw [wt_eq_pow_wtExp, wtExp_examQSecondWord]

/-! ### Prefix-truncation lemmas for `Fin.init` and `Fin.snoc` -/

private theorem isTypeBRGWordSecond_natAbs_le_idx {n : ℕ} {ω : Fin n → ℤ}
    (hω : IsTypeBRGWordSecond ω) (i : Fin n) : (ω i).natAbs ≤ i.1 + 1 := by
  rcases i with ⟨m, hm⟩; revert hm
  refine Nat.strong_induction_on m fun m ih hm ↦ ?_
  rw [isTypeBRGWordSecond_iff] at hω
  by_cases hm0 : m = 0
  · subst hm0; rcases hω.2.1 hm with h | h <;> simp [h]
  · have hsup : (Finset.univ.filter (· < (⟨m, hm⟩ : Fin n))).sup (fun j ↦ (ω j).natAbs) ≤ m := by
      refine Finset.sup_le fun j hj ↦ ?_
      have hjlt : j.1 < m := (Finset.mem_filter.mp hj).2
      have h1 := ih j.1 hjlt (lt_trans hjlt hm)
      have hj_eq : (⟨j.1, lt_trans hjlt hm⟩ : Fin n) = j := Fin.ext rfl
      rw [hj_eq] at h1; omega
    rcases hω.2.2 ⟨m, hm⟩ (Nat.pos_of_ne_zero hm0) with ⟨habs, _⟩
    rw [absZeroLE_iff] at habs
    have hnat : ∀ k : ℕ, ((k : ℤ) + 1).natAbs = k + 1 := fun k ↦ by omega
    rw [hnat] at habs
    dsimp only at habs ⊢
    omega

private theorem sup_filter_castSucc {n : ℕ} (ω : Fin (n + 1) → ℤ) (i : Fin n) :
    (Finset.univ.filter (· < i.castSucc)).sup (fun u ↦ (ω u).natAbs) =
      (Finset.univ.filter (· < i)).sup (fun j ↦ (Fin.init ω j).natAbs) := by
  apply le_antisymm
  · refine Finset.sup_le fun u hu ↦ ?_
    have hult : u.1 < i.1 := (Finset.mem_filter.mp hu).2
    let j : Fin n := ⟨u.1, lt_trans hult i.isLt⟩
    have hj_eq : Fin.init ω j = ω u := congrArg ω (Fin.ext rfl)
    rw [← hj_eq]
    exact Finset.le_sup (f := fun k ↦ (Fin.init ω k).natAbs)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hult⟩)
  · exact Finset.sup_le fun j hj ↦ Finset.le_sup (f := fun u ↦ (ω u).natAbs)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)

private theorem sup_filter_last_eq_max {n : ℕ} (ω : Fin (n + 1) → ℤ) :
    (Finset.univ.filter (· < Fin.last n)).sup (fun u ↦ (ω u).natAbs) =
      typeBRGWordSecondMax (Fin.init ω) := by
  rw [typeBRGWordSecondMax_def]
  apply le_antisymm
  · refine Finset.sup_le fun u hu ↦ ?_
    let j : Fin n := ⟨u.1, (Finset.mem_filter.mp hu).2⟩
    have hj_eq : Fin.init ω j = ω u := congrArg ω (Fin.ext rfl)
    rw [← hj_eq]
    exact Finset.le_sup (f := fun k ↦ (Fin.init ω k).natAbs) (Finset.mem_univ j)
  · exact Finset.sup_le fun j _ ↦ Finset.le_sup (f := fun u ↦ (ω u).natAbs)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)

private theorem typeBRGWordSecondMax_succ {n : ℕ} (ω : Fin (n + 1) → ℤ) :
    typeBRGWordSecondMax ω =
      max (typeBRGWordSecondMax (Fin.init ω)) (ω (Fin.last n)).natAbs := by
  rw [typeBRGWordSecondMax_def, typeBRGWordSecondMax_def]
  apply le_antisymm
  · refine Finset.sup_le fun u _ ↦ ?_
    rcases Fin.eq_castSucc_or_eq_last u with ⟨j, rfl⟩ | rfl
    · exact le_trans (Finset.le_sup (f := fun k ↦ (Fin.init ω k).natAbs) (Finset.mem_univ j))
        (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le
      (Finset.sup_le fun j _ ↦
        Finset.le_sup (f := fun u ↦ (ω u).natAbs) (Finset.mem_univ j.castSucc))
      (Finset.le_sup (f := fun u ↦ (ω u).natAbs) (Finset.mem_univ (Fin.last n)))

private theorem isTypeBRGWordSecond_succ_iff {n : ℕ} {ω : Fin (n + 1) → ℤ} :
    IsTypeBRGWordSecond ω ↔
      IsTypeBRGWordSecond (Fin.init ω) ∧
        absZeroLE (ω (Fin.last n))
          (((typeBRGWordSecondMax (Fin.init ω) : ℕ) : ℤ) + 1) ∧
        ((ω (Fin.last n)).natAbs = typeBRGWordSecondMax (Fin.init ω) + 1 →
          0 < ω (Fin.last n)) := by
  constructor
  · intro hω
    have hω' := isTypeBRGWordSecond_iff.mp hω
    have hinit : IsTypeBRGWordSecond (Fin.init ω) := by
      rw [isTypeBRGWordSecond_iff]
      refine ⟨fun j ↦ le_trans (isTypeBRGWordSecond_natAbs_le_idx hω j.castSucc) j.isLt,
        fun h0 ↦ ?_, fun j hj ↦ ?_⟩
      · have heq : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = (⟨0, h0⟩ : Fin n).castSucc :=
          Fin.ext rfl
        have h := hω'.2.1 (Nat.succ_pos n); rwa [heq] at h
      · have h := hω'.2.2 j.castSucc hj; rwa [sup_filter_castSucc] at h
    refine ⟨hinit, ?_⟩
    by_cases hn0 : n = 0
    · subst hn0
      have hM : typeBRGWordSecondMax (Fin.init ω) = 0 := by
        rw [typeBRGWordSecondMax_def]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ ↦ Fin.elim0 j)
      have hlast : Fin.last 0 = ⟨0, Nat.succ_pos 0⟩ := Fin.ext rfl
      rw [hM, Nat.cast_zero, zero_add, zero_add, hlast]
      rcases hω'.2.1 (Nat.succ_pos 0) with h | h <;> rw [h] <;> simp [absZeroLE_iff]
    · have h := hω'.2.2 (Fin.last n) (Nat.pos_of_ne_zero hn0)
      rwa [sup_filter_last_eq_max] at h
  · rintro ⟨hinit, habs_last, hpos_last⟩
    have hinit' := isTypeBRGWordSecond_iff.mp hinit
    have hmax_le : typeBRGWordSecondMax (Fin.init ω) ≤ n := by
      rw [typeBRGWordSecondMax_def]; exact Finset.sup_le fun j _ ↦ hinit'.1 j
    have hlast_le : (ω (Fin.last n)).natAbs ≤ n + 1 := by
      rw [absZeroLE_iff] at habs_last
      have hnat : ∀ k : ℕ, ((k : ℤ) + 1).natAbs = k + 1 := fun k ↦ by omega
      rw [hnat] at habs_last; omega
    rw [isTypeBRGWordSecond_iff]
    refine ⟨fun i ↦ ?_, fun _ ↦ ?_, fun i hi ↦ ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact Nat.le_succ_of_le (hinit'.1 j)
      · exact hlast_le
    · by_cases hn0 : n = 0
      · subst hn0
        have hM : typeBRGWordSecondMax (Fin.init ω) = 0 := by
          rw [typeBRGWordSecondMax_def]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ ↦ Fin.elim0 j)
        have hlast : (⟨0, Nat.succ_pos 0⟩ : Fin 1) = Fin.last 0 := Fin.ext rfl
        rw [hM, Nat.cast_zero, zero_add] at habs_last
        rw [hM, zero_add] at hpos_last; rw [absZeroLE_iff] at habs_last; rw [hlast]; omega
      · have heq : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) =
            (⟨0, Nat.pos_of_ne_zero hn0⟩ : Fin n).castSucc := Fin.ext rfl
        rw [heq]; exact hinit'.2.1 (Nat.pos_of_ne_zero hn0)
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [sup_filter_castSucc]; exact hinit'.2.2 j hi
      · rw [sup_filter_last_eq_max]; exact ⟨habs_last, hpos_last⟩

private theorem wtStepExp_castSucc {n : ℕ} (ω : Fin (n + 1) → ℤ) (i : Fin n) :
    wtStepExp ω i.castSucc = wtStepExp (Fin.init ω) i := by
  by_cases hi : i.val = 0
  · exact (wtStepExp_of_val_eq_zero ω hi).trans (wtStepExp_of_val_eq_zero (Fin.init ω) hi).symm
  · have hip : 0 < i.val := Nat.pos_of_ne_zero hi
    rw [wtStepExp_of_pos ω hip, wtStepExp_of_pos (Fin.init ω) hip]
    have himg : (Finset.univ.filter (· < i.castSucc)).image ω =
        (Finset.univ.filter (· < i)).image (Fin.init ω) := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨⟨u.1, lt_trans hu i.isLt⟩, hu, congrArg ω (Fin.ext rfl)⟩,
        fun ⟨j, hj, h⟩ ↦ ⟨j.castSucc, hj, h⟩⟩
    dsimp only
    have hmax_eq :
        ((Finset.univ.filter (· < i.castSucc)).image ω).max'
            ⟨ω ⟨0, Nat.zero_lt_of_lt i.castSucc.isLt⟩,
              Finset.mem_image_of_mem ω
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hip⟩)⟩ =
          ((Finset.univ.filter (· < i)).image (Fin.init ω)).max'
            ⟨Fin.init ω ⟨0, Nat.zero_lt_of_lt i.isLt⟩,
              Finset.mem_image_of_mem (Fin.init ω)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hip⟩)⟩ := by
      simp_rw [himg]
    rw [hmax_eq]; rfl

private theorem wt_succ_eq {A : Type*} [Semiring A] (q : A) {n : ℕ} (ω : Fin (n + 1) → ℤ) :
    wt q ω = wt q (Fin.init ω) * wtStep q ω (Fin.last n) := by
  rw [wt_eq_pow_wtExp, wt_eq_pow_wtExp, wtStep_def, ← pow_add, wtExp_def, wtExp_def,
    Fin.sum_univ_castSucc]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ wtStepExp_castSucc ω i

private theorem mem_typeBRGWordsSecond_succ_init_le {n k : ℕ} {ω : Fin (n + 1) → ℤ} :
    (ω ∈ typeBRGWordsSecond (n + 1) (k + 1) ∧ typeBRGWordSecondMax (Fin.init ω) ≤ k) ↔
      (Fin.init ω ∈ typeBRGWordsSecond n k ∧ ω (Fin.last n) = (k + 1 : ℤ)) := by
  simp only [mem_typeBRGWordsSecond, isTypeBRGWordSecond_succ_iff, typeBRGWordSecondMax_succ]
  set M := typeBRGWordSecondMax (Fin.init ω)
  set x := ω (Fin.last n)
  constructor
  · rintro ⟨⟨⟨hinit, habs, hpos⟩, hmax⟩, hMk⟩
    rw [absZeroLE_iff] at habs
    have hnat : ∀ m : ℕ, ((m : ℤ) + 1).natAbs = m + 1 := fun m ↦ by omega
    rw [hnat] at habs
    have hxp : 0 < x := hpos (by omega)
    exact ⟨⟨hinit, by omega⟩, by omega⟩
  · rintro ⟨⟨hinit, hMeq⟩, hx⟩
    have habs : absZeroLE x (((M : ℕ) : ℤ) + 1) := by rw [absZeroLE_iff, hMeq, hx]; omega
    exact ⟨⟨⟨hinit, habs, fun _ ↦ by rw [hx]; omega⟩, by rw [hMeq, hx]; omega⟩, by omega⟩

private theorem mem_typeBRGWordsSecond_succ_init_gt {n k : ℕ} {ω : Fin (n + 1) → ℤ} :
    (ω ∈ typeBRGWordsSecond (n + 1) (k + 1) ∧ ¬ typeBRGWordSecondMax (Fin.init ω) ≤ k) ↔
      (Fin.init ω ∈ typeBRGWordsSecond n (k + 1) ∧
        ω (Fin.last n) ∈ Finset.Icc (-(k + 1 : ℤ)) (k + 1 : ℤ)) := by
  simp only [mem_typeBRGWordsSecond, isTypeBRGWordSecond_succ_iff, typeBRGWordSecondMax_succ,
    Finset.mem_Icc]
  set M := typeBRGWordSecondMax (Fin.init ω)
  set x := ω (Fin.last n)
  constructor
  · rintro ⟨⟨⟨hinit, _, _⟩, hmax⟩, hMgt⟩
    exact ⟨⟨hinit, by omega⟩, by omega⟩
  · rintro ⟨⟨hinit, hMeq⟩, hxl, hxu⟩
    have habs : absZeroLE x (((M : ℕ) : ℤ) + 1) := by rw [absZeroLE_iff, hMeq]; omega
    exact ⟨⟨⟨hinit, habs, fun h ↦ by omega⟩, by rw [hMeq]; omega⟩, by omega⟩

private def lastStepExp (x : ℤ) : ℕ :=
  if x = 0 then 0 else if x < 0 then 2 * x.natAbs - 1 else 2 * x.natAbs

private theorem wtStep_last_of_init_le {A : Type*} [Semiring A] (q : A) {n k : ℕ}
    {ω : Fin (n + 1) → ℤ} (hω : ω ∈ typeBRGWordsSecond (n + 1) (k + 1))
    (hle : typeBRGWordSecondMax (Fin.init ω) ≤ k) :
    wtStep q ω (Fin.last n) = 1 := by
  rw [wtStep_def]
  have hexp : wtStepExp ω (Fin.last n) = 0 := by
    by_cases hn0 : n = 0
    · exact wtStepExp_of_val_eq_zero ω hn0
    · have hmem := mem_typeBRGWordsSecond_succ_init_le.mp ⟨hω, hle⟩
      have hrg : IsTypeBRGWordSecond ω := (mem_typeBRGWordsSecond.mp hω).1
      rw [wtStepExp_eq_of_isTypeBRGWordSecond hrg (Nat.pos_of_ne_zero hn0)]
      dsimp only; rw [sup_filter_last_eq_max, (mem_typeBRGWordsSecond.mp hmem.1).2, hmem.2]
      have hlt : (k : ℕ) < ((k + 1 : ℤ)).natAbs := by omega
      simp only [hlt, or_true, ↓reduceIte]
  rw [hexp, pow_zero]

private theorem wtStep_last_of_init_gt {A : Type*} [Semiring A] (q : A) {n k : ℕ}
    {ω : Fin (n + 1) → ℤ} (hω : ω ∈ typeBRGWordsSecond (n + 1) (k + 1))
    (hgt : ¬ typeBRGWordSecondMax (Fin.init ω) ≤ k) :
    wtStep q ω (Fin.last n) = q ^ lastStepExp (ω (Fin.last n)) := by
  rw [wtStep_def]; congr 1
  have hmem := mem_typeBRGWordsSecond_succ_init_gt.mp ⟨hω, hgt⟩
  have hrg : IsTypeBRGWordSecond ω := (mem_typeBRGWordsSecond.mp hω).1
  have hn0 : n ≠ 0 := by
    intro hn; subst hn
    have hM0 : typeBRGWordSecondMax (Fin.init ω) = 0 := by
      rw [typeBRGWordSecondMax_def]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ ↦ Fin.elim0 j)
    have hMk : typeBRGWordSecondMax (Fin.init ω) = k + 1 := (mem_typeBRGWordsSecond.mp hmem.1).2
    omega
  rw [wtStepExp_eq_of_isTypeBRGWordSecond hrg (Nat.pos_of_ne_zero hn0)]
  dsimp only; rw [sup_filter_last_eq_max, (mem_typeBRGWordsSecond.mp hmem.1).2]
  have hx_bnd := Finset.mem_Icc.mp hmem.2
  have hnot_gt : ¬ (k + 1 < (ω (Fin.last n)).natAbs) := by omega
  by_cases hx0 : ω (Fin.last n) = 0
  · simp [lastStepExp, hx0]
  · have hcond : ¬ (ω (Fin.last n) = 0 ∨ k + 1 < (ω (Fin.last n)).natAbs) := by tauto
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    simp only [lastStepExp, hx0, ↓reduceIte]

private theorem icc_neg_succ_eq (m : ℕ) :
    Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ) =
      insert (-(m + 1 : ℤ)) (insert (m + 1 : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem sum_icc_pow_lastStepExp {A : Type*} [Semiring A] (q : A) (m : ℕ) :
    ∑ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), q ^ lastStepExp x =
      QAnalogue.qInt q (2 * m + 1) := by
  induction m with
  | zero =>
    have h0 : Finset.Icc (-(0 : ℤ)) (0 : ℤ) = {0} := by ext x; simp
    rw [Nat.cast_zero, h0, Finset.sum_singleton]
    simp [lastStepExp, QAnalogue.qInt_one_right]
  | succ m ih =>
    have hne1 : (-(m + 1 : ℤ)) ∉
        insert (m + 1 : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hne2 : (m + 1 : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hcast : (-((m + 1 : ℕ) : ℤ)) = -(m + 1 : ℤ) := by omega
    have hcast2 : (((m + 1 : ℕ) : ℤ)) = (m + 1 : ℤ) := by omega
    rw [hcast, hcast2, icc_neg_succ_eq m, Finset.sum_insert hne1, Finset.sum_insert hne2, ih]
    have hl1 : lastStepExp (-(m + 1 : ℤ)) = 2 * m + 1 := by
      have hne0 : (-(m + 1 : ℤ)) ≠ 0 := by omega
      have hlt0 : (-(m + 1 : ℤ)) < 0 := by omega
      simp only [lastStepExp, hne0, hlt0, ↓reduceIte]; omega
    have hl2 : lastStepExp (m + 1 : ℤ) = 2 * m + 2 := by
      have hne0 : (m + 1 : ℤ) ≠ 0 := by omega
      have hnlt0 : ¬ (m + 1 : ℤ) < 0 := by omega
      simp only [lastStepExp, hne0, hnlt0, ↓reduceIte]; omega
    have hrhs : QAnalogue.qInt q (2 * (m + 1) + 1) =
        QAnalogue.qInt q (2 * m + 1) + q ^ (2 * m + 1) + q ^ (2 * m + 2) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, QAnalogue.qInt_succ,
        QAnalogue.qInt_succ]
    rw [hl1, hl2, hrhs, add_comm (q ^ (2 * m + 2)), ← add_assoc, add_comm (q ^ (2 * m + 1))]

private theorem mul_qInt_comm {A : Type*} [Semiring A] (q : A) (e m : ℕ) :
    q ^ e * QAnalogue.qInt q m = QAnalogue.qInt q m * q ^ e := by
  rw [QAnalogue.qInt_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_add, ← pow_add, add_comm]

/-! ### $q$-Stirling numbers of type $B$ of the second kind (definitions and boundaries) -/

/-- The $q$-Stirling number of type $B$ of the second kind
$S_q^B(n, k) = \sum_{\omega \in R_{(ii)}^B(n, k)} \mathrm{wt}(\omega)$. -/
def qStirlingSecondB {A : Type*} [Semiring A] (q : A) (n k : ℕ) : A :=
  ∑ ω ∈ typeBRGWordsSecond n k, wt q ω

/-- Definitional unfolding of `qStirlingSecondB`. -/
theorem qStirlingSecondB_def {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qStirlingSecondB q n k = ∑ ω ∈ typeBRGWordsSecond n k, wt q ω := by rfl

private theorem typeBRGWordsSecond_zero_right (n : ℕ) :
    typeBRGWordsSecond n 0 = {fun _ : Fin n ↦ (0 : ℤ)} := by
  ext ω; rw [mem_typeBRGWordsSecond, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hmax⟩; ext i; rw [typeBRGWordSecondMax_def] at hmax
    have := Finset.le_sup (f := fun j ↦ (ω j).natAbs) (Finset.mem_univ i); omega
  · rintro rfl; rw [isTypeBRGWordSecond_iff, typeBRGWordSecondMax_def]
    refine ⟨⟨fun _ ↦ by simp, fun _ ↦ Or.inl rfl, fun i _ ↦ ?_⟩,
      Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ by simp)⟩
    have hsup : (Finset.univ.filter (· < i)).sup (fun _ ↦ (0 : ℤ).natAbs) = 0 := by simp
    rw [hsup]; exact ⟨by simp [absZeroLE_iff], by simp⟩

/-- Boundary condition $S_q^B(n, 0) = 1$. -/
@[simp]
theorem qStirlingSecondB_zero_right {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qStirlingSecondB q n 0 = 1 := by
  rw [qStirlingSecondB_def, typeBRGWordsSecond_zero_right, Finset.sum_singleton, wt_eq_pow_wtExp]
  have hexp : wtExp (fun _ : Fin n ↦ (0 : ℤ)) = 0 := by
    rw [wtExp_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i.val = 0
    · exact wtStepExp_of_val_eq_zero _ hi
    · rw [wtStepExp_of_pos _ (Nat.pos_of_ne_zero hi)]; simp
  rw [hexp, pow_zero]

private theorem typeBRGWordsSecond_self :
    ∀ n : ℕ, typeBRGWordsSecond n n = {fun i : Fin n ↦ (i.1 : ℤ) + 1}
  | 0 => by
    ext ω; rw [mem_typeBRGWordsSecond, Finset.mem_singleton]
    refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun h ↦ ?_⟩
    subst h; rw [isTypeBRGWordSecond_iff, typeBRGWordSecondMax_def]
    exact ⟨⟨fun i ↦ Fin.elim0 i, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), fun i ↦ Fin.elim0 i⟩,
      Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ Fin.elim0 i)⟩
  | n + 1 => by
    ext ω; rw [Finset.mem_singleton]
    constructor
    · intro hmem
      have hω : IsTypeBRGWordSecond ω := (mem_typeBRGWordsSecond.mp hmem).1
      have hinit_le : typeBRGWordSecondMax (Fin.init ω) ≤ n := by
        rw [typeBRGWordSecondMax_def]; refine Finset.sup_le fun j _ ↦ ?_
        have h1 := isTypeBRGWordSecond_natAbs_le_idx hω j.castSucc
        change (Fin.init ω j).natAbs ≤ j.1 + 1 at h1; omega
      have hsplit := mem_typeBRGWordsSecond_succ_init_le.mp ⟨hmem, hinit_le⟩
      have hinit_eq : Fin.init ω = fun j : Fin n ↦ (j.1 : ℤ) + 1 := by
        rw [← Finset.mem_singleton, ← typeBRGWordsSecond_self n]; exact hsplit.1
      rw [← Fin.snoc_init_self ω, hinit_eq, hsplit.2]; ext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp
    · intro heq; subst heq
      rw [mem_typeBRGWordsSecond, isTypeBRGWordSecond_iff, typeBRGWordSecondMax_def]
      refine ⟨⟨fun i ↦ by omega, fun _ ↦ Or.inr rfl, fun i hi ↦ ?_⟩, ?_⟩
      · have hsup :
            (Finset.univ.filter (· < i)).sup (fun j : Fin (n + 1) ↦ ((j.1 : ℤ) + 1).natAbs) ≤
              i.1 := Finset.sup_le fun j hj ↦ by
          have := (Finset.mem_filter.mp hj).2; omega
        have hsup_ge : i.1 ≤
            (Finset.univ.filter (· < i)).sup (fun j : Fin (n + 1) ↦ ((j.1 : ℤ) + 1).natAbs) := by
          let j₀ : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
          have hj₀_mem : j₀ ∈ Finset.univ.filter (· < i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [j₀, Fin.lt_def]; omega⟩
          have hj₀_le :=
            Finset.le_sup (f := fun j : Fin (n + 1) ↦ ((j.1 : ℤ) + 1).natAbs) hj₀_mem
          have hj₀_val : ((j₀.1 : ℤ) + 1).natAbs = i.1 := by simp only [j₀]; omega
          omega
        rw [le_antisymm hsup hsup_ge]
        exact ⟨by rw [absZeroLE_iff]; omega, fun _ ↦ by omega⟩
      · apply le_antisymm
        · exact Finset.sup_le fun j _ ↦ by omega
        · have hl : (Fin.last n).1 = n := rfl
          have hle := Finset.le_sup (f := fun j : Fin (n + 1) ↦ ((j.1 : ℤ) + 1).natAbs)
            (Finset.mem_univ (Fin.last n))
          omega

/-- Boundary condition $S_q^B(n, n) = 1$. -/
@[simp]
theorem qStirlingSecondB_self {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qStirlingSecondB q n n = 1 := by
  rw [qStirlingSecondB_def, typeBRGWordsSecond_self, Finset.sum_singleton, wt_eq_pow_wtExp]
  have hexp : wtExp (fun i : Fin n ↦ (i.1 : ℤ) + 1) = 0 := by
    rw [wtExp_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i.val = 0
    · exact wtStepExp_of_val_eq_zero _ hi
    · have hip : 0 < i.val := Nat.pos_of_ne_zero hi
      rw [wtStepExp_of_pos _ hip]; dsimp only
      have hmax_le :
          ((Finset.univ.filter (· < i)).image (fun j : Fin n ↦ (j.1 : ℤ) + 1)).max'
              ⟨((⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin n).1 : ℤ) + 1,
                Finset.mem_image_of_mem _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hip⟩)⟩ <
            (i.1 : ℤ) + 1 := by
        refine (Finset.max'_lt_iff _ _).mpr fun x hx ↦ ?_
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have hjlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2; omega
      simp only [hmax_le, true_or, ↓reduceIte]
  rw [hexp, pow_zero]

private theorem typeBRGWordsSecond_eq_empty_of_lt {n k : ℕ} (h : n < k) :
    typeBRGWordsSecond n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro ω hω
  rcases mem_typeBRGWordsSecond.mp hω with ⟨hrg, hmax⟩
  have hle : typeBRGWordSecondMax ω ≤ n := by
    rw [typeBRGWordSecondMax_def]
    exact Finset.sup_le fun i _ ↦ (isTypeBRGWordSecond_iff.mp hrg).1 i
  omega

/-- Vanishing above the diagonal: $S_q^B(n, k) = 0$ for $n < k$. -/
theorem qStirlingSecondB_eq_zero_of_lt {A : Type*} [Semiring A] (q : A) {n k : ℕ} (h : n < k) :
    qStirlingSecondB q n k = 0 := by
  rw [qStirlingSecondB_def, typeBRGWordsSecond_eq_empty_of_lt h, Finset.sum_empty]

/-! ### $q,r$-Stirling numbers of type $B$ of the second kind and Props 3.2, 3.5 & 3.7 -/

/-- The $q,r$-Stirling number of type $B$ of the second kind
$S_q^B(n, k, r) = \sum_{\omega \in R_{(ii)}^B(n, k, r)} \mathrm{wt}(\omega)$. -/
def qrStirlingSecondB {A : Type*} [Semiring A] (q : A) (n k r : ℕ) : A :=
  ∑ ω ∈ typeBRRGWordsSecond n k r, wt q ω

/-- Definitional unfolding of `qrStirlingSecondB`. -/
theorem qrStirlingSecondB_def {A : Type*} [Semiring A] (q : A) (n k r : ℕ) :
    qrStirlingSecondB q n k r = ∑ ω ∈ typeBRRGWordsSecond n k r, wt q ω := by rfl

/-- At `r = 0`, $S_q^B(n, k, 0)$ specializes to $S_q^B(n, k)$. -/
@[simp]
theorem qrStirlingSecondB_zero_right {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qrStirlingSecondB q n k 0 = qStirlingSecondB q n k := by
  rw [qrStirlingSecondB_def, qStirlingSecondB_def]; congr 1; ext ω
  simp only [mem_typeBRRGWordsSecond, isTypeBRRGWordSecond_iff, and_iff_left_iff_imp]
  exact fun hω ↦ ⟨(mem_typeBRGWordsSecond.mp hω).1, Nat.zero_le n, fun i ↦ Fin.elim0 i⟩

private theorem typeBRRGWordsSecond_self_self_self (r : ℕ) :
    typeBRRGWordsSecond r r r = {fun i : Fin r ↦ (i.1 : ℤ) + 1} := by
  ext ω; rw [mem_typeBRRGWordsSecond, typeBRGWordsSecond_self r, Finset.mem_singleton]
  refine ⟨fun ⟨h, _⟩ ↦ h, ?_⟩
  rintro rfl
  have hmem : (fun i : Fin r ↦ (i.1 : ℤ) + 1) ∈ typeBRGWordsSecond r r := by
    rw [typeBRGWordsSecond_self r, Finset.mem_singleton]
  rw [isTypeBRRGWordSecond_iff]
  exact ⟨rfl, (mem_typeBRGWordsSecond.mp hmem).1, le_rfl, fun _ ↦ rfl⟩

/-- Boundary condition $S_q^B(r, r, r) = 1$. -/
@[simp]
theorem qrStirlingSecondB_self_self_self {A : Type*} [Semiring A] (q : A) (r : ℕ) :
    qrStirlingSecondB q r r r = 1 := by
  have h1 : typeBRRGWordsSecond r r r = typeBRGWordsSecond r r := by
    rw [typeBRRGWordsSecond_self_self_self, typeBRGWordsSecond_self]
  rw [qrStirlingSecondB_def, h1, ← qStirlingSecondB_def, qStirlingSecondB_self]

private theorem typeBRRGWordsSecond_eq_empty {n k r : ℕ} (h : k < r ∨ n < k ∨ n < r) :
    typeBRRGWordsSecond n k r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro ω hω
  rcases mem_typeBRRGWordsSecond.mp hω with ⟨hmem, hrrg⟩
  rcases isTypeBRRGWordSecond_iff.mp hrrg with ⟨_, hrn, hpref⟩
  rcases h with hkr | hnk | hnr
  · let i : Fin r := ⟨r - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    have hle : (ω ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩).natAbs ≤ typeBRGWordSecondMax ω := by
      rw [typeBRGWordSecondMax_def]
      exact Finset.le_sup (f := fun j ↦ (ω j).natAbs) (Finset.mem_univ _)
    rw [hpref i, (mem_typeBRGWordsSecond.mp hmem).2] at hle; simp only [i] at hle; omega
  · have := typeBRGWordsSecond_eq_empty_of_lt hnk
    rw [this] at hmem; exact Finset.notMem_empty ω hmem
  · omega

/-- Boundary vanishing: $S_q^B(n, k, r) = 0$ whenever $k < r$, $n < k$, or $n < r$. -/
theorem qrStirlingSecondB_eq_zero {A : Type*} [Semiring A] (q : A) {n k r : ℕ}
    (h : k < r ∨ n < k ∨ n < r) : qrStirlingSecondB q n k r = 0 := by
  rw [qrStirlingSecondB_def, typeBRRGWordsSecond_eq_empty h, Finset.sum_empty]

/-- Boundary condition $S_q^B(r, k, r) = \delta_{k, r}$. -/
theorem qrStirlingSecondB_self_left {A : Type*} [Semiring A] (q : A) (r k : ℕ) :
    qrStirlingSecondB q r k r = if k = r then 1 else 0 := by
  rcases lt_trichotomy k r with hlt | rfl | hgt
  · simp only [Nat.ne_of_lt hlt, ↓reduceIte]; exact qrStirlingSecondB_eq_zero q (Or.inl hlt)
  · simp only [↓reduceIte, qrStirlingSecondB_self_self_self]
  · simp only [Nat.ne_of_gt hgt, ↓reduceIte]
    exact qrStirlingSecondB_eq_zero q (Or.inr (Or.inl hgt))

/-- Column-zero evaluation $S_q^B(n + 1, 0, 0) = 1$. -/
theorem qrStirlingSecondB_succ_zero_zero {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qrStirlingSecondB q (n + 1) 0 0 = 1 := by
  rw [qrStirlingSecondB_zero_right, qStirlingSecondB_zero_right]

private theorem isTypeBRRGWordSecond_succ_of_le {n r : ℕ} (hrn : r ≤ n) {ω : Fin (n + 1) → ℤ}
    (hinit : IsTypeBRGWordSecond (Fin.init ω)) (hω : IsTypeBRGWordSecond ω) :
    IsTypeBRRGWordSecond r ω ↔ IsTypeBRRGWordSecond r (Fin.init ω) := by
  rw [isTypeBRRGWordSecond_iff, isTypeBRRGWordSecond_iff]
  refine ⟨fun ⟨_, _, hpref⟩ ↦ ⟨hinit, hrn, fun i ↦ ?_⟩,
    fun ⟨_, _, hpref⟩ ↦ ⟨hω, Nat.le_succ_of_le hrn, fun i ↦ ?_⟩⟩
  · have h := hpref i
    have heq : (Fin.init ω) ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩ =
        ω ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_succ_of_le hrn)⟩ := congrArg ω (Fin.ext rfl)
    rwa [heq]
  · have h := hpref i
    have heq : (Fin.init ω) ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩ =
        ω ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_succ_of_le hrn)⟩ := congrArg ω (Fin.ext rfl)
    rwa [← heq]

/-- Proposition 3.7: for `r ≤ n` and any `k`,
$S_q^B(n + 1, k + 1, r) = S_q^B(n, k, r) + [2(k + 1) + 1]_q S_q^B(n, k + 1, r)$ over any
semiring `A`. -/
theorem qrStirlingSecondB_succ_succ_of_le {A : Type*} [Semiring A] (q : A) {n r : ℕ}
    (hrn : r ≤ n) (k : ℕ) :
    qrStirlingSecondB q (n + 1) (k + 1) r =
      qrStirlingSecondB q n k r +
        QAnalogue.qInt q (2 * (k + 1) + 1) * qrStirlingSecondB q n (k + 1) r := by
  rw [qrStirlingSecondB_def,
    ← Finset.sum_filter_add_sum_filter_not (typeBRRGWordsSecond (n + 1) (k + 1) r)
      (fun ω ↦ typeBRGWordSecondMax (Fin.init ω) ≤ k)]
  have h1 :
      ∑ ω ∈ (typeBRRGWordsSecond (n + 1) (k + 1) r).filter
          (fun ω ↦ typeBRGWordSecondMax (Fin.init ω) ≤ k), wt q ω =
        qrStirlingSecondB q n k r := by
    rw [qrStirlingSecondB_def]
    refine Finset.sum_bij (fun ω _ ↦ Fin.init ω) ?_ ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_filter, mem_typeBRRGWordsSecond] at hω
      have hsplit := mem_typeBRGWordsSecond_succ_init_le.mp ⟨hω.1.1, hω.2⟩
      rw [mem_typeBRRGWordsSecond]
      exact ⟨hsplit.1, (isTypeBRRGWordSecond_succ_of_le hrn
        (mem_typeBRGWordsSecond.mp hsplit.1).1 (mem_typeBRGWordsSecond.mp hω.1.1).1).mp hω.1.2⟩
    · intro ω₁ hω₁ ω₂ hω₂ hinit
      rw [Finset.mem_filter, mem_typeBRRGWordsSecond] at hω₁ hω₂
      have hl₁ := (mem_typeBRGWordsSecond_succ_init_le.mp ⟨hω₁.1.1, hω₁.2⟩).2
      have hl₂ := (mem_typeBRGWordsSecond_succ_init_le.mp ⟨hω₂.1.1, hω₂.2⟩).2
      rw [← Fin.snoc_init_self ω₁, ← Fin.snoc_init_self ω₂, hinit, hl₁, hl₂]
    · intro ω' hω'
      rcases mem_typeBRRGWordsSecond.mp hω' with ⟨hmem', hrrg'⟩
      have hsplit := (@mem_typeBRGWordsSecond_succ_init_le n k (Fin.snoc ω' (k + 1 : ℤ))).mpr
        ⟨by rw [Fin.init_snoc]; exact hmem', Fin.snoc_last _ _⟩
      refine ⟨Fin.snoc ω' (k + 1 : ℤ), Finset.mem_filter.mpr ⟨?_, hsplit.2⟩, Fin.init_snoc _ _⟩
      rw [mem_typeBRRGWordsSecond]
      exact ⟨hsplit.1, (isTypeBRRGWordSecond_succ_of_le hrn
        (by rw [Fin.init_snoc]; exact (mem_typeBRGWordsSecond.mp hmem').1)
        (mem_typeBRGWordsSecond.mp hsplit.1).1).mpr (by rw [Fin.init_snoc]; exact hrrg')⟩
    · intro ω hω
      rw [Finset.mem_filter, mem_typeBRRGWordsSecond] at hω
      rw [wt_succ_eq q ω, wtStep_last_of_init_le q hω.1.1 hω.2, mul_one]
  have h2 :
      ∑ ω ∈ (typeBRRGWordsSecond (n + 1) (k + 1) r).filter
          (fun ω ↦ ¬ typeBRGWordSecondMax (Fin.init ω) ≤ k), wt q ω =
        QAnalogue.qInt q (2 * (k + 1) + 1) * qrStirlingSecondB q n (k + 1) r := by
    have hbij :
        ∑ ω ∈ (typeBRRGWordsSecond (n + 1) (k + 1) r).filter
            (fun ω ↦ ¬ typeBRGWordSecondMax (Fin.init ω) ≤ k), wt q ω =
          ∑ p ∈ typeBRRGWordsSecond n (k + 1) r ×ˢ Finset.Icc (-(k + 1 : ℤ)) (k + 1 : ℤ),
            wt q p.1 * q ^ lastStepExp p.2 := by
      symm
      refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_product, mem_typeBRRGWordsSecond] at hp
        have hsplit := (@mem_typeBRGWordsSecond_succ_init_gt n k (Fin.snoc p.1 p.2)).mpr
          ⟨by rw [Fin.init_snoc]; exact hp.1.1, by rw [Fin.snoc_last]; exact hp.2⟩
        rw [Finset.mem_filter, mem_typeBRRGWordsSecond]
        exact ⟨⟨hsplit.1, (isTypeBRRGWordSecond_succ_of_le hrn
          (by rw [Fin.init_snoc]; exact (mem_typeBRGWordsSecond.mp hp.1.1).1)
          (mem_typeBRGWordsSecond.mp hsplit.1).1).mpr (by rw [Fin.init_snoc]; exact hp.1.2)⟩,
          hsplit.2⟩
      · intro p₁ _ p₂ _ heq
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · have h := congrFun (congrArg Fin.init heq) i; rwa [Fin.init_snoc, Fin.init_snoc] at h
        · have h := congrFun heq (Fin.last n); rwa [Fin.snoc_last, Fin.snoc_last] at h
      · intro ω hω
        rw [Finset.mem_filter, mem_typeBRRGWordsSecond] at hω
        have hsplit := mem_typeBRGWordsSecond_succ_init_gt.mp ⟨hω.1.1, hω.2⟩
        have hrrg' := (isTypeBRRGWordSecond_succ_of_le hrn
          (mem_typeBRGWordsSecond.mp hsplit.1).1 (mem_typeBRGWordsSecond.mp hω.1.1).1).mp hω.1.2
        exact ⟨(Fin.init ω, ω (Fin.last n)),
          Finset.mem_product.mpr ⟨mem_typeBRRGWordsSecond.mpr ⟨hsplit.1, hrrg'⟩, hsplit.2⟩,
          Fin.snoc_init_self ω⟩
      · intro p hp
        rw [Finset.mem_product, mem_typeBRRGWordsSecond] at hp
        have hsplit := (@mem_typeBRGWordsSecond_succ_init_gt n k (Fin.snoc p.1 p.2)).mpr
          ⟨by rw [Fin.init_snoc]; exact hp.1.1, by rw [Fin.snoc_last]; exact hp.2⟩
        rw [wt_succ_eq q (Fin.snoc p.1 p.2), wtStep_last_of_init_gt q hsplit.1 hsplit.2,
          Fin.init_snoc, Fin.snoc_last]
    have hsum : ∑ x ∈ Finset.Icc (-(k + 1 : ℤ)) (k + 1 : ℤ), q ^ lastStepExp x =
        QAnalogue.qInt q (2 * (k + 1) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using sum_icc_pow_lastStepExp q (k + 1)
    rw [hbij, Finset.sum_product]; dsimp only
    simp_rw [← Finset.mul_sum, hsum]
    rw [qrStirlingSecondB_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ ↦ ?_
    rw [wt_eq_pow_wtExp, mul_qInt_comm]
  rw [h1, h2]

/-- Proposition 3.5: recurrence
$S_q^B(n + 1, k + 1) = S_q^B(n, k) + [2(k + 1) + 1]_q S_q^B(n, k + 1)$ over any semiring `A`. -/
theorem qStirlingSecondB_succ_succ {A : Type*} [Semiring A] (q : A) (n k : ℕ) :
    qStirlingSecondB q (n + 1) (k + 1) =
      qStirlingSecondB q n k +
        QAnalogue.qInt q (2 * (k + 1) + 1) * qStirlingSecondB q n (k + 1) := by
  simpa using qrStirlingSecondB_succ_succ_of_le q (Nat.zero_le n) k

/-! ### Specialization $q = 1$, Proposition 2.3, Proposition 3.2, and Intro Eq p. 153 -/

/-- Specialization of $S_q^B(n, k)$ at `q = 1` recovers `typeBStirlingSecond n k`. -/
theorem qStirlingSecondB_one {A : Type*} [Semiring A] (n k : ℕ) :
    qStirlingSecondB (1 : A) n k = (typeBStirlingSecond n k : A) := by
  rw [qStirlingSecondB_def]
  simp only [wt_one, Finset.sum_const, nsmul_eq_mul, mul_one, card_typeBRGWordsSecond]

/-- Boundary condition $S^B(n, 0) = 1$. -/
@[simp]
theorem typeBStirlingSecond_zero_right (n : ℕ) : typeBStirlingSecond n 0 = 1 := by
  simpa using qStirlingSecondB_one (A := ℕ) n 0 |>.symm.trans (qStirlingSecondB_zero_right 1 n)

/-- Boundary condition $S^B(n, n) = 1$. -/
@[simp]
theorem typeBStirlingSecond_self (n : ℕ) : typeBStirlingSecond n n = 1 := by
  simpa using qStirlingSecondB_one (A := ℕ) n n |>.symm.trans (qStirlingSecondB_self 1 n)

/-- Vanishing above the diagonal: $S^B(n, k) = 0$ for $n < k$. -/
theorem typeBStirlingSecond_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    typeBStirlingSecond n k = 0 := by
  simpa using
    qStirlingSecondB_one (A := ℕ) n k |>.symm.trans (qStirlingSecondB_eq_zero_of_lt 1 h)

/-- Proposition 2.3: recurrence
$S^B(n + 1, k + 1) = S^B(n, k) + (2(k + 1) + 1) S^B(n, k + 1)$. -/
theorem typeBStirlingSecond_succ_succ (n k : ℕ) :
    typeBStirlingSecond (n + 1) (k + 1) =
      typeBStirlingSecond n k + (2 * (k + 1) + 1) * typeBStirlingSecond n (k + 1) := by
  simpa [qStirlingSecondB_one] using qStirlingSecondB_succ_succ (1 : ℕ) n k

/-- Proposition 2.3 in `1 ≤ k < n` indexing:
$S^B(n, k) = S^B(n - 1, k - 1) + (2k + 1) S^B(n - 1, k)$. -/
theorem typeBStirlingSecond_rec {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    typeBStirlingSecond n k =
      typeBStirlingSecond (n - 1) (k - 1) + (2 * k + 1) * typeBStirlingSecond (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact typeBStirlingSecond_succ_succ m j

/-- Combinatorial `typeBStirlingSecond n k` coincides with recursive `Nat.stirlingSecondB n k`. -/
theorem typeBStirlingSecond_eq_stirlingSecondB (n k : ℕ) :
    typeBStirlingSecond n k = Nat.stirlingSecondB n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [typeBStirlingSecond_eq_zero_of_lt (Nat.succ_pos k)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [typeBStirlingSecond_succ_succ, ih k, ih (k + 1), Nat.stirlingSecondB_succ_succ]

/-- Introduction equation (p. 153): expansion of $X^n$ in the type $B$ falling Pochhammer basis
$X^n = \sum_{k=0}^{n} S^B(n, k)\, (X - 1)(X - 3)\cdots(X - (2k - 1))$ over any ring `R`. -/
theorem X_pow_eq_sum_typeBStirlingSecond_descPochhammerB (R : Type*) [Ring R] (n : ℕ) :
    (Polynomial.X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (typeBStirlingSecond n k : R) • descPochhammerB R k := by
  simp_rw [typeBStirlingSecond_eq_stirlingSecondB]
  exact X_pow_eq_sum_stirlingSecondB_descPochhammerB R n

/-- Scalar form of the introduction equation (p. 153):
$t^n = \sum_{k=0}^{n} S^B(n, k)\, (t - 1)(t - 3)\cdots(t - (2k - 1))$ for every `t : R`. -/
theorem pow_eq_sum_typeBStirlingSecond_mul_descPochhammerB_eval {R : Type*} [Ring R]
    (n : ℕ) (t : R) :
    t ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (typeBStirlingSecond n k : R) * (descPochhammerB R k).eval t := by
  simp_rw [typeBStirlingSecond_eq_stirlingSecondB]
  exact pow_eq_sum_stirlingSecondB_mul_descPochhammerB_eval n t

/-- Specialization of $S_q^B(n, k, r)$ at `q = 1` recovers `typeBRStirlingSecond n k r`. -/
theorem qrStirlingSecondB_one {A : Type*} [Semiring A] (n k r : ℕ) :
    qrStirlingSecondB (1 : A) n k r = (typeBRStirlingSecond n k r : A) := by
  rw [qrStirlingSecondB_def]
  simp only [wt_one, Finset.sum_const, nsmul_eq_mul, mul_one, card_typeBRRGWordsSecond]

/-- Boundary condition $S^B(r, r, r) = 1$. -/
@[simp]
theorem typeBRStirlingSecond_self_self_self (r : ℕ) : typeBRStirlingSecond r r r = 1 := by
  simpa using
    qrStirlingSecondB_one (A := ℕ) r r r |>.symm.trans (qrStirlingSecondB_self_self_self 1 r)

/-- Vanishing of $S^B(n, k, r)$ whenever $k < r$, $n < k$, or $n < r$. -/
theorem typeBRStirlingSecond_eq_zero {n k r : ℕ} (h : k < r ∨ n < k ∨ n < r) :
    typeBRStirlingSecond n k r = 0 := by
  simpa using qrStirlingSecondB_one (A := ℕ) n k r |>.symm.trans (qrStirlingSecondB_eq_zero 1 h)

/-- Proposition 3.2, first clause:
$S^B(n, k, r) = 0$ for $n < r$. -/
theorem typeBRStirlingSecond_eq_zero_of_lt {n k r : ℕ} (h : n < r) :
    typeBRStirlingSecond n k r = 0 :=
  typeBRStirlingSecond_eq_zero (Or.inr (Or.inr h))

/-- Proposition 3.2, second clause:
$S^B(r, k, r) = \delta_{k, r}$. -/
theorem typeBRStirlingSecond_self_left (r k : ℕ) :
    typeBRStirlingSecond r k r = if k = r then 1 else 0 := by
  simpa using qrStirlingSecondB_one (A := ℕ) r k r |>.symm.trans (qrStirlingSecondB_self_left 1 r k)

/-- Column-zero evaluation $S^B(n + 1, 0, 0) = 1$. -/
theorem typeBRStirlingSecond_succ_zero_zero (n : ℕ) : typeBRStirlingSecond (n + 1) 0 0 = 1 := by
  simp

/-- Proposition 3.2, third clause: for `r ≤ n` and any
`k`, $S^B(n + 1, k + 1, r) = S^B(n, k, r) + (2(k + 1) + 1) S^B(n, k + 1, r)$. -/
theorem typeBRStirlingSecond_succ_succ_of_le {n r : ℕ} (hrn : r ≤ n) (k : ℕ) :
    typeBRStirlingSecond (n + 1) (k + 1) r =
      typeBRStirlingSecond n k r + (2 * (k + 1) + 1) * typeBRStirlingSecond n (k + 1) r := by
  simpa [qrStirlingSecondB_one] using qrStirlingSecondB_succ_succ_of_le (1 : ℕ) hrn k

end Papers.arxiv_2401_08365
