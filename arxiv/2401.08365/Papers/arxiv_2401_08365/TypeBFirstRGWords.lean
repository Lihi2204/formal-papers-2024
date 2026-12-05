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

public import Papers.arxiv_2401_08365.SignedPermCycles

/-!
# Type B Restricted Growth Words of the First Kind and Bijection $\Phi^B$

This module formalizes restricted growth words $R^B_{(i)}(n, k)$ and $R^B_{(i)}(n, k, r)$ of
type $B$ of the first kind, the cycle bijection $\Phi^B : B_n \to R^B_{(i)}(n, \cdot)$ with its
inverse, the enumeration $|R^B_{(i)}(n, k)| = s^B(n, k)$, and the cycle-disjointness
characterization of $r$-RG-words for Eli Bagno and David Garber, *Combinatorics of
$q,r$-analogues of Stirling numbers of type $B$* (`arXiv:2401.08365`).

## Main declarations

- `Papers.arxiv_2401_08365.IsTypeBRGWordFirst`,
  `Papers.arxiv_2401_08365.typeBRGWordFirstNegLabels`,
  `Papers.arxiv_2401_08365.typeBRGWordsFirst`: restricted growth words of type $B$ of the first
  kind and the finite set $R^B_{(i)}(n, k)$.
- `Papers.arxiv_2401_08365.phiB`, `Papers.arxiv_2401_08365.phiBEquiv`,
  `Papers.arxiv_2401_08365.card_typeBRGWordsFirst`: the standard-cycle bijection $\Phi^B$ and
  the enumeration $|R^B_{(i)}(n, k)| = s^B(n, k)$.
- `Papers.arxiv_2401_08365.IsTypeBRRGWordFirst`,
  `Papers.arxiv_2401_08365.typeBRRGWordsFirst`,
  `Papers.arxiv_2401_08365.isTypeBRRGWordFirst_phiB_iff`: $r$-restricted growth words
  $R^B_{(i)}(n, k, r)$ and their cycle characterization.

## Source correspondence

- `main.tex`, lines 639–706 (Section 4.2.1, Definitions
  `\label{def_RGB_kind1}` and `\label{def_RGB_kind1_ver_r}`, bijection $\Phi^B$, and linear-order
  remark on $\preceq_{\mathrm{abslex}}$).

## Formalization Notes

- `main.tex`, lines 643–658, Definition `\label{def_RGB_kind1}`
  (`arXiv:2401.08365v2`): condition (3b) writes $(i_t, j_t - 1)$ or $(i_t, -(j_t - 1))$, which for
  negative $j_t$ (such as $\omega_7 = (1, -2)$ in line 680) gives $\pm(-3)$ instead of $\pm 1$, and
  omits injectivity of $t \mapsto (|i_t|, |j_t|)$ (without which words such as
  $(1, 1)(1, 2)(1, -2)$ at $n = 3$ would satisfy (1)–(3b) without corresponding to any signed
  permutation). Both are repaired in `IsTypeBRGWordFirst`. On line 683, the inverse description
  writes $|i_t|$ for the opening element of cycle $|i_t|$ instead of $t$ (cf. $\omega_6 = (-4, 1)$
  opening $C_4 = (6, -6)$ on lines 679–680).
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset

/-! ### Type B restricted growth words of the first kind and the bijection $\Phi^B$ -/

/-- A word $\omega : \mathrm{Fin}\,n \to \mathbb{Z} \times \mathbb{Z}$ is a restricted growth
(RG-)word of type $B$ of the first kind if its entries lie in $[\pm n] \times [\pm n]$ with
distinct absolute-value pairs, $\omega_0 = (\pm 1, 1)$ (when $n > 0$), $|i_t|$ grows by at most $1$
above the preceding maximum, new maxima satisfy $j_t = 1$, and non-new values have a predecessor
$(i_t, \pm(|j_t| - 1))$ in $\omega$. -/
def IsTypeBRGWordFirst {n : ℕ} (ω : Fin n → ℤ × ℤ) : Prop :=
  (∀ t : Fin n,
    1 ≤ (ω t).1.natAbs ∧ (ω t).1.natAbs ≤ n ∧ 1 ≤ (ω t).2.natAbs ∧ (ω t).2.natAbs ≤ n) ∧
  Function.Injective (fun t : Fin n ↦ ((ω t).1.natAbs, (ω t).2.natAbs)) ∧
  ((h0 : 0 < n) → ω ⟨0, h0⟩ = (1, 1) ∨ ω ⟨0, h0⟩ = (-1, 1)) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1.natAbs = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1 →
      (ω t).2 = 1) ∧
  (∀ t : Fin n, 0 < t.val →
    (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) →
      ∃ s : Fin n,
        ω s = ((ω t).1, ((ω t).2.natAbs : ℤ) - 1) ∨
          ω s = ((ω t).1, -(((ω t).2.natAbs : ℤ) - 1)))

@[simp]
theorem isTypeBRGWordFirst_iff {n : ℕ} {ω : Fin n → ℤ × ℤ} :
    IsTypeBRGWordFirst ω ↔
      (∀ t : Fin n,
        1 ≤ (ω t).1.natAbs ∧ (ω t).1.natAbs ≤ n ∧ 1 ≤ (ω t).2.natAbs ∧ (ω t).2.natAbs ≤ n) ∧
      Function.Injective (fun t : Fin n ↦ ((ω t).1.natAbs, (ω t).2.natAbs)) ∧
      ((h0 : 0 < n) → ω ⟨0, h0⟩ = (1, 1) ∨ ω ⟨0, h0⟩ = (-1, 1)) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1.natAbs = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1 →
          (ω t).2 = 1) ∧
      (∀ t : Fin n, 0 < t.val →
        (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) →
          ∃ s : Fin n,
            ω s = ((ω t).1, ((ω t).2.natAbs : ℤ) - 1) ∨
              ω s = ((ω t).1, -(((ω t).2.natAbs : ℤ) - 1))) := by rfl

/-- Decidability of `IsTypeBRGWordFirst`. -/
instance instDecidablePredIsTypeBRGWordFirst {n : ℕ} :
    DecidablePred (@IsTypeBRGWordFirst n) := fun ω ↦
  let P :=
    (∀ t : Fin n,
      1 ≤ (ω t).1.natAbs ∧ (ω t).1.natAbs ≤ n ∧ 1 ≤ (ω t).2.natAbs ∧ (ω t).2.natAbs ≤ n) ∧
    (∀ s t : Fin n, ((ω s).1.natAbs, (ω s).2.natAbs) = ((ω t).1.natAbs, (ω t).2.natAbs) → s = t) ∧
    (if h0 : 0 < n then ω ⟨0, h0⟩ = (1, 1) ∨ ω ⟨0, h0⟩ = (-1, 1) else True) ∧
    (∀ t : Fin n, 0 < t.val →
      (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1) ∧
    (∀ t : Fin n, 0 < t.val →
      (ω t).1.natAbs = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1 →
        (ω t).2 = 1) ∧
    (∀ t : Fin n, 0 < t.val →
      (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) →
        ∃ s : Fin n,
          ω s = ((ω t).1, ((ω t).2.natAbs : ℤ) - 1) ∨
            ω s = ((ω t).1, -(((ω t).2.natAbs : ℤ) - 1)))
  decidable_of_iff P (by
    simp only [P, isTypeBRGWordFirst_iff, Function.Injective]
    by_cases h0 : 0 < n <;> simp [h0])

/-- Transitivity of `absLexLE`. -/
theorem absLexLE_trans {p q r : ℤ × ℤ} (hpq : absLexLE p q) (hqr : absLexLE q r) :
    absLexLE p r := by
  rw [absLexLE_iff_pairLexLE] at hpq hqr ⊢
  exact pairLexLE_trans hpq hqr

/-- Totality of `absLexLE`. -/
theorem absLexLE_total (p q : ℤ × ℤ) : absLexLE p q ∨ absLexLE q p := by
  rw [absLexLE_iff_pairLexLE, absLexLE_iff_pairLexLE]
  exact pairLexLE_total _ _

/-- Antisymmetry of `absLexLE` on the entries of a type $B$ RG-word of the first kind. -/
theorem IsTypeBRGWordFirst.absLexLE_antisymm {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) {s t : Fin n} (hst : absLexLE (ω s) (ω t))
    (hts : absLexLE (ω t) (ω s)) : s = t :=
  hω.2.1 (pairLexLE_antisymm ((absLexLE_iff_pairLexLE _ _).mp hst)
    ((absLexLE_iff_pairLexLE _ _).mp hts))

/-- In a type $B$ RG-word of the first kind, $|j_t| = 1$ if and only if $j_t = 1$ and $|i_t|$
is a strict new maximum among the first coordinates. -/
theorem IsTypeBRGWordFirst.snd_natAbs_eq_one_iff {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) (t : Fin n) :
    (ω t).2.natAbs = 1 ↔
      (ω t).2 = 1 ∧
        (ω t).1.natAbs = (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1 := by
  rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
  · have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
    have ht : t = ⟨0, h0⟩ := Fin.ext ht0
    have hemp : Finset.univ.filter (· < t) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt, ht, Fin.lt_def]
      omega
    rw [hemp, Finset.sup_empty]
    rcases hω.2.2.1 h0 with h | h <;> simp [ht, h]
  · refine ⟨fun hb1 ↦ ?_, fun ⟨h2, _⟩ ↦ by simp [h2]⟩
    have hnotle : ¬ (ω t).1.natAbs ≤
        (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) := by
      intro hle
      rcases hω.2.2.2.2.2 t htpos hle with ⟨s, hs | hs⟩ <;>
        (have hs1 := (hω.1 s).2.2.1; rw [hs, hb1] at hs1; simp at hs1)
    have hle1 := hω.2.2.2.1 t htpos
    have heq : (ω t).1.natAbs =
        (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1 := by omega
    exact ⟨hω.2.2.2.2.1 t htpos heq, heq⟩

private theorem IsTypeBRGWordFirst.exists_pred_of_one_lt {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) {t : Fin n} (hb : 1 < (ω t).2.natAbs) :
    ∃ s : Fin n, (ω s).1 = (ω t).1 ∧ (ω s).2.natAbs = (ω t).2.natAbs - 1 := by
  have hne1 : (ω t).2.natAbs ≠ 1 := by omega
  have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
  have htpos : 0 < t.val := by
    by_contra h0v
    have ht : t = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0v)
    rcases hω.2.2.1 h0 with h | h
    · have := congrArg (fun p : ℤ × ℤ ↦ p.2.natAbs) (ht ▸ h); simp at this; contradiction
    · have := congrArg (fun p : ℤ × ℤ ↦ p.2.natAbs) (ht ▸ h); simp at this; contradiction
  have hle : (ω t).1.natAbs ≤ (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) := by
    have h1 := hω.2.2.2.1 t htpos
    have h2 : (ω t).1.natAbs ≠
        (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1 := fun heq ↦
      hne1 (by simp [hω.2.2.2.2.1 t htpos heq])
    omega
  rcases hω.2.2.2.2.2 t htpos hle with ⟨s, hs | hs⟩ <;>
    exact ⟨s, by simp [hs], by rw [hs]; omega⟩

private theorem IsTypeBRGWordFirst.exists_opener_same_fst {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) (t : Fin n) :
    ∃ s : Fin n, (ω s).1 = (ω t).1 ∧ (ω s).2 = 1 := by
  suffices ∀ m : ℕ, ∀ u : Fin n, (ω u).2.natAbs = m →
      ∃ s : Fin n, (ω s).1 = (ω u).1 ∧ (ω s).2 = 1 from this _ t rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u hu
    have h1 : 1 ≤ m := hu ▸ (hω.1 u).2.2.1
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact ⟨u, rfl, (hω.snd_natAbs_eq_one_iff u |>.mp hu).1⟩
    · rcases hω.exists_pred_of_one_lt (hu ▸ hgt) with ⟨v, hv1, hv2⟩
      rcases ih (m - 1) (by omega) v (by omega) with ⟨s, hs1, hs2⟩
      exact ⟨s, hs1.trans hv1, hs2⟩

private theorem IsTypeBRGWordFirst.fst_eq_of_natAbs_eq {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) {s t : Fin n} (h : (ω s).1.natAbs = (ω t).1.natAbs) :
    (ω s).1 = (ω t).1 := by
  rcases hω.exists_opener_same_fst s with ⟨s₀, hs1, hs2⟩
  rcases hω.exists_opener_same_fst t with ⟨t₀, ht1, ht2⟩
  have hst : s₀ = t₀ := hω.2.1 (by simp [hs1, hs2, ht1, ht2, h])
  rw [← hs1, hst, ht1]

/-- Number of distinct negative first-coordinate cycle labels in $\omega$,
$\#\{i_t \mid 1 \le t \le n,\; i_t < 0\}$. -/
def typeBRGWordFirstNegLabels {n : ℕ} (ω : Fin n → ℤ × ℤ) : ℕ :=
  #((Finset.univ.image (fun t : Fin n ↦ (ω t).1)).filter (· < 0))

/-- For any type $B$ RG-word of the first kind, the count of distinct negative first coordinates
equals the number of cycle openers $t$ with $i_t < 0$ and $j_t = 1$. -/
theorem IsTypeBRGWordFirst.typeBRGWordFirstNegLabels_eq_card_filter {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) :
    typeBRGWordFirstNegLabels ω = #{t : Fin n | (ω t).1 < 0 ∧ (ω t).2 = 1} := by
  symm
  rw [typeBRGWordFirstNegLabels]
  refine Finset.card_bij (fun t _ ↦ (ω t).1) ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨_, hneg, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩, hneg⟩
  · intro s hs t ht hst
    exact hω.2.1 (by simp [hst, (Finset.mem_filter.mp hs).2.2, (Finset.mem_filter.mp ht).2.2])
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxim, hxneg⟩
    rcases Finset.mem_image.mp hxim with ⟨t, _, rfl⟩
    rcases hω.exists_opener_same_fst t with ⟨s, hs1, hs2⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs1 ▸ hxneg, hs2⟩, hs1⟩

/-- The finite set $R^B_{(i)}(n, k)$ of restricted growth words of type $B$ of the first kind of
length $n$ with $k$ negative cycle labels. -/
def typeBRGWordsFirst (n k : ℕ) : Finset (Fin n → ℤ × ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ pmSet n ×ˢ pmSet n).filter
    (fun ω ↦ IsTypeBRGWordFirst ω ∧ typeBRGWordFirstNegLabels ω = k)

@[simp]
theorem mem_typeBRGWordsFirst {n k : ℕ} {ω : Fin n → ℤ × ℤ} :
    ω ∈ typeBRGWordsFirst n k ↔ IsTypeBRGWordFirst ω ∧ typeBRGWordFirstNegLabels ω = k := by
  simp only [typeBRGWordsFirst, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product,
    mem_pmSet, and_iff_right_iff_imp]
  rintro ⟨hω, _⟩ t
  have hb := hω.1 t
  refine ⟨⟨?_, hb.2.1⟩, ⟨?_, hb.2.2.2⟩⟩ <;> omega

/-- One-based rank of a cycle minimum `μ` among all cycle minima of `σ`. -/
def cycleMinRank {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : Fin n) : ℕ :=
  #{ν : Fin n | IsCycleMin σ ν ∧ ν < μ} + 1

/-- Definitional unfolding of `cycleMinRank`. -/
theorem cycleMinRank_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : Fin n) :
    cycleMinRank σ μ = #{ν : Fin n | IsCycleMin σ ν ∧ ν < μ} + 1 := by rfl

private theorem cycleMinRank_strictMono {n : ℕ} {σ : Equiv.Perm (Fin n)} {μ₁ μ₂ : Fin n}
    (h₁ : IsCycleMin σ μ₁) (hlt : μ₁ < μ₂) : cycleMinRank σ μ₁ < cycleMinRank σ μ₂ := by
  apply Nat.add_lt_add_right
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun ν hν ↦ ?_, fun heq ↦ ?_⟩
  · rcases Finset.mem_filter.mp hν with ⟨_, hmin, hνlt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin, lt_trans hνlt hlt⟩
  · have hmem : μ₁ ∈ Finset.univ.filter (fun ν ↦ IsCycleMin σ ν ∧ ν < μ₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, hlt⟩
    rw [← heq] at hmem
    exact lt_irrefl μ₁ (Finset.mem_filter.mp hmem).2.2

private theorem cycleMinRank_le_n {n : ℕ} {σ : Equiv.Perm (Fin n)} {μ : Fin n} :
    cycleMinRank σ μ ≤ n := by
  have hnotmem : μ ∉ Finset.univ.filter (fun ν : Fin n ↦ IsCycleMin σ ν ∧ ν < μ) := by simp
  have hle : #(insert μ (Finset.univ.filter (fun ν : Fin n ↦ IsCycleMin σ ν ∧ ν < μ))) ≤ n := by
    simpa using
      (insert μ (Finset.univ.filter (fun ν : Fin n ↦ IsCycleMin σ ν ∧ ν < μ))).card_le_univ
  rw [Finset.card_insert_of_notMem hnotmem] at hle
  rw [cycleMinRank_def]
  exact hle

/-- The standard-cycle mapping $\Phi^B : B_n \to (\mathrm{Fin}\,n \to \mathbb{Z} \times \mathbb{Z})$
sending a signed permutation $\pi$ to its type $B$ restricted growth word of the first kind. -/
def phiB {n : ℕ} (π : SignedPerm n) (i : Fin n) : ℤ × ℤ :=
  let μ := cycleMinOf π.perm i
  let t : ℤ := (cycleMinRank π.perm μ : ℤ)
  let loc := cycleLoc π.perm μ i
  let sgn : ℤ := if 0 < (((signedPermToPmPerm π) ^ loc) (posMemPmSet μ)).1 then 1 else -1
  ((if IsNonSplitBaseAt π μ then -1 else 1) * t, sgn * ((loc : ℤ) + 1))

/-- Applied unfolding equation for `phiB`. -/
theorem phiB_apply {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    phiB π i =
      let μ := cycleMinOf π.perm i
      let t : ℤ := (cycleMinRank π.perm μ : ℤ)
      let loc := cycleLoc π.perm μ i
      let sgn : ℤ := if 0 < (((signedPermToPmPerm π) ^ loc) (posMemPmSet μ)).1 then 1 else -1
      ((if IsNonSplitBaseAt π μ then -1 else 1) * t, sgn * ((loc : ℤ) + 1)) := by rfl

/-- Absolute value of the first coordinate of `phiB π i`. -/
theorem phiB_natAbs_fst {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    (phiB π i).1.natAbs = cycleMinRank π.perm (cycleMinOf π.perm i) := by
  dsimp only [phiB]
  by_cases h : IsNonSplitBaseAt π (cycleMinOf π.perm i)
  · rw [ite_eq_left h]; simp
  · rw [ite_eq_right h]; simp

/-- Absolute value of the second coordinate of `phiB π i`. -/
theorem phiB_natAbs_snd {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    (phiB π i).2.natAbs = cycleLoc π.perm (cycleMinOf π.perm i) i + 1 := by
  dsimp only [phiB]
  by_cases h : 0 < (((signedPermToPmPerm π) ^ (cycleLoc π.perm (cycleMinOf π.perm i) i))
    (posMemPmSet (cycleMinOf π.perm i))).1
  · rw [ite_eq_left h, one_mul]; omega
  · rw [ite_eq_right h, neg_one_mul, Int.natAbs_neg]; omega

/-- Sign characterization of the `(loc)`-th element in the signed cycle starting at `posMemPmSet μ`.
-/
theorem phiB_snd_sign_iff_odd {n : ℕ} (π : SignedPerm n) (μ : Fin n) (loc : ℕ) :
    0 < (((signedPermToPmPerm π) ^ loc) (posMemPmSet μ)).1 ↔
      ¬ Odd #{r ∈ Finset.range loc | π.IsNegative ((π.perm ^ r) μ)} := by
  rw [pow_signedPermToPmPerm_posMemPmSet]
  by_cases hodd : Odd #{r ∈ Finset.range loc | π.IsNegative ((π.perm ^ r) μ)}
  · rw [ite_eq_left hodd, val_negMemPmSet]; simp only [hodd, not_true_eq_false, iff_false]; omega
  · rw [ite_eq_right hodd, val_posMemPmSet]; simp only [hodd, not_false_eq_true, iff_true]; omega

/-- Second-coordinate opener characterization `(phiB π i).2 = 1 ↔ IsCycleMin π.perm i`. -/
theorem phiB_snd_eq_one_iff {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    (phiB π i).2 = 1 ↔ IsCycleMin π.perm i := by
  constructor
  · intro h2
    have hb1 : (phiB π i).2.natAbs = 1 := by rw [h2]; rfl
    rw [phiB_natAbs_snd] at hb1
    have hloc0 : cycleLoc π.perm (cycleMinOf π.perm i) i = 0 := by omega
    have hi : cycleMinOf π.perm i = i := by
      have := (cycleLoc_spec (sameCycle_cycleMinOf π.perm i)).2
      rwa [hloc0, pow_zero, Equiv.Perm.one_apply] at this
    exact hi ▸ isCycleMin_cycleMinOf π.perm i
  · intro hmin
    have hi : cycleMinOf π.perm i = i := cycleMinOf_self hmin
    have hloc0 : cycleLoc π.perm i i = 0 := by
      simpa using cycleLoc_pow π.perm i (unsignedCycleLen_pos π.perm i)
    have hpos : 0 < (((signedPermToPmPerm π) ^ 0) (posMemPmSet i)).1 := by simp
    dsimp only [phiB]
    rw [hi, hloc0, ite_eq_left hpos]; norm_num

/-- First-coordinate sign characterization `(phiB π i).1 < 0 ↔ IsNonSplitBaseAt π (cycleMinOf ...)`.
-/
theorem phiB_fst_lt_zero_iff {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    (phiB π i).1 < 0 ↔ IsNonSplitBaseAt π (cycleMinOf π.perm i) := by
  dsimp only [phiB]
  have hpos : (0 : ℤ) < (cycleMinRank π.perm (cycleMinOf π.perm i) : ℤ) := by simp [cycleMinRank]
  by_cases hns : IsNonSplitBaseAt π (cycleMinOf π.perm i)
  · rw [ite_eq_left hns]; simp only [hns, iff_true]; omega
  · rw [ite_eq_right hns]; simp only [hns, iff_false]; omega

/-- Every `phiB π` is a valid type $B$ restricted growth word of the first kind. -/
theorem isTypeBRGWordFirst_phiB {n : ℕ} (π : SignedPerm n) :
    IsTypeBRGWordFirst (phiB π) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [phiB_natAbs_fst, phiB_natAbs_snd]
    have hloc := (cycleLoc_spec (sameCycle_cycleMinOf π.perm i)).1
    have hlen := unsignedCycleLen_le π.perm (cycleMinOf π.perm i)
    have hrk := cycleMinRank_le_n (σ := π.perm) (μ := cycleMinOf π.perm i)
    have hrk1 : 1 ≤ cycleMinRank π.perm (cycleMinOf π.perm i) := by simp [cycleMinRank]
    exact ⟨hrk1, hrk, by omega, by omega⟩
  · intro i j hij
    simp only [Prod.mk.injEq, phiB_natAbs_fst] at hij
    have hμ : cycleMinOf π.perm i = cycleMinOf π.perm j := by
      rcases lt_trichotomy (cycleMinOf π.perm i) (cycleMinOf π.perm j) with hlt | heq | hgt
      · exact absurd hij.1 (ne_of_lt (cycleMinRank_strictMono (isCycleMin_cycleMinOf π.perm i) hlt))
      · exact heq
      · exact absurd hij.1 (ne_of_gt (cycleMinRank_strictMono (isCycleMin_cycleMinOf π.perm j) hgt))
    have hloc2 := hij.2
    rw [phiB_natAbs_snd, phiB_natAbs_snd] at hloc2
    have hloc : cycleLoc π.perm (cycleMinOf π.perm i) i =
        cycleLoc π.perm (cycleMinOf π.perm j) j := by omega
    rw [← (cycleLoc_spec (sameCycle_cycleMinOf π.perm i)).2, hloc, hμ,
      (cycleLoc_spec (sameCycle_cycleMinOf π.perm j)).2]
  · intro h0
    let z : Fin n := ⟨0, h0⟩
    have hmin : IsCycleMin π.perm z := isCycleMin_iff.mpr fun _ _ ↦ Fin.le_def.mpr (Nat.zero_le _)
    have hμ : cycleMinOf π.perm z = z := cycleMinOf_self hmin
    have hrk : cycleMinRank π.perm z = 1 := by
      simp only [cycleMinRank, Nat.add_eq_right, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ν _ h; exact absurd (Fin.le_def.mpr (Nat.zero_le ν.1)) (not_le_of_gt h.2)
    have h2 : (phiB π z).2 = 1 := (phiB_snd_eq_one_iff π z).mpr hmin
    have h1 : (phiB π z).1.natAbs = 1 := by rw [phiB_natAbs_fst, hμ, hrk]
    rcases Int.natAbs_eq (phiB π z).1 with hf | hf <;> [left; right]
    · exact Prod.ext (by rw [hf, h1]; rfl) h2
    · exact Prod.ext (by rw [hf, h1]; rfl) h2
  · intro t _
    rw [phiB_natAbs_fst]
    let μ := cycleMinOf π.perm t
    rcases lt_or_eq_of_le (cycleMinOf_le π.perm t) with hμlt | hμeq
    · have hμμ : cycleMinOf π.perm μ = μ := cycleMinOf_self (isCycleMin_cycleMinOf π.perm t)
      have hle := Finset.le_sup (s := Finset.univ.filter (· < t))
        (f := fun s ↦ (phiB π s).1.natAbs)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμlt⟩)
      rw [phiB_natAbs_fst, hμμ] at hle
      exact le_trans hle (Nat.le_succ _)
    · change cycleMinRank π.perm μ ≤ _; rw [show μ = t from hμeq]
      by_cases hemp : (Finset.univ.filter (fun ν : Fin n ↦ IsCycleMin π.perm ν ∧ ν < t)).Nonempty
      · let ν₀ := (Finset.univ.filter (fun ν : Fin n ↦ IsCycleMin π.perm ν ∧ ν < t)).max' hemp
        have hν₀ := Finset.mem_filter.mp (Finset.max'_mem _ hemp)
        have hνμ : cycleMinOf π.perm ν₀ = ν₀ := cycleMinOf_self hν₀.2.1
        have hsub : Finset.univ.filter (fun ν : Fin n ↦ IsCycleMin π.perm ν ∧ ν < t) =
            insert ν₀ (Finset.univ.filter (fun ν : Fin n ↦ IsCycleMin π.perm ν ∧ ν < ν₀)) := by
          ext α
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨fun ⟨hmin, hαt⟩ ↦ ?_, fun h ↦ ?_⟩
          · have hle_max : α ≤ ν₀ := Finset.le_max'
              (Finset.univ.filter (fun ν : Fin n ↦ IsCycleMin π.perm ν ∧ ν < t)) α
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin, hαt⟩)
            rcases eq_or_lt_of_le hle_max with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hmin, hlt⟩
          · rcases h with rfl | ⟨hmin, hlt⟩
            · exact hν₀.2
            · exact ⟨hmin, lt_trans hlt hν₀.2.2⟩
        have hnotmem : ν₀ ∉ Finset.univ.filter (fun ν : Fin n ↦ IsCycleMin π.perm ν ∧ ν < ν₀) := by
          simp
        have hrk : cycleMinRank π.perm t = cycleMinRank π.perm ν₀ + 1 := by
          rw [cycleMinRank, hsub, Finset.card_insert_of_notMem hnotmem, cycleMinRank]
        have hsup := Finset.le_sup (s := Finset.univ.filter (· < t))
          (f := fun s ↦ (phiB π s).1.natAbs)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν₀.2.2⟩)
        rw [phiB_natAbs_fst, hνμ] at hsup; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [cycleMinRank, hemp, Finset.card_empty]
        exact Nat.le_add_left _ _
  · intro t _ heq
    rw [phiB_natAbs_fst] at heq
    apply (phiB_snd_eq_one_iff π t).mpr
    have hμeq : cycleMinOf π.perm t = t := by
      by_contra hne
      let μ := cycleMinOf π.perm t
      have hlt : μ < t := lt_of_le_of_ne (cycleMinOf_le π.perm t) hne
      have hμμ : cycleMinOf π.perm μ = μ := cycleMinOf_self (isCycleMin_cycleMinOf π.perm t)
      have hle := Finset.le_sup (s := Finset.univ.filter (· < t))
        (f := fun s ↦ (phiB π s).1.natAbs)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [phiB_natAbs_fst, hμμ] at hle
      change cycleMinRank π.perm μ = _ at heq; omega
    exact hμeq ▸ isCycleMin_cycleMinOf π.perm t
  · intro t _ hle
    rw [phiB_natAbs_fst] at hle
    let μ := cycleMinOf π.perm t
    have hμlt : μ < t := by
      apply lt_of_le_of_ne (cycleMinOf_le π.perm t) (fun hμeq ↦ ?_)
      have hsup : (Finset.univ.filter (· < t)).sup (fun s ↦ (phiB π s).1.natAbs) <
          cycleMinRank π.perm μ := by
        rw [Finset.sup_lt_iff (by simp [cycleMinRank])]
        intro s hs
        rw [phiB_natAbs_fst]
        apply cycleMinRank_strictMono (isCycleMin_cycleMinOf π.perm s)
        have hslt : s < t := (Finset.mem_filter.mp hs).2
        rw [← hμeq] at hslt
        exact lt_of_le_of_lt (cycleMinOf_le π.perm s) hslt
      change cycleMinRank π.perm μ ≤ _ at hle
      omega
    have hspec := cycleLoc_spec (sameCycle_cycleMinOf π.perm t)
    have hlocpos : 0 < cycleLoc π.perm μ t := by
      by_contra h0
      have hzeq : cycleLoc π.perm μ t = 0 := by omega
      have := hspec.2; rw [hzeq, pow_zero, Equiv.Perm.one_apply] at this
      exact ne_of_lt hμlt this
    let s := (π.perm ^ (cycleLoc π.perm μ t - 1)) μ
    have hsμ : cycleMinOf π.perm s = μ := cycleMinOf_pow (isCycleMin_cycleMinOf π.perm t) _
    have hloc_lt : cycleLoc π.perm μ t - 1 < unsignedCycleLen π.perm μ :=
      lt_of_le_of_lt (Nat.sub_le _ _) hspec.1
    have hsloc : cycleLoc π.perm μ s = cycleLoc π.perm μ t - 1 :=
      cycleLoc_pow π.perm μ hloc_lt
    have h1 : (phiB π s).1 = (phiB π t).1 := by dsimp only [phiB]; rw [hsμ]
    have h2s := phiB_natAbs_snd π s
    have h2t := phiB_natAbs_snd π t
    rw [hsμ, hsloc] at h2s
    dsimp only [μ] at hlocpos h2s
    have h2 : (phiB π s).2.natAbs = (phiB π t).2.natAbs - 1 := by omega
    have h2t_pos : 1 ≤ (phiB π t).2.natAbs := by omega
    refine ⟨s, ?_⟩
    rcases Int.natAbs_eq (phiB π s).2 with hs2 | hs2 <;> [left; right]
    · exact Prod.ext h1 (by rw [hs2, h2]; omega)
    · exact Prod.ext h1 (by rw [hs2, h2]; omega)

private theorem typeBRGWordFirstNegLabels_phiB {n : ℕ} (π : SignedPerm n) :
    typeBRGWordFirstNegLabels (phiB π) = nonSplitCycleCount π := by
  rw [(isTypeBRGWordFirst_phiB π).typeBRGWordFirstNegLabels_eq_card_filter,
    nonSplitCycleCount_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nonSplitCycleMinima,
    phiB_snd_eq_one_iff, phiB_fst_lt_zero_iff]
  refine ⟨fun ⟨hns, hmin⟩ ↦ ⟨hmin, ?_⟩, fun ⟨hmin, hns⟩ ↦ ⟨?_, hmin⟩⟩
  · rwa [cycleMinOf_self hmin] at hns
  · rwa [cycleMinOf_self hmin]

private theorem phiB_injective {n : ℕ} : Function.Injective (@phiB n) := by
  intro π₁ π₂ h
  have hω : ∀ i, phiB π₁ i = phiB π₂ i := congrFun h
  have hmin : ∀ i, IsCycleMin π₁.perm i ↔ IsCycleMin π₂.perm i := fun i ↦ by
    rw [← phiB_snd_eq_one_iff, ← phiB_snd_eq_one_iff, hω i]
  have hrk : ∀ μ, cycleMinRank π₁.perm μ = cycleMinRank π₂.perm μ := fun μ ↦ by
    simp only [cycleMinRank, hmin]
  have hμ : ∀ i, cycleMinOf π₁.perm i = cycleMinOf π₂.perm i := fun i ↦ by
    have heq : cycleMinRank π₁.perm (cycleMinOf π₁.perm i) =
        cycleMinRank π₁.perm (cycleMinOf π₂.perm i) := by
      rw [← phiB_natAbs_fst, hω i, phiB_natAbs_fst, ← hrk]
    have hm1 := isCycleMin_cycleMinOf π₁.perm i
    have hm2 := (hmin _).mpr (isCycleMin_cycleMinOf π₂.perm i)
    rcases lt_trichotomy (cycleMinOf π₁.perm i) (cycleMinOf π₂.perm i) with hlt | hq | hgt
    · exact absurd heq (ne_of_lt (cycleMinRank_strictMono hm1 hlt))
    · exact hq
    · exact absurd heq.symm (ne_of_lt (cycleMinRank_strictMono hm2 hgt))
  have hloc : ∀ i, cycleLoc π₁.perm (cycleMinOf π₁.perm i) i =
      cycleLoc π₂.perm (cycleMinOf π₂.perm i) i := fun i ↦ by
    have h2 := congrArg (fun p : ℤ × ℤ ↦ p.2.natAbs) (hω i)
    rw [phiB_natAbs_snd, phiB_natAbs_snd] at h2; omega
  have horb : ∀ μ, IsCycleMin π₁.perm μ →
      Finset.univ.filter (π₁.perm.SameCycle μ) = Finset.univ.filter (π₂.perm.SameCycle μ) := by
    intro μ hμ1
    have hμ2 := (hmin μ).mp hμ1
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hj ↦ by
        have := cycleMinOf_eq_iff.mpr ⟨hμ1, hj⟩; rw [hμ j] at this
        exact (cycleMinOf_eq_iff.mp this).2,
      fun hj ↦ by
        have := cycleMinOf_eq_iff.mpr ⟨hμ2, hj⟩; rw [← hμ j] at this
        exact (cycleMinOf_eq_iff.mp this).2⟩
  have hlen : ∀ μ, IsCycleMin π₁.perm μ →
      unsignedCycleLen π₁.perm μ = unsignedCycleLen π₂.perm μ := fun μ hμ1 ↦ by
    simp only [unsignedCycleLen_def, horb μ hμ1]
  have hpow_eq : ∀ μ, IsCycleMin π₁.perm μ → ∀ r ≤ unsignedCycleLen π₁.perm μ,
      ((signedPermToPmPerm π₁) ^ r) (posMemPmSet μ) =
        ((signedPermToPmPerm π₂) ^ r) (posMemPmSet μ) := by
    intro μ hμ1 r hr
    rcases lt_or_eq_of_le hr with hrlt | rfl
    · let j := (π₁.perm ^ r) μ
      have hjμ1 : cycleMinOf π₁.perm j = μ := cycleMinOf_pow hμ1 r
      have hjloc1 : cycleLoc π₁.perm μ j = r := cycleLoc_pow π₁.perm μ hrlt
      have hj2 : (π₂.perm ^ r) μ = j := by
        have hsp := (cycleLoc_spec (sameCycle_cycleMinOf π₂.perm j)).2
        have hloc_eq : cycleLoc π₂.perm (cycleMinOf π₂.perm j) j = r := by
          rw [← hloc j, hjμ1, hjloc1]
        rwa [hloc_eq, ← hμ j, hjμ1] at hsp
      have hsgn : (0 < (((signedPermToPmPerm π₁) ^ r) (posMemPmSet μ)).1) ↔
          (0 < (((signedPermToPmPerm π₂) ^ r) (posMemPmSet μ)).1) := by
        have h2eq : (phiB π₁ j).2 = (phiB π₂ j).2 := congrArg Prod.snd (hω j)
        have hμ2j : cycleMinOf π₂.perm j = μ := by rw [← hμ j, hjμ1]
        have hl2j : cycleLoc π₂.perm μ j = r := by
          have := hloc j; rw [hjμ1, hjloc1, hμ2j] at this; exact this.symm
        dsimp only [phiB] at h2eq
        rw [hjμ1, hjloc1, hμ2j, hl2j] at h2eq
        by_cases hp1 : 0 < (((signedPermToPmPerm π₁) ^ r) (posMemPmSet μ)).1
        · rw [ite_eq_left hp1] at h2eq
          by_cases hp2 : 0 < (((signedPermToPmPerm π₂) ^ r) (posMemPmSet μ)).1
          · exact iff_of_true hp1 hp2
          · rw [ite_eq_right hp2] at h2eq; omega
        · rw [ite_eq_right hp1] at h2eq
          by_cases hp2 : 0 < (((signedPermToPmPerm π₂) ^ r) (posMemPmSet μ)).1
          · rw [ite_eq_left hp2] at h2eq; omega
          · exact iff_of_false hp1 hp2
      rw [pow_signedPermToPmPerm_posMemPmSet, pow_signedPermToPmPerm_posMemPmSet, hj2]
      rw [phiB_snd_sign_iff_odd, phiB_snd_sign_iff_odd, not_iff_not] at hsgn
      by_cases ho1 : Odd #{s ∈ Finset.range r | π₁.IsNegative ((π₁.perm ^ s) μ)}
      · rw [ite_eq_left ho1, ite_eq_left (hsgn.mp ho1)]
      · rw [ite_eq_right ho1, ite_eq_right (mt hsgn.mpr ho1)]
    · have hL2 : unsignedCycleLen π₁.perm μ = unsignedCycleLen π₂.perm μ := hlen μ hμ1
      have hns : IsNonSplitBaseAt π₁ μ ↔ IsNonSplitBaseAt π₂ μ := by
        have h1 := phiB_fst_lt_zero_iff π₁ μ
        have h2 := phiB_fst_lt_zero_iff π₂ μ
        rw [cycleMinOf_self hμ1] at h1
        rw [cycleMinOf_self ((hmin μ).mp hμ1)] at h2
        rw [← h1, ← h2, hω μ]
      have ho1 : Odd #{s ∈ Finset.range (unsignedCycleLen π₁.perm μ) |
          π₁.IsNegative ((π₁.perm ^ s) μ)} ↔ IsNonSplitBaseAt π₁ μ := by
        rw [isNonSplitBaseAt_iff_odd_card_neg, ← image_range_unsignedCycleLen π₁.perm μ,
          Finset.filter_image, Finset.card_image_of_injOn (fun a ha b hb ↦
            pow_injOn_range_unsignedCycleLen π₁.perm μ
              (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
              (Finset.mem_range.mp (Finset.mem_filter.mp hb).1))]
      have ho2 : Odd #{s ∈ Finset.range (unsignedCycleLen π₂.perm μ) |
          π₂.IsNegative ((π₂.perm ^ s) μ)} ↔ IsNonSplitBaseAt π₂ μ := by
        rw [isNonSplitBaseAt_iff_odd_card_neg, ← image_range_unsignedCycleLen π₂.perm μ,
          Finset.filter_image, Finset.card_image_of_injOn (fun a ha b hb ↦
            pow_injOn_range_unsignedCycleLen π₂.perm μ
              (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
              (Finset.mem_range.mp (Finset.mem_filter.mp hb).1))]
      rw [pow_signedPermToPmPerm_posMemPmSet, pow_signedPermToPmPerm_posMemPmSet,
        pow_unsignedCycleLen_apply, hL2, pow_unsignedCycleLen_apply, ← hL2]
      by_cases hn : IsNonSplitBaseAt π₁ μ
      · rw [ite_eq_left (ho1.mpr hn), ite_eq_left (hL2 ▸ ho2.mpr (hns.mp hn))]
      · rw [ite_eq_right (mt ho1.mp hn), ite_eq_right (hL2 ▸ mt ho2.mp (mt hns.mpr hn))]
  apply SignedPerm.eq_of_forall_signedVal
  intro i
  let μ := cycleMinOf π₁.perm i
  have hμ1 : IsCycleMin π₁.perm μ := isCycleMin_cycleMinOf π₁.perm i
  let r := cycleLoc π₁.perm μ i
  have hsp := cycleLoc_spec (sameCycle_cycleMinOf π₁.perm i)
  have hxr := hpow_eq μ hμ1 r (Nat.le_of_lt hsp.1)
  have hxr1 := hpow_eq μ hμ1 (r + 1) hsp.1
  rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← hxr] at hxr1
  have hx_cases : ((signedPermToPmPerm π₁) ^ r) (posMemPmSet μ) = posMemPmSet i ∨
      ((signedPermToPmPerm π₁) ^ r) (posMemPmSet μ) = negMemPmSet i := by
    rw [pow_signedPermToPmPerm_posMemPmSet, hsp.2]
    by_cases ho : Odd #{s ∈ Finset.range r | π₁.IsNegative ((π₁.perm ^ s) μ)}
    · exact Or.inr (ite_eq_left ho)
    · exact Or.inl (ite_eq_right ho)
  have hact : signedPermToPmPerm π₁ (posMemPmSet i) = signedPermToPmPerm π₂ (posMemPmSet i) := by
    rcases hx_cases with hpos | hneg
    · rwa [hpos] at hxr1
    · rw [hneg, ← pmNeg_posMemPmSet, signedPermToPmPerm_pmNeg, signedPermToPmPerm_pmNeg] at hxr1
      exact (pmNeg_involutive n).injective hxr1
  simpa [val_signedPermToPmPerm_posMemPmSet] using congrArg Subtype.val hact

private def fiberB {n : ℕ} (ω : Fin n → ℤ × ℤ) (k : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun t : Fin n ↦ (ω t).1.natAbs = k)).image (fun t ↦ (ω t).2.natAbs)

private theorem IsTypeBRGWordFirst.mem_fiberB_iff {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) (i : Fin n) :
    let S := fiberB ω (ω i).1.natAbs
    have hne : S.Nonempty := ⟨(ω i).2.natAbs, Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩
    ∀ x : ℕ, x ∈ S ↔ 1 ≤ x ∧ x ≤ S.max' hne := by
  intro S hne x
  refine ⟨fun hx ↦ ?_, fun ⟨hx1, hxM⟩ ↦ ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact ⟨(hω.1 t).2.2.1, Finset.le_max' S _ hx⟩
  · have hMmem : S.max' hne ∈ S := Finset.max'_mem S hne
    suffices ∀ d : ℕ, 1 ≤ S.max' hne - d → S.max' hne - d ∈ S by
      have := this (S.max' hne - x) (by omega); rwa [Nat.sub_sub_self hxM] at this
    intro d
    induction d with
    | zero => intro _; simpa using hMmem
    | succ d ih =>
      intro hd1
      rcases Finset.mem_image.mp (ih (by omega)) with ⟨t, ht, htb⟩
      have hta : (ω t).1.natAbs = (ω i).1.natAbs := (Finset.mem_filter.mp ht).2
      rcases hω.exists_pred_of_one_lt (t := t) (by omega) with ⟨s, hs1, hs2⟩
      exact Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, by rw [hs1, hta]⟩, by omega⟩

private def findPair {n : ℕ} (ω : Fin n → ℤ × ℤ) (k m : ℕ) (fb : Fin n) : Fin n :=
  let S := Finset.univ.filter (fun s : Fin n ↦ (ω s).1.natAbs = k ∧ (ω s).2.natAbs = m)
  if h : S.Nonempty then S.min' h else fb

private theorem IsTypeBRGWordFirst.findPair_spec {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (_hω : IsTypeBRGWordFirst ω) {k m : ℕ} (hm : m ∈ fiberB ω k) (fb : Fin n) :
    (ω (findPair ω k m fb)).1.natAbs = k ∧ (ω (findPair ω k m fb)).2.natAbs = m := by
  rcases Finset.mem_image.mp hm with ⟨t, ht, htb⟩
  have hne : (Finset.univ.filter (fun s : Fin n ↦
      (ω s).1.natAbs = k ∧ (ω s).2.natAbs = m)).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2, htb⟩⟩
  simp only [findPair, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

private def invPhiBNext {n : ℕ} (ω : Fin n → ℤ × ℤ) (i : Fin n) : Fin n :=
  let k := (ω i).1.natAbs
  let x := (ω i).2.natAbs
  if x + 1 ∈ fiberB ω k then findPair ω k (x + 1) i else findPair ω k 1 i

private theorem IsTypeBRGWordFirst.invPhiBNext_injective {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) : Function.Injective (invPhiBNext ω) := by
  intro i j hij
  have hspec_next : ∀ u : Fin n,
      (ω (invPhiBNext ω u)).1.natAbs = (ω u).1.natAbs ∧
      (ω (invPhiBNext ω u)).2.natAbs =
        if (ω u).2.natAbs + 1 ∈ fiberB ω (ω u).1.natAbs then (ω u).2.natAbs + 1 else 1 := by
    intro u
    by_cases hs : (ω u).2.natAbs + 1 ∈ fiberB ω (ω u).1.natAbs
    · have hsp := hω.findPair_spec hs u
      dsimp only [invPhiBNext]; rw [ite_eq_left hs, ite_eq_left hs]; exact ⟨hsp.1, hsp.2⟩
    · have h1 : 1 ∈ fiberB ω (ω u).1.natAbs := (hω.mem_fiberB_iff u 1).mpr
        ⟨le_rfl, le_trans (hω.1 u).2.2.1
          (Finset.le_max' (fiberB ω (ω u).1.natAbs) (ω u).2.natAbs
            (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩))⟩
      have hsp := hω.findPair_spec h1 u
      dsimp only [invPhiBNext]; rw [ite_eq_right hs, ite_eq_right hs]; exact ⟨hsp.1, hsp.2⟩
  obtain ⟨hi1, hi2⟩ := hspec_next i
  obtain ⟨hj1, hj2⟩ := hspec_next j
  rw [hij] at hi1 hi2
  have hk : (ω i).1.natAbs = (ω j).1.natAbs := hi1.symm.trans hj1
  have hmi := hω.mem_fiberB_iff i
  have hbiM := (hmi (ω i).2.natAbs).mp (Finset.mem_image.mpr ⟨i, by simp, rfl⟩) |>.2
  have hbjM := (hmi (ω j).2.natAbs).mp (Finset.mem_image.mpr ⟨j, by simp [hk], rfl⟩) |>.2
  have hb_eq : (ω i).2.natAbs = (ω j).2.natAbs := by
    by_cases hsi : (ω i).2.natAbs + 1 ∈ fiberB ω (ω i).1.natAbs <;>
      by_cases hsj : (ω j).2.natAbs + 1 ∈ fiberB ω (ω j).1.natAbs
    · rw [ite_eq_left hsi] at hi2; rw [ite_eq_left hsj] at hj2; omega
    · rw [ite_eq_left hsi] at hi2; rw [ite_eq_right hsj] at hj2; have := (hω.1 i).2.2.1; omega
    · rw [ite_eq_right hsi] at hi2; rw [ite_eq_left hsj] at hj2; have := (hω.1 j).2.2.1; omega
    · have hni := mt (hmi ((ω i).2.natAbs + 1)).mpr hsi
      have hnj := mt (hmi ((ω j).2.natAbs + 1)).mpr (hk ▸ hsj)
      omega
  exact hω.2.1 (Prod.ext hk hb_eq)

private def invPhiB {n : ℕ} (ω : Fin n → ℤ × ℤ) (hω : IsTypeBRGWordFirst ω) : SignedPerm n where
  perm := permOfInj (invPhiBNext ω) hω.invPhiBNext_injective
  sign := fun i ↦
    if (ω i).2.natAbs + 1 ∈ fiberB ω (ω i).1.natAbs then
      xor (decide ((ω i).2 < 0)) (decide ((ω (invPhiBNext ω i)).2 < 0))
    else
      xor (decide ((ω i).2 < 0)) (decide ((ω i).1 < 0))

private theorem IsTypeBRGWordFirst.prefMax_eq_card_openers {n : ℕ} {ω : Fin n → ℤ × ℤ}
    (hω : IsTypeBRGWordFirst ω) (r : ℕ) (hr : r ≤ n) :
    (Finset.univ.filter (fun s : Fin n ↦ s.val < r)).sup (fun s ↦ (ω s).1.natAbs) =
      #{s : Fin n | s.val < r ∧ (ω s).2 = 1} := by
  induction r with
  | zero =>
    have h1 : Finset.univ.filter (fun s : Fin n ↦ s.val < 0) = ∅ := by ext; simp
    have h2 : Finset.univ.filter (fun s : Fin n ↦ s.val < 0 ∧ (ω s).2 = 1) = ∅ := by ext; simp
    rw [h1, h2, Finset.sup_empty, Finset.card_empty]; rfl
  | succ r ih =>
    let t : Fin n := ⟨r, hr⟩
    have hih := ih (Nat.le_of_succ_le hr)
    have hfilt : Finset.univ.filter (fun s : Fin n ↦ s.val < r + 1) =
        insert t (Finset.univ.filter (fun s : Fin n ↦ s.val < r)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, t]; omega
    have hlt_eq : Finset.univ.filter (· < t) = Finset.univ.filter (fun s : Fin n ↦ s.val < r) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, t]
    rw [hfilt, Finset.sup_insert, hih]
    by_cases ht1 : (ω t).2 = 1
    · have ha : (ω t).1.natAbs = #{s : Fin n | s.val < r ∧ (ω s).2 = 1} + 1 := by
        have := (hω.snd_natAbs_eq_one_iff t).mp (by simp [ht1]) |>.2
        rwa [hlt_eq, hih] at this
      have hcard : Finset.univ.filter (fun s : Fin n ↦ s.val < r + 1 ∧ (ω s).2 = 1) =
          insert t (Finset.univ.filter (fun s : Fin n ↦ s.val < r ∧ (ω s).2 = 1)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, t]
        constructor
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ h1) with hsr | hsr
          · exact Or.inl hsr
          · exact Or.inr ⟨hsr, h2⟩
        · rintro (hsr | ⟨h1, h2⟩)
          · exact ⟨by omega, (Fin.ext hsr : s = t) ▸ ht1⟩
          · exact ⟨by omega, h2⟩
      have hnotmem : t ∉ Finset.univ.filter (fun s : Fin n ↦ s.val < r ∧ (ω s).2 = 1) := by
        simp [t]
      rw [ha, hcard, Finset.card_insert_of_notMem hnotmem]; omega
    · have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
      have htpos : 0 < t.val := by
        by_contra h0v
        have ht0 : t = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0v)
        rcases hω.2.2.1 h0 with h | h <;>
          (have := congrArg Prod.snd (ht0 ▸ h); exact ht1 (by simpa using this))
      have hle : (ω t).1.natAbs ≤ #{s : Fin n | s.val < r ∧ (ω s).2 = 1} := by
        have h2 := hω.2.2.2.1 t htpos
        have h3 : (ω t).1.natAbs ≠
            (Finset.univ.filter (· < t)).sup (fun s ↦ (ω s).1.natAbs) + 1 :=
          fun heq ↦ ht1 (hω.2.2.2.2.1 t htpos heq)
        rw [hlt_eq, hih] at h2 h3; omega
      have hcard : Finset.univ.filter (fun s : Fin n ↦ s.val < r + 1 ∧ (ω s).2 = 1) =
          Finset.univ.filter (fun s : Fin n ↦ s.val < r ∧ (ω s).2 = 1) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
        by_contra hge
        have hst : s = t := Fin.ext (by change s.val = r; omega)
        exact ht1 (hst ▸ h2)
      rw [hcard]; change max _ _ = _; omega

private theorem phiB_invPhiB {n : ℕ} {ω : Fin n → ℤ × ℤ} (hω : IsTypeBRGWordFirst ω) :
    phiB (invPhiB ω hω) = ω := by
  let π := invPhiB ω hω
  have hpow_step : ∀ (i₀ : Fin n) (hi₀ : (ω i₀).2 = 1),
      let k := (ω i₀).1.natAbs
      have hne : (fiberB ω k).Nonempty :=
        ⟨1, Finset.mem_image.mpr ⟨i₀, by simp [k], by simp [hi₀]⟩⟩
      let L := (fiberB ω k).max' hne
      (∀ r < L, (ω ((π.perm ^ r) i₀)).1.natAbs = k ∧ (ω ((π.perm ^ r) i₀)).2.natAbs = r + 1) ∧
      (π.perm ^ L) i₀ = i₀ ∧ unsignedCycleLen π.perm i₀ = L := by
    intro i₀ hi₀ k hne L
    have hmem_iff := hω.mem_fiberB_iff i₀
    have hLpos : 0 < L :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.le_max' _ 1 (Finset.mem_image.mpr ⟨i₀, by simp [k], by simp [hi₀]⟩))
    have hiter : ∀ r < L,
        (ω ((π.perm ^ r) i₀)).1.natAbs = k ∧ (ω ((π.perm ^ r) i₀)).2.natAbs = r + 1 := by
      intro r
      induction r with
      | zero => intro _; simp [k, hi₀]
      | succ r ih =>
        intro hrL
        obtain ⟨ha, hb⟩ := ih (by omega)
        have hmem' : (ω ((π.perm ^ r) i₀)).2.natAbs + 1 ∈
            fiberB ω (ω ((π.perm ^ r) i₀)).1.natAbs := by
          rw [ha, hb]; exact (hmem_iff _).mpr ⟨by omega, by change r + 1 + 1 ≤ L; omega⟩
        have hsp := hω.findPair_spec hmem' ((π.perm ^ r) i₀)
        have hstep : (π.perm ^ (r + 1)) i₀ = invPhiBNext ω ((π.perm ^ r) i₀) := by
          rw [pow_succ', Equiv.Perm.mul_apply]; exact permOfInj_apply _ _ _
        rw [hstep]; dsimp only [invPhiBNext]; rw [ite_eq_left hmem']
        exact ⟨by simpa [ha] using hsp.1, by simpa [hb] using hsp.2⟩
    have hpowL : (π.perm ^ L) i₀ = i₀ := by
      obtain ⟨ha, hb⟩ := hiter (L - 1) (by omega)
      have hnotsucc : (ω ((π.perm ^ (L - 1)) i₀)).2.natAbs + 1 ∉
          fiberB ω (ω ((π.perm ^ (L - 1)) i₀)).1.natAbs := by
        rw [ha, hb]; intro hm
        have hle := (hmem_iff _).mp hm |>.2
        change (L - 1) + 1 + 1 ≤ L at hle; omega
      have h1mem : 1 ∈ fiberB ω (ω ((π.perm ^ (L - 1)) i₀)).1.natAbs := by
        rw [ha]; exact Finset.mem_image.mpr ⟨i₀, by simp [k], by simp [hi₀]⟩
      have hsp := hω.findPair_spec h1mem ((π.perm ^ (L - 1)) i₀)
      have hstep : (π.perm ^ L) i₀ = invPhiBNext ω ((π.perm ^ (L - 1)) i₀) := by
        conv_lhs => rw [← Nat.sub_add_cancel hLpos, pow_succ', Equiv.Perm.mul_apply]
        exact permOfInj_apply _ _ _
      rw [hstep]; dsimp only [invPhiBNext]; rw [ite_eq_right hnotsucc]
      exact hω.2.1 (Prod.ext (by simpa [ha, k] using hsp.1) (by simpa [hi₀] using hsp.2))
    have horb : Finset.univ.filter (π.perm.SameCycle i₀) =
        (Finset.range L).image (fun r ↦ (π.perm ^ r) i₀) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      refine ⟨fun hsc ↦ ?_, fun ⟨r, _, hr⟩ ↦ hr ▸ ⟨(r : ℤ), by simp⟩⟩
      have hper : Function.IsPeriodicPt π.perm L i₀ := by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hpowL
      have hmin_le : unsignedCycleLen π.perm i₀ ≤ L := by
        rw [unsignedCycleLen_eq_minimalPeriod]; exact hper.minimalPeriod_le hLpos
      rcases Finset.mem_image.mp ((image_range_unsignedCycleLen π.perm i₀).symm ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsc⟩) with ⟨r, hr, rfl⟩
      exact ⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hmin_le, rfl⟩
    have hlen : unsignedCycleLen π.perm i₀ = L := by
      rw [unsignedCycleLen_def, horb, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      dsimp only at hab
      have ha' := (hiter a (Finset.mem_range.mp ha)).2
      have hb' := (hiter b (Finset.mem_range.mp hb)).2
      rw [hab] at ha'; omega
    exact ⟨hiter, hpowL, hlen⟩
  have hmin_iff : ∀ j : Fin n, IsCycleMin π.perm j ↔ (ω j).2 = 1 := by
    intro j
    rcases hω.exists_opener_same_fst j with ⟨i₀, hi₀1, hi₀2⟩
    obtain ⟨hiter, _, _⟩ := hpow_step i₀ hi₀2
    have hjb := (hω.mem_fiberB_iff i₀ ((ω j).2.natAbs)).mp
      (Finset.mem_image.mpr ⟨j, by simp [hi₀1], rfl⟩)
    have hjb1 : 1 ≤ (ω j).2.natAbs := (hω.1 j).2.2.1
    have hj_pow : (π.perm ^ ((ω j).2.natAbs - 1)) i₀ = j := by
      obtain ⟨ha, hb⟩ := hiter ((ω j).2.natAbs - 1) (by omega)
      exact hω.2.1 (Prod.ext (by dsimp only; rw [ha, hi₀1]) (by dsimp only; omega))
    have hsc : π.perm.SameCycle i₀ j := ⟨((ω j).2.natAbs - 1 : ℕ), by simpa using hj_pow⟩
    have hi₀_min : IsCycleMin π.perm i₀ := by
      rw [isCycleMin_iff]
      intro u hu
      rcases Finset.mem_image.mp ((image_range_unsignedCycleLen π.perm i₀).symm ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) with ⟨r, hr, rfl⟩
      have hau : (ω ((π.perm ^ r) i₀)).1.natAbs = (ω i₀).1.natAbs :=
        (hiter r ((hpow_step i₀ hi₀2).2.2 ▸ Finset.mem_range.mp hr)).1
      by_contra hlt
      have hlt' : (π.perm ^ r) i₀ < i₀ := lt_of_not_ge hlt
      have hsup := Finset.le_sup (s := Finset.univ.filter (· < i₀))
        (f := fun s ↦ (ω s).1.natAbs)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
      have heq := (hω.snd_natAbs_eq_one_iff i₀).mp (by simp [hi₀2]) |>.2
      omega
    exact ⟨fun hjmin ↦ isCycleMin_unique hi₀_min hjmin hsc ▸ hi₀2, fun hj2 ↦ by
      have hji : i₀ = j := hω.2.1 (by simp [hi₀1, hi₀2, hj2])
      exact hji ▸ hi₀_min⟩
  funext t
  rcases hω.exists_opener_same_fst t with ⟨i₀, hi₀1, hi₀2⟩
  obtain ⟨hiter, _, hlen⟩ := hpow_step i₀ hi₀2
  have htb_le := (hω.mem_fiberB_iff i₀ ((ω t).2.natAbs)).mp
    (Finset.mem_image.mpr ⟨t, by simp [hi₀1], rfl⟩) |>.2
  have htb1 : 1 ≤ (ω t).2.natAbs := (hω.1 t).2.2.1
  let loc := (ω t).2.natAbs - 1
  have hlocL : loc < unsignedCycleLen π.perm i₀ := by rw [hlen]; omega
  have ht_pow : (π.perm ^ loc) i₀ = t := by
    obtain ⟨ha, hb⟩ := hiter loc (hlen ▸ hlocL)
    exact hω.2.1 (Prod.ext (by dsimp only; rw [ha, hi₀1]) (by dsimp only; omega))
  have hμt : cycleMinOf π.perm t = i₀ :=
    cycleMinOf_eq_iff.mpr ⟨(hmin_iff i₀).mpr hi₀2, ⟨(loc : ℕ), by simpa using ht_pow⟩⟩
  have hloct : cycleLoc π.perm i₀ t = loc := by
    rw [← ht_pow]; exact cycleLoc_pow π.perm i₀ hlocL
  have hrk : cycleMinRank π.perm i₀ = (ω i₀).1.natAbs := by
    have heq := (hω.snd_natAbs_eq_one_iff i₀).mp (by simp [hi₀2]) |>.2
    have hsup := hω.prefMax_eq_card_openers i₀.val (Nat.le_of_lt i₀.isLt)
    have hfilt1 : Finset.univ.filter (· < i₀) =
        Finset.univ.filter (fun s : Fin n ↦ s.val < i₀.val) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    have hfilt2 : Finset.univ.filter (fun ν : Fin n ↦ IsCycleMin π.perm ν ∧ ν < i₀) =
        Finset.univ.filter (fun s : Fin n ↦ s.val < i₀.val ∧ (ω s).2 = 1) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmin_iff, Fin.lt_def, and_comm]
    rw [cycleMinRank, hfilt2, ← hsup, ← hfilt1, ← heq]
  have hodd_step : ∀ r ≤ unsignedCycleLen π.perm i₀,
      (Odd #{s ∈ Finset.range r | π.IsNegative ((π.perm ^ s) i₀)} ↔
        (if r < unsignedCycleLen π.perm i₀ then
          (ω ((π.perm ^ r) i₀)).2 < 0 else (ω i₀).1 < 0)) := by
    intro r
    induction r with
    | zero => intro _; rw [ite_eq_left (unsignedCycleLen_pos π.perm i₀)]; simp [hi₀2]
    | succ r ih =>
      intro hrle
      have hrlt : r < unsignedCycleLen π.perm i₀ := Nat.lt_of_succ_le hrle
      have hih := ih (Nat.le_of_lt hrlt); rw [ite_eq_left hrlt] at hih
      obtain ⟨har, hbr⟩ := hiter r (hlen ▸ hrlt)
      have hnotmem : r ∉ (Finset.range r).filter (fun s ↦ π.IsNegative ((π.perm ^ s) i₀)) := by
        simp
      rw [Finset.range_add_one, Finset.filter_insert]
      let targetSign : Prop :=
        if r + 1 < unsignedCycleLen π.perm i₀ then (ω ((π.perm ^ (r + 1)) i₀)).2 < 0
        else (ω i₀).1 < 0
      have hsgn : π.sign ((π.perm ^ r) i₀) =
          xor (decide ((ω ((π.perm ^ r) i₀)).2 < 0)) (decide targetSign) := by
        have hsign_def : π.sign ((π.perm ^ r) i₀) =
            if (ω ((π.perm ^ r) i₀)).2.natAbs + 1 ∈ fiberB ω (ω ((π.perm ^ r) i₀)).1.natAbs then
              xor (decide ((ω ((π.perm ^ r) i₀)).2 < 0))
                (decide ((ω (invPhiBNext ω ((π.perm ^ r) i₀))).2 < 0))
            else
              xor (decide ((ω ((π.perm ^ r) i₀)).2 < 0))
                (decide ((ω ((π.perm ^ r) i₀)).1 < 0)) := rfl
        by_cases hr1 : r + 1 < unsignedCycleLen π.perm i₀
        · have hmem : (ω ((π.perm ^ r) i₀)).2.natAbs + 1 ∈
              fiberB ω (ω ((π.perm ^ r) i₀)).1.natAbs := by
            rw [har, hbr]; exact (hω.mem_fiberB_iff i₀ _).mpr ⟨by omega, by rw [← hlen]; omega⟩
          have hnxt : invPhiBNext ω ((π.perm ^ r) i₀) = (π.perm ^ (r + 1)) i₀ := by
            rw [pow_succ', Equiv.Perm.mul_apply]; exact (permOfInj_apply _ _ _).symm
          rw [hsign_def, ite_eq_left hmem, hnxt]
          simp only [targetSign, hr1, ↓reduceIte]
        · have hnmem : (ω ((π.perm ^ r) i₀)).2.natAbs + 1 ∉
              fiberB ω (ω ((π.perm ^ r) i₀)).1.natAbs := by
            rw [har, hbr]; intro hm; have := (hω.mem_fiberB_iff i₀ _).mp hm |>.2
            rw [← hlen] at this; omega
          have hf1 : (ω ((π.perm ^ r) i₀)).1 = (ω i₀).1 := hω.fst_eq_of_natAbs_eq har
          rw [hsign_def, ite_eq_right hnmem, hf1]
          simp only [targetSign, hr1, ↓reduceIte]
      change Odd _ ↔ targetSign
      by_cases hp : (ω ((π.perm ^ r) i₀)).2 < 0 <;> by_cases hq : targetSign
      · have hni : ¬ π.IsNegative ((π.perm ^ r) i₀) := by
          simp [SignedPerm.isNegative_iff, hsgn, hp, hq]
        rw [ite_eq_right hni]; exact hih.trans (by simp [hp, hq])
      · have hni : π.IsNegative ((π.perm ^ r) i₀) := by
          simp [SignedPerm.isNegative_iff, hsgn, hp, hq]
        rw [ite_eq_left hni, Finset.card_insert_of_notMem hnotmem]
        simp only [hq, iff_false]; rcases hih.mpr hp with ⟨m, hm⟩; rintro ⟨l, hl⟩; omega
      · have hni : π.IsNegative ((π.perm ^ r) i₀) := by
          simp [SignedPerm.isNegative_iff, hsgn, hp, hq]
        rw [ite_eq_left hni, Finset.card_insert_of_notMem hnotmem]
        simp only [hq, iff_true]
        rcases Nat.not_odd_iff_even.mp (mt hih.mp hp) with ⟨m, hm⟩; exact ⟨m, by omega⟩
      · have hni : ¬ π.IsNegative ((π.perm ^ r) i₀) := by
          simp [SignedPerm.isNegative_iff, hsgn, hp, hq]
        rw [ite_eq_right hni]; exact hih.trans (by simp [hp, hq])
  have hns_iff : IsNonSplitBaseAt π i₀ ↔ (ω i₀).1 < 0 := by
    rw [isNonSplitBaseAt_iff_odd_card_neg, ← image_range_unsignedCycleLen π.perm i₀,
      Finset.filter_image, Finset.card_image_of_injOn (fun a ha b hb ↦
        pow_injOn_range_unsignedCycleLen π.perm i₀
          (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hb).1))]
    simpa using hodd_step (unsignedCycleLen π.perm i₀) le_rfl
  have hsnd_pos : 0 < (((signedPermToPmPerm π) ^ loc) (posMemPmSet i₀)).1 ↔ ¬ (ω t).2 < 0 := by
    rw [phiB_snd_sign_iff_odd]
    have := hodd_step loc (Nat.le_of_lt hlocL)
    rw [ite_eq_left hlocL, ht_pow] at this
    exact not_congr this
  dsimp only [phiB]
  rw [hμt, hloct, hrk, hi₀1]
  have hf1_nz : (ω t).1 ≠ 0 := by have := (hω.1 t).1; omega
  have hf2_nz : (ω t).2 ≠ 0 := by have := (hω.1 t).2.2.1; omega
  ext
  · by_cases hns : IsNonSplitBaseAt π i₀
    · have := hi₀1 ▸ hns_iff.mp hns; rw [ite_eq_left hns]; omega
    · have := hi₀1 ▸ mt hns_iff.mpr hns; rw [ite_eq_right hns]; omega
  · by_cases hp : 0 < (((signedPermToPmPerm π) ^ loc) (posMemPmSet i₀)).1
    · have := hsnd_pos.mp hp; rw [ite_eq_left hp]; dsimp only [loc]; omega
    · have := Decidable.of_not_not (mt hsnd_pos.mpr hp); rw [ite_eq_right hp]; dsimp only [loc]
      omega

/-- Bijection $\Phi^B$ between signed permutations in $B_n$ with $k$ non-split cycles and
restricted growth words $R^B_{(i)}(n, k)$ of type $B$ of the first kind. -/
def phiBEquiv (n k : ℕ) :
    {π : SignedPerm n // nonSplitCycleCount π = k} ≃
      {ω : Fin n → ℤ × ℤ // ω ∈ typeBRGWordsFirst n k} where
  toFun π := ⟨phiB π.1, mem_typeBRGWordsFirst.mpr
    ⟨isTypeBRGWordFirst_phiB π.1, (typeBRGWordFirstNegLabels_phiB π.1).trans π.2⟩⟩
  invFun ω := ⟨invPhiB ω.1 (mem_typeBRGWordsFirst.mp ω.2).1, by
    rw [← typeBRGWordFirstNegLabels_phiB, phiB_invPhiB]
    exact (mem_typeBRGWordsFirst.mp ω.2).2⟩
  left_inv π := Subtype.ext (phiB_injective (phiB_invPhiB (isTypeBRGWordFirst_phiB π.1)))
  right_inv ω := Subtype.ext (phiB_invPhiB (mem_typeBRGWordsFirst.mp ω.2).1)

/-- The cardinality of $R^B_{(i)}(n, k)$ equals the type $B$ Stirling number of the first kind
$s^B(n, k)$. -/
theorem card_typeBRGWordsFirst (n k : ℕ) :
    #(typeBRGWordsFirst n k) = typeBStirlingFirst n k := by
  rw [typeBStirlingFirst_def, ← Fintype.card_coe, ← Fintype.card_coe (Finset.univ.filter _)]
  symm
  exact Fintype.card_congr ((Equiv.subtypeEquivRight (by simp)).trans (phiBEquiv n k))

/-- An $r$-restricted growth word of type $B$ of the first kind is a type $B$ RG-word of the first
kind of length $n \ge r$ whose first $r$ pairs are $(-1, 1), (-2, 1), \dots, (-r, 1)$. -/
def IsTypeBRRGWordFirst {n : ℕ} (r : ℕ) (ω : Fin n → ℤ × ℤ) : Prop :=
  IsTypeBRGWordFirst ω ∧
    ∃ hr : r ≤ n, ∀ t : Fin r, ω ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ = (-((t.1 : ℤ) + 1), 1)

@[simp]
theorem isTypeBRRGWordFirst_iff {n : ℕ} {r : ℕ} {ω : Fin n → ℤ × ℤ} :
    IsTypeBRRGWordFirst r ω ↔
      IsTypeBRGWordFirst ω ∧
        ∃ hr : r ≤ n, ∀ t : Fin r, ω ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ = (-((t.1 : ℤ) + 1), 1) := by
  rfl

/-- Decidability of `IsTypeBRRGWordFirst`. -/
instance instDecidablePredIsTypeBRRGWordFirst {n : ℕ} (r : ℕ) :
    DecidablePred (@IsTypeBRRGWordFirst n r) := fun ω ↦
  decidable_of_iff
    (if hr : r ≤ n then
      IsTypeBRGWordFirst ω ∧
        ∀ t : Fin r, ω ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ = (-((t.1 : ℤ) + 1), 1)
    else False)
    (by by_cases hr : r ≤ n <;> simp [IsTypeBRRGWordFirst, hr])

/-- The finite set $R^B_{(i)}(n, k, r)$ of $r$-RG-words of type $B$ of the first kind with $k$
negative cycle labels. -/
def typeBRRGWordsFirst (n k r : ℕ) : Finset (Fin n → ℤ × ℤ) :=
  (typeBRGWordsFirst n k).filter (IsTypeBRRGWordFirst r)

@[simp]
theorem mem_typeBRRGWordsFirst {n k r : ℕ} {ω : Fin n → ℤ × ℤ} :
    ω ∈ typeBRRGWordsFirst n k r ↔
      IsTypeBRRGWordFirst r ω ∧ typeBRGWordFirstNegLabels ω = k := by
  simp only [typeBRRGWordsFirst, Finset.mem_filter, mem_typeBRGWordsFirst, isTypeBRRGWordFirst_iff]
  tauto

/-- Cycle-decomposition characterization of $r$-RG-words of type $B$ of the first kind:
$\Phi^B(\pi)$ is an $r$-RG-word iff $r \le n$, each of the first $r$ elements lies in a non-split
cycle of $\pi$, and no two distinct elements among the first $r$ share an unsigned cycle. -/
theorem isTypeBRRGWordFirst_phiB_iff {n : ℕ} (r : ℕ) (π : SignedPerm n) :
    IsTypeBRRGWordFirst r (phiB π) ↔
      ∃ hr : r ≤ n,
        (∀ t : Fin r, IsNonSplitBaseAt π ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩) ∧
        (∀ s t : Fin r,
          π.perm.SameCycle ⟨s.1, Nat.lt_of_lt_of_le s.2 hr⟩ ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ →
            s = t) := by
  rw [isTypeBRRGWordFirst_iff]
  simp only [isTypeBRGWordFirst_phiB π, true_and]
  constructor
  · rintro ⟨hr, hprefix⟩
    have hmin : ∀ v : Fin r, IsCycleMin π.perm ⟨v.1, Nat.lt_of_lt_of_le v.2 hr⟩ := fun v ↦
      (phiB_snd_eq_one_iff π ⟨v.1, Nat.lt_of_lt_of_le v.2 hr⟩).mp (by rw [hprefix v])
    refine ⟨hr, fun t ↦ ?_, fun s t hsc ↦ ?_⟩
    · have hμu : cycleMinOf π.perm ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ =
          ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ := cycleMinOf_self (hmin t)
      have h1 : (phiB π ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩).1 < 0 := by rw [hprefix t]; simp; omega
      rwa [phiB_fst_lt_zero_iff, hμu] at h1
    · have heq := isCycleMin_unique (hmin s) (hmin t) hsc
      exact Fin.ext (by simpa using congrArg Fin.val heq)
  · rintro ⟨hr, hns, hdisj⟩
    refine ⟨hr, ?_⟩
    have hmin : ∀ t : Fin r, IsCycleMin π.perm ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩ := by
      intro t
      rw [isCycleMin_iff]
      intro j hj
      by_contra hlt
      have hlt' : j.1 < t.1 := Nat.lt_of_not_ge hlt
      let s : Fin r := ⟨j.1, lt_trans hlt' t.2⟩
      have hsj : (⟨s.1, Nat.lt_of_lt_of_le s.2 hr⟩ : Fin n) = j := Fin.ext rfl
      have hst : s = t := hdisj s t (hsj ▸ hj.symm)
      exact Nat.ne_of_lt hlt' (congrArg Fin.val hst)
    intro t
    let u : Fin n := ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩
    have hμu : cycleMinOf π.perm u = u := cycleMinOf_self (hmin t)
    have h2 : (phiB π u).2 = 1 := (phiB_snd_eq_one_iff π u).mpr (hmin t)
    have hrk : cycleMinRank π.perm u = t.1 + 1 := by
      rw [cycleMinRank]; congr 1
      have heq : Finset.univ.filter (fun ν : Fin n ↦ IsCycleMin π.perm ν ∧ ν < u) =
          Finset.univ.filter (fun ν : Fin n ↦ ν.1 < t.1) := by
        ext ν
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, Fin.lt_def]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hmin ⟨ν.1, lt_trans h t.2⟩, h⟩⟩
      rw [heq]
      exact Finset.card_bij (fun ν hν ↦ (⟨ν.1, (Finset.mem_filter.mp hν).2⟩ : Fin t.1))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun s _ ↦ ⟨⟨s.1, lt_trans s.2 u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
        |>.trans (by simp)
    have h1_abs : (phiB π u).1.natAbs = t.1 + 1 := by rw [phiB_natAbs_fst, hμu, hrk]
    have h1_neg : (phiB π u).1 < 0 := (phiB_fst_lt_zero_iff π u).mpr (hμu.symm ▸ hns t)
    have h1_eq : (phiB π u).1 = -((t.1 : ℤ) + 1) := by
      have : (phiB π u).1 = -(((phiB π u).1.natAbs : ℕ) : ℤ) := by omega
      rw [this, h1_abs]; push_cast; rfl
    exact Prod.ext h1_eq h2

end Papers.arxiv_2401_08365
