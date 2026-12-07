module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v4), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Modular Minimal Excludants, Integer-Indexed Gaussian Polynomials, and Bosonic Forms

Formalization of the modular minimal excludant statistics, odd/even minimal excludant counts,
integer-indexed Gaussian polynomials, bosonic difference polynomials $Z^{(r)}_{2n+a,n}(q)$, and
Andrews–Newman polynomials $B_n(q)$ from Sections 1–3 of Taichiro Takagi,
*A polynomial bosonic form of statistical configuration sums and the odd/even minimal excludant
in integer partitions* (`arXiv:2412.19503v4`, `takagi2024_2_revised_eps.tex`).

## Main declarations

- `Papers.arxiv_2412_19503.diagramMexMod`, `Papers.arxiv_2412_19503.mexMod`,
  `Papers.arxiv_2412_19503.mexOdd`, `Papers.arxiv_2412_19503.mexEven`: modular minimal
  excludant $\mathrm{mex}_{A,a}$ on Young diagrams and integer partitions, and the odd/even
  minimal excludants $\mathrm{mex}_{2,1}$ and $\mathrm{mex}_{2,2}$.
- `Papers.arxiv_2412_19503.countMexOdd`, `Papers.arxiv_2412_19503.countMexEven`,
  `Papers.arxiv_2412_19503.countMexModTwo`, `Papers.arxiv_2412_19503.countMexOddModFour`,
  `Papers.arxiv_2412_19503.countMexEvenModFour`,
  `Papers.arxiv_2412_19503.countMexEvenModFour_eq_sum_range`,
  `Papers.arxiv_2412_19503.countMexEvenModFour_eq_tsum`: partition counts $p^{(r)}_{2,1}(n)$,
  $p^{(r)}_{2,2}(n)$, $p_{A,a}(n)$, $p_{2,1}(n)$, and $p_{2,2}(n)$.
- `Papers.arxiv_2412_19503.intQBinom`, `Papers.arxiv_2412_19503.bosonicZ`,
  `Papers.arxiv_2412_19503.andrewsNewmanB`,
  `Papers.arxiv_2412_19503.sum_even_bosonicZ_eq_andrewsNewmanB`: integer-indexed Gaussian
  polynomials $\binom{n}{m}_q$, bosonic forms $Z^{(r)}_{2n+a,n}(q)$, and Andrews–Newman
  polynomials $B_n(q)$.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v4`):
  - Section 1 (`\label{sec1}`, `\eqref{eq:gaussianpoly}`):
    `Papers.arxiv_2412_19503.mexMod`, `Papers.arxiv_2412_19503.countMexModTwo`,
    `Papers.arxiv_2412_19503.intQBinom`.
  - Section 2: `Papers.arxiv_2412_19503.mexOdd`,
    `Papers.arxiv_2412_19503.mexEven`, `Papers.arxiv_2412_19503.countMexOdd`,
    `Papers.arxiv_2412_19503.countMexEven`, `Papers.arxiv_2412_19503.countMexEvenModFour`.
  - Section 3 (`\eqref{eq:2024nov22_1}`, `\eqref{eq:2024july2_1}`):
    `Papers.arxiv_2412_19503.bosonicZ`, `Papers.arxiv_2412_19503.andrewsNewmanB`,
    `Papers.arxiv_2412_19503.sum_even_bosonicZ_eq_andrewsNewmanB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19503

open YoungDiagram QAnalogue
open scoped Finset Polynomial

private lemma nat_find_eq_iff {P : ℕ → Prop} [DecidablePred P] (h : ∃ m, P m) (m : ℕ) :
    Nat.find h = m ↔ P m ∧ ∀ t < m, ¬ P t :=
  ⟨fun e ↦ e ▸ ⟨Nat.find_spec h, fun _ ht ↦ Nat.find_min h ht⟩, fun ⟨hm, hmin⟩ ↦
    le_antisymm (Nat.find_min' h hm) (Nat.not_lt.mp fun hlt ↦ hmin _ hlt (Nat.find_spec h))⟩

/-! ### 1. Modular Minimal Excludant on Young Diagrams and Partitions -/

/-- Existence of a positive integer congruent to `a` modulo `A` absent from the rows of `μ`. -/
theorem exists_pos_modEq_rowMult_eq_zero {A : ℕ} (hA : 0 < A) (a : ℕ) (μ : YoungDiagram) :
    ∃ m : ℕ, 0 < m ∧ m % A = a % A ∧ μ.rowMult m = 0 := by
  have hmul : μ.rowLen 0 + 1 ≤ A * (μ.rowLen 0 + 1) := Nat.le_mul_of_pos_left _ hA
  refine ⟨a % A + A * (μ.rowLen 0 + 1), by omega, ?_, rowMult_eq_zero_of_rowLen_zero_lt (by omega)⟩
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- The modular minimal excludant `mex_{A, a}(μ)` on a Young diagram `μ` (defaulting to `0` when
`A = 0`). -/
noncomputable def diagramMexMod (A a : ℕ) (μ : YoungDiagram) : ℕ :=
  if hA : 0 < A then Nat.find (exists_pos_modEq_rowMult_eq_zero hA a μ) else 0

theorem diagramMexMod_def (A a : ℕ) (μ : YoungDiagram) : diagramMexMod A a μ =
    if hA : 0 < A then Nat.find (exists_pos_modEq_rowMult_eq_zero hA a μ) else 0 := by rfl

@[simp] theorem diagramMexMod_zero_left (a : ℕ) (μ : YoungDiagram) : diagramMexMod 0 a μ = 0 := by
  simp [diagramMexMod_def]

theorem diagramMexMod_pos {A : ℕ} (hA : 0 < A) (a : ℕ) (μ : YoungDiagram) :
    0 < diagramMexMod A a μ := by
  simp only [diagramMexMod_def, hA, ↓reduceDIte]
  exact (Nat.find_spec (exists_pos_modEq_rowMult_eq_zero hA a μ)).1

theorem diagramMexMod_modEq {A : ℕ} (hA : 0 < A) (a : ℕ) (μ : YoungDiagram) :
    diagramMexMod A a μ % A = a % A := by
  simp only [diagramMexMod_def, hA, ↓reduceDIte]
  exact (Nat.find_spec (exists_pos_modEq_rowMult_eq_zero hA a μ)).2.1

@[simp] theorem rowMult_diagramMexMod (A a : ℕ) (μ : YoungDiagram) :
    μ.rowMult (diagramMexMod A a μ) = 0 := by
  by_cases hA : 0 < A
  · simp only [diagramMexMod_def, hA, ↓reduceDIte]
    exact (Nat.find_spec (exists_pos_modEq_rowMult_eq_zero hA a μ)).2.2
  · obtain rfl : A = 0 := by omega
    simp

/-- Characterization of `diagramMexMod A a μ = m` for `0 < A`. -/
theorem diagramMexMod_eq_iff {A a m : ℕ} (hA : 0 < A) {μ : YoungDiagram} :
    diagramMexMod A a μ = m ↔ 0 < m ∧ m % A = a % A ∧ μ.rowMult m = 0 ∧
      ∀ t, 0 < t → t < m → t % A = a % A → 0 < μ.rowMult t := by
  simp only [diagramMexMod_def, hA, ↓reduceDIte, nat_find_eq_iff]
  refine ⟨fun ⟨⟨hm, hmod, h0⟩, hmin⟩ ↦ ⟨hm, hmod, h0, fun t ht hlt htm ↦ Nat.pos_of_ne_zero
    fun htz ↦ hmin t hlt ⟨ht, htm, htz⟩⟩, fun ⟨hm, hmod, h0, hall⟩ ↦ ⟨⟨hm, hmod, h0⟩,
    fun t hlt ⟨ht, htm, htz⟩ ↦ (hall t ht hlt htm).ne' htz⟩⟩

@[simp] theorem diagramMexMod_one_one (μ : YoungDiagram) : diagramMexMod 1 1 μ = μ.mex := by
  symm; rw [mex_eq_iff]
  exact ⟨diagramMexMod_pos Nat.one_pos 1 μ, rowMult_diagramMexMod 1 1 μ, fun t ht hlt ↦
    ((diagramMexMod_eq_iff (A := 1) (a := 1) (m := diagramMexMod 1 1 μ) Nat.one_pos).mp rfl).2.2.2
      t ht hlt ((Nat.mod_one t).trans (Nat.mod_one 1).symm)⟩

/-- Existence of a positive integer congruent to `a` modulo `A` not appearing as a part of `p`. -/
theorem exists_pos_modEq_count_eq_zero {A : ℕ} (hA : 0 < A) (a : ℕ) {n : ℕ}
    (p : n.Partition) : ∃ m : ℕ, 0 < m ∧ m % A = a % A ∧ p.parts.count m = 0 := by
  have hmul : n + 1 ≤ A * (n + 1) := Nat.le_mul_of_pos_left _ hA
  refine ⟨a % A + A * (n + 1), by omega, ?_, Multiset.count_eq_zero.mpr fun hm ↦ ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  · have := p.le_of_mem_parts hm; omega

/-- The modular minimal excludant `mex_{A, a}(p)` on an integer partition `p` (defaulting to `0`
when `A = 0`). -/
def mexMod (A a : ℕ) {n : ℕ} (p : n.Partition) : ℕ :=
  if hA : 0 < A then Nat.find (exists_pos_modEq_count_eq_zero hA a p) else 0

theorem mexMod_def (A a : ℕ) {n : ℕ} (p : n.Partition) : mexMod A a p =
    if hA : 0 < A then Nat.find (exists_pos_modEq_count_eq_zero hA a p) else 0 := by rfl

@[simp] theorem mexMod_zero_left (a : ℕ) {n : ℕ} (p : n.Partition) : mexMod 0 a p = 0 := by
  simp [mexMod_def]

theorem mexMod_pos {A : ℕ} (hA : 0 < A) (a : ℕ) {n : ℕ} (p : n.Partition) :
    0 < mexMod A a p := by
  simp only [mexMod_def, hA, ↓reduceDIte]
  exact (Nat.find_spec (exists_pos_modEq_count_eq_zero hA a p)).1

theorem mexMod_modEq {A : ℕ} (hA : 0 < A) (a : ℕ) {n : ℕ} (p : n.Partition) :
    mexMod A a p % A = a % A := by
  simp only [mexMod_def, hA, ↓reduceDIte]
  exact (Nat.find_spec (exists_pos_modEq_count_eq_zero hA a p)).2.1

@[simp] theorem count_mexMod (A a : ℕ) {n : ℕ} (p : n.Partition) :
    p.parts.count (mexMod A a p) = 0 := by
  by_cases hA : 0 < A
  · simp only [mexMod_def, hA, ↓reduceDIte]
    exact (Nat.find_spec (exists_pos_modEq_count_eq_zero hA a p)).2.2
  · obtain rfl : A = 0 := by omega
    simp

/-- Characterization of `mexMod A a p = m` for `0 < A` via part multiplicities of `p`. -/
theorem mexMod_eq_iff {A a n m : ℕ} (hA : 0 < A) {p : n.Partition} :
    mexMod A a p = m ↔ 0 < m ∧ m % A = a % A ∧ p.parts.count m = 0 ∧
      ∀ t, 0 < t → t < m → t % A = a % A → 0 < p.parts.count t := by
  simp only [mexMod_def, hA, ↓reduceDIte, nat_find_eq_iff]
  refine ⟨fun ⟨⟨hm, hmod, h0⟩, hmin⟩ ↦ ⟨hm, hmod, h0, fun t ht hlt htm ↦ Nat.pos_of_ne_zero
    fun htz ↦ hmin t hlt ⟨ht, htm, htz⟩⟩, fun ⟨hm, hmod, h0, hall⟩ ↦ ⟨⟨hm, hmod, h0⟩,
    fun t hlt ⟨ht, htm, htz⟩ ↦ (hall t ht hlt htm).ne' htz⟩⟩

theorem mexMod_eq_of_modEq {A a b n : ℕ} (hab : a % A = b % A) (p : n.Partition) :
    mexMod A a p = mexMod A b p := by
  by_cases hA : 0 < A
  · rw [mexMod_eq_iff hA]
    exact ⟨mexMod_pos hA b p, (mexMod_modEq hA b p).trans hab.symm, count_mexMod A b p,
      fun t ht hlt hmod ↦ ((mexMod_eq_iff hA).mp rfl).2.2.2 t ht hlt (hmod.trans hab)⟩
  · obtain rfl : A = 0 := by omega
    simp

@[simp] theorem mexMod_one_one {n : ℕ} (p : n.Partition) : mexMod 1 1 p = p.mex := by
  symm; rw [Nat.Partition.mex_eq_iff]
  exact ⟨mexMod_pos Nat.one_pos 1 p, count_mexMod 1 1 p, fun t ht hlt ↦
    ((mexMod_eq_iff (A := 1) (a := 1) (m := mexMod 1 1 p) Nat.one_pos).mp rfl).2.2.2
      t ht hlt ((Nat.mod_one t).trans (Nat.mod_one 1).symm)⟩

@[simp] theorem diagramMexMod_ofPartition (A a : ℕ) {n : ℕ} (p : n.Partition) :
    diagramMexMod A a (ofPartition p) = mexMod A a p := by
  by_cases hA : 0 < A
  · rw [diagramMexMod_eq_iff hA]; simp only [rowMult_ofPartition]
    exact (mexMod_eq_iff hA).mp rfl
  · obtain rfl : A = 0 := by omega
    simp

/-- The Andrews–Newman partition count $p_{A,a}(n)$ of partitions of `n` whose `mex_{A,a}` is
congruent to `a` modulo `2 * A`. -/
noncomputable def countMexModTwo (A a n : ℕ) : ℕ :=
  #{p : n.Partition | mexMod A a p % (2 * A) = a % (2 * A)}

theorem countMexModTwo_def (A a n : ℕ) :
    countMexModTwo A a n = #{p : n.Partition | mexMod A a p % (2 * A) = a % (2 * A)} := by rfl

/-- The odd minimal excludant `mex_{2, 1}(p)`: the smallest positive odd integer absent from `p`. -/
def mexOdd {n : ℕ} (p : n.Partition) : ℕ := mexMod 2 1 p

theorem mexOdd_def {n : ℕ} (p : n.Partition) : mexOdd p = mexMod 2 1 p := by rfl

/-- The even minimal excludant `mex_{2, 2}(p)`: the smallest positive even integer absent from
`p`. -/
def mexEven {n : ℕ} (p : n.Partition) : ℕ := mexMod 2 2 p

theorem mexEven_def {n : ℕ} (p : n.Partition) : mexEven p = mexMod 2 2 p := by rfl

theorem exists_r_mexOdd_eq {n : ℕ} (p : n.Partition) : ∃ r : ℕ, mexOdd p = 2 * r + 1 :=
  ⟨mexOdd p / 2, by have := mexMod_modEq (by decide : 0 < 2) 1 p; rw [← mexOdd_def] at this; omega⟩

theorem exists_r_mexEven_eq {n : ℕ} (p : n.Partition) : ∃ r : ℕ, mexEven p = 2 * r + 2 :=
  ⟨(mexEven p - 2) / 2, by
    have h1 := mexMod_pos (by decide : 0 < 2) 2 p
    have h2 := mexMod_modEq (by decide : 0 < 2) 2 p; rw [← mexEven_def] at h1 h2; omega⟩

/-- Characterization of `mexMod 2 c p = 2 * r + c` for `c ∈ {1, 2}`. -/
theorem mexMod_two_eq_iff {n c r : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) {p : n.Partition} :
    mexMod 2 c p = 2 * r + c ↔ (∀ k < r, 2 * k + c ∈ p.parts) ∧ 2 * r + c ∉ p.parts := by
  rw [mexMod_eq_iff (by decide : 0 < 2)]; simp only [Multiset.count_eq_zero, Multiset.count_pos]
  refine ⟨fun ⟨_, _, hnot, hall⟩ ↦ ⟨fun k hk ↦ hall (2 * k + c) (by omega) (by omega)
    (by omega), hnot⟩, fun ⟨hall, hnot⟩ ↦ ⟨by omega, by omega, hnot, fun t ht hlt _ ↦ ?_⟩⟩
  rw [show t = 2 * ((t - c) / 2) + c by omega]; exact hall ((t - c) / 2) (by omega)

/-- Characterization of `mexOdd p = 2 * r + 1`. -/
theorem mexOdd_eq_two_mul_add_one_iff {n r : ℕ} {p : n.Partition} :
    mexOdd p = 2 * r + 1 ↔ (∀ k < r, 2 * k + 1 ∈ p.parts) ∧ 2 * r + 1 ∉ p.parts :=
  mexMod_two_eq_iff le_rfl (by decide)

/-- Characterization of `mexEven p = 2 * r + 2`. -/
theorem mexEven_eq_two_mul_add_two_iff {n r : ℕ} {p : n.Partition} :
    mexEven p = 2 * r + 2 ↔ (∀ k < r, 2 * k + 2 ∈ p.parts) ∧ 2 * r + 2 ∉ p.parts :=
  mexMod_two_eq_iff (by decide) le_rfl

@[simp] theorem mexOdd_zero (p : Nat.Partition 0) : mexOdd p = 1 :=
  mexOdd_eq_two_mul_add_one_iff.mpr ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by simp⟩

@[simp] theorem mexEven_zero (p : Nat.Partition 0) : mexEven p = 2 :=
  mexEven_eq_two_mul_add_two_iff.mpr ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by simp⟩

/-- The count $p^{(r)}_{2,1}(n)$ of partitions of `n` with odd minimal excludant `2 * r + 1`. -/
noncomputable def countMexOdd (r n : ℕ) : ℕ := #{p : n.Partition | mexOdd p = 2 * r + 1}

theorem countMexOdd_def (r n : ℕ) :
    countMexOdd r n = #{p : n.Partition | mexOdd p = 2 * r + 1} := by rfl

/-- The count $p^{(r)}_{2,2}(n)$ of partitions of `n` with even minimal excludant `2 * r + 2`. -/
noncomputable def countMexEven (r n : ℕ) : ℕ := #{p : n.Partition | mexEven p = 2 * r + 2}

theorem countMexEven_def (r n : ℕ) :
    countMexEven r n = #{p : n.Partition | mexEven p = 2 * r + 2} := by rfl

/-- The count $p_{2,1}(n)$ of partitions of `n` with $\mathrm{mex}_{2,1}(p) \equiv 1 \pmod{4}$. -/
noncomputable def countMexOddModFour (n : ℕ) : ℕ := #{p : n.Partition | mexOdd p % 4 = 1}

theorem countMexOddModFour_def (n : ℕ) :
    countMexOddModFour n = #{p : n.Partition | mexOdd p % 4 = 1} := by rfl

/-- The count $p_{2,2}(n)$ of partitions of `n` with $\mathrm{mex}_{2,2}(p) \equiv 2 \pmod{4}$. -/
noncomputable def countMexEvenModFour (n : ℕ) : ℕ := #{p : n.Partition | mexEven p % 4 = 2}

theorem countMexEvenModFour_def (n : ℕ) :
    countMexEvenModFour n = #{p : n.Partition | mexEven p % 4 = 2} := by rfl

@[simp] theorem countMexModTwo_two_one (n : ℕ) : countMexModTwo 2 1 n = countMexOddModFour n :=
  by rfl

@[simp] theorem countMexModTwo_two_two (n : ℕ) : countMexModTwo 2 2 n = countMexEvenModFour n :=
  by rfl

lemma count_filter_subsingleton {α : Type*} [Fintype α] [Subsingleton α] [Inhabited α]
    {f : α → ℕ} {v₀ v : ℕ} (h0 : ∀ p : α, f p = v₀) :
    #{p : α | f p = v} = if v = v₀ then 1 else 0 := by
  split_ifs with hv
  · subst hv; rw [Finset.card_eq_one]
    exact ⟨default, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0 _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hv (hp.symm.trans (h0 p))

@[simp] theorem countMexOdd_zero (r : ℕ) : countMexOdd r 0 = if r = 0 then 1 else 0 := by
  rw [countMexOdd_def, count_filter_subsingleton mexOdd_zero]
  split_ifs with h1 h2 <;> first | rfl | omega

@[simp] theorem countMexEven_zero (r : ℕ) : countMexEven r 0 = if r = 0 then 1 else 0 := by
  rw [countMexEven_def, count_filter_subsingleton mexEven_zero]
  split_ifs with h1 h2 <;> first | rfl | omega

/-- The multiset $\{c, 2 + c, \dots, 2(r - 1) + c\}$ of the first `r` parts in residue class `c`
modulo `2`. -/
def stepPartsMultiset (c r : ℕ) : Multiset ℕ := (Finset.range r).val.map (fun k ↦ 2 * k + c)

lemma nodup_stepPartsMultiset (c r : ℕ) : (stepPartsMultiset c r).Nodup :=
  (Finset.range r).nodup.map fun _ _ h ↦ by omega

lemma mem_stepPartsMultiset_iff {c r m : ℕ} :
    m ∈ stepPartsMultiset c r ↔ ∃ k < r, m = 2 * k + c := by simp [stepPartsMultiset, eq_comm]

lemma sum_stepPartsMultiset {c : ℕ} (hc : 1 ≤ c) (r : ℕ) :
    (stepPartsMultiset c r).sum = r ^ 2 + (c - 1) * r := by
  change ∑ k ∈ Finset.range r, (2 * k + c) = r ^ 2 + (c - 1) * r
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc); rw [Nat.succ_sub_one]
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih]; simp only [Nat.succ_eq_add_one]; ring

lemma sum_stepPartsMultiset_le_of_forall {n c r : ℕ} (hc : 1 ≤ c) {p : n.Partition}
    (hall : ∀ k < r, 2 * k + c ∈ p.parts) :
    stepPartsMultiset c r ≤ p.parts ∧ r ^ 2 + (c - 1) * r ≤ n := by
  have hle : stepPartsMultiset c r ≤ p.parts := by
    rw [Multiset.le_iff_count]; intro a; by_cases ha : a ∈ stepPartsMultiset c r
    · obtain ⟨k, hk, rfl⟩ := mem_stepPartsMultiset_iff.mp ha
      rw [Multiset.count_eq_one_of_mem (nodup_stepPartsMultiset c r) ha]
      exact Multiset.one_le_count_iff_mem.mpr (hall k hk)
    · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
  have hsum := congrArg Multiset.sum hu
  rw [Multiset.sum_add, sum_stepPartsMultiset hc, p.parts_sum] at hsum; exact ⟨hle, by omega⟩

theorem countMexOdd_eq_zero_of_lt {r n : ℕ} (h : n < r ^ 2) : countMexOdd r n = 0 := by
  rw [countMexOdd_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have := (sum_stepPartsMultiset_le_of_forall (c := 1) le_rfl
    (mexOdd_eq_two_mul_add_one_iff.mp hp).1).2; omega

theorem countMexEven_eq_zero_of_lt {r n : ℕ} (h : n < r ^ 2 + r) : countMexEven r n = 0 := by
  rw [countMexEven_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have := (sum_stepPartsMultiset_le_of_forall (c := 2) (by decide)
    (mexEven_eq_two_mul_add_two_iff.mp hp).1).2; omega

/-- Expresses `p_{2,1}(n)` as the finite sum $\sum_{m=0}^{n} p^{(2m)}_{2,1}(n)$. -/
theorem countMexOddModFour_eq_sum_range (n : ℕ) :
    countMexOddModFour n = ∑ m ∈ Finset.range (n + 1), countMexOdd (2 * m) n := by
  rw [countMexOddModFour_def]
  have hbi : ({p : n.Partition | mexOdd p % 4 = 1} : Finset n.Partition) =
      (Finset.range (n + 1)).biUnion fun m ↦
        ({p : n.Partition | mexOdd p = 2 * (2 * m) + 1} : Finset n.Partition) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    refine ⟨fun hmod ↦ ?_, fun ⟨_, _, hm⟩ ↦ by omega⟩
    obtain ⟨r, hr⟩ := exists_r_mexOdd_eq p; have hr_even : 2 * (r / 2) = r := by omega
    refine ⟨r / 2, ?_, by rw [hr, hr_even]⟩; by_contra! hge
    have hp0 := countMexOdd_eq_zero_of_lt (r := r) (n := n) (by
      rcases eq_or_ne r 0 with rfl | hr0
      · omega
      · nlinarith)
    rw [countMexOdd_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hp0
    exact hp0 p (by simp [hr])
  rw [hbi, Finset.card_biUnion]; · rfl
  · intro m₁ _ m₂ _ hne; exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂; omega

/-- Expresses `p_{2,2}(n)` as the finite sum $\sum_{m=0}^{n} p^{(2m)}_{2,2}(n)$. -/
theorem countMexEvenModFour_eq_sum_range (n : ℕ) :
    countMexEvenModFour n = ∑ m ∈ Finset.range (n + 1), countMexEven (2 * m) n := by
  rw [countMexEvenModFour_def]
  have hbi : ({p : n.Partition | mexEven p % 4 = 2} : Finset n.Partition) =
      (Finset.range (n + 1)).biUnion fun m ↦
        ({p : n.Partition | mexEven p = 2 * (2 * m) + 2} : Finset n.Partition) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    refine ⟨fun hmod ↦ ?_, fun ⟨_, _, hm⟩ ↦ by omega⟩
    obtain ⟨r, hr⟩ := exists_r_mexEven_eq p; have hr_even : 2 * (r / 2) = r := by omega
    refine ⟨r / 2, ?_, by rw [hr, hr_even]⟩; by_contra! hge
    have hp0 := countMexEven_eq_zero_of_lt (r := r) (n := n) (by nlinarith)
    rw [countMexEven_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hp0
    exact hp0 p (by simp [hr])
  rw [hbi, Finset.card_biUnion]; · rfl
  · intro m₁ _ m₂ _ hne; exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂; omega

/-- Expresses `p_{2,2}(n)` as the series $\sum_{m \ge 0} p^{(2m)}_{2,2}(n)$. -/
theorem countMexEvenModFour_eq_tsum (n : ℕ) :
    countMexEvenModFour n = ∑' m : ℕ, countMexEven (2 * m) n := by
  rw [countMexEvenModFour_eq_sum_range, tsum_eq_sum]
  intro m hm; rw [Finset.mem_range, not_lt] at hm; exact countMexEven_eq_zero_of_lt (by nlinarith)

/-! ### 2. Integer-Indexed Gaussian Polynomials, Bosonic Sums, and $B_n(q)$ -/

section IntQBinom

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Gaussian $q$-binomial coefficient extended by `0` on negative integer lower indices
(`\eqref{eq:gaussianpoly}`). -/
def intQBinom (q : R) (n : ℕ) (m : ℤ) : R := if 0 ≤ m then qBinom q n m.toNat else 0

theorem intQBinom_def (q : R) (n : ℕ) (m : ℤ) :
    intQBinom q n m = if 0 ≤ m then qBinom q n m.toNat else 0 := by rfl

@[simp, grind =] theorem intQBinom_of_neg (q : R) (n : ℕ) {m : ℤ} (hm : m < 0) :
    intQBinom q n m = 0 := by simp [intQBinom_def, not_le.mpr hm]

@[simp, grind =] theorem intQBinom_natCast (q : R) (n k : ℕ) :
    intQBinom q n (k : ℤ) = qBinom q n k := by simp [intQBinom_def]

@[simp, grind =] theorem intQBinom_eq_zero_of_lt (q : R) {n : ℕ} {m : ℤ} (h : (n : ℤ) < m) :
    intQBinom q n m = 0 := by
  rw [intQBinom_def]; split_ifs with hm
  · exact qBinom_eq_zero_of_lt q (by omega)
  · rfl

@[simp, grind =] theorem intQBinom_zero (q : R) (n : ℕ) : intQBinom q n 0 = 1 := by
  simp [intQBinom_def]

theorem intQBinom_self (q : R) (n : ℕ) : intQBinom q n (n : ℤ) = 1 := by simp

/-- Symmetry $\binom{n}{n - m}_q = \binom{n}{m}_q$ for $0 \le m \le n$. -/
theorem intQBinom_sub_self (q : R) {n : ℕ} {m : ℤ} (hm0 : 0 ≤ m) (hmn : m ≤ n) :
    intQBinom q n ((n : ℤ) - m) = intQBinom q n m := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  rw [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega, intQBinom_natCast, intQBinom_natCast]
  exact qBinom_sub_self q (by omega)

theorem map_intQBinom (f : R →+* S) (q : R) (n : ℕ) (m : ℤ) :
    f (intQBinom q n m) = intQBinom (f q) n m := by
  rw [intQBinom_def, intQBinom_def]; split_ifs <;> simp [map_qBinom]

end IntQBinom

section BosonicAndAndrewsNewman

variable {R S : Type*} [Ring R] [Ring S]

/-- Bosonic difference polynomial $Z^{(r)}_{2n + a, n}(q) = \binom{2n + a}{n - r}_q -
\binom{2n + a}{n - r - 1}_q$ over a ring `R` (`\eqref{eq:2024nov22_1}`). -/
def bosonicZ (q : R) (n a r : ℕ) : R :=
  intQBinom q (2 * n + a) ((n : ℤ) - r) - intQBinom q (2 * n + a) ((n : ℤ) - r - 1)

theorem bosonicZ_def (q : R) (n a r : ℕ) : bosonicZ q n a r =
    intQBinom q (2 * n + a) ((n : ℤ) - r) - intQBinom q (2 * n + a) ((n : ℤ) - r - 1) := by rfl

theorem map_bosonicZ (f : R →+* S) (q : R) (n a r : ℕ) :
    f (bosonicZ q n a r) = bosonicZ (f q) n a r := by
  simp only [bosonicZ_def, map_sub, map_intQBinom]

theorem bosonicZ_eq_zero_of_lt (q : R) {n a r : ℕ} (h : n < r) : bosonicZ q n a r = 0 := by
  rw [bosonicZ_def, intQBinom_of_neg _ _ (by omega), intQBinom_of_neg _ _ (by omega), sub_zero]

@[simp, grind =] theorem bosonicZ_self (q : R) (n a : ℕ) : bosonicZ q n a n = 1 := by
  simp [bosonicZ_def]

/-- The Andrews–Newman polynomial $B_n(q) = \sum_{r=0}^{n} (-1)^r \binom{2n + 1}{n - r}_q$
(`\eqref{eq:2024july2_1}`). -/
def andrewsNewmanB (q : R) (n : ℕ) : R :=
  ∑ r ∈ Finset.range (n + 1), (-1 : R) ^ r * intQBinom q (2 * n + 1) ((n : ℤ) - r)

theorem andrewsNewmanB_def (q : R) (n : ℕ) : andrewsNewmanB q n =
    ∑ r ∈ Finset.range (n + 1), (-1 : R) ^ r * intQBinom q (2 * n + 1) ((n : ℤ) - r) := by rfl

theorem map_andrewsNewmanB (f : R →+* S) (q : R) (n : ℕ) :
    f (andrewsNewmanB q n) = andrewsNewmanB (f q) n := by
  simp only [andrewsNewmanB_def, map_sum, map_mul, map_pow, map_neg, map_one, map_intQBinom]

private lemma sum_range_sub_eq_alt_sum (g : ℕ → R) (k : ℕ) :
    (∑ m ∈ Finset.range k, (g (2 * m) - g (2 * m + 1))) =
      ∑ r ∈ Finset.range (2 * k), (-1 : R) ^ r * g r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, pow_mul, neg_one_sq, one_pow, one_mul,
      pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, ← sub_eq_add_neg,
      add_sub_assoc]

/-- Summation of even-$r$ bosonic forms $Z^{(2m)}_{2n+1, n}(q)$ recovers $B_n(q)$ for any
truncation $M > \lfloor n/2 \rfloor$. -/
theorem sum_even_bosonicZ_eq_andrewsNewmanB_of_lt (q : R) {n M : ℕ} (hM : n / 2 < M) :
    ∑ m ∈ Finset.range M, bosonicZ q n 1 (2 * m) = andrewsNewmanB q n := by
  let g : ℕ → R := fun r ↦ intQBinom q (2 * n + 1) ((n : ℤ) - r)
  have hterm : ∀ m, bosonicZ q n 1 (2 * m) = g (2 * m) - g (2 * m + 1) := fun m ↦ by
    rw [bosonicZ_def]; congr 2; omega
  simp_rw [hterm, sum_range_sub_eq_alt_sum]; rw [andrewsNewmanB_def]
  refine (Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ 2 * M)) fun r hr hnot ↦ ?_).symm
  rw [Finset.mem_range] at hr hnot; dsimp only [g]
  rw [intQBinom_of_neg _ _ (by omega), mul_zero]

/-- Summation identity $\sum_{m=0}^{\lfloor n/2 \rfloor} Z^{(2m)}_{2n+1, n}(q) = B_n(q)$ over
any ring `R`. -/
theorem sum_even_bosonicZ_eq_andrewsNewmanB (q : R) (n : ℕ) :
    ∑ m ∈ Finset.range (n / 2 + 1), bosonicZ q n 1 (2 * m) = andrewsNewmanB q n :=
  sum_even_bosonicZ_eq_andrewsNewmanB_of_lt q (Nat.lt_succ_self _)

end BosonicAndAndrewsNewman

end Papers.arxiv_2412_19503
