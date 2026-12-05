module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RectangularPartition
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Weak Major Index, $q$-Hockey-Stick Summations, and Rectangular Box GFs (`arXiv:2407.16043`)

Combinatorial $q$-series infrastructure supporting the generating-function proofs in
`rc.tex`:

## Main declarations

- **Weak major index**: `wmaj`, `wmajK`, `wmajK_zero`, `wmajK_eq_wmaj`, `wmaj_eq_wmajK_add`,
  `wmaj_example_one`, `wmaj_example_two`, `wmajK_example_one`.
- **Simple $q$-binomial summations**: `sum_range_pow_mul_qBinom`, `sum_Icc_pow_mul_qBinom`,
  `sum_Icc_pow_sub_mul_qBinom`, `sum_Icc_pow_add_mul_qBinom`.
- **Rectangular and strictly decreasing tuple boxes**: `rectBox`, `strictRectBox`,
  `rectBox_eq_biUnion_rectPartitions`, `strictRectBox_eq_biUnion_strictRectPartitions`,
  `strictRectBoxEquivRectBox`, `sum_rectBox_pow`, `sum_Iic_card_rectPartitions_mul_pow`,
  `sum_strictRectBox_pow`, `sum_Iic_card_strictRectPartitions_mul_pow`.

## Source correspondence

- `rc.tex:477-480, 968-975`: `wmaj`, `wmajK`.
- `rc.tex:521-525, 1182-1185`: `wmaj_example_one`, `wmaj_example_two`, `wmajK_example_one`.
- `\eqref{eq:simplesum}` (`rc.tex:1447, 1451-1453, 1462`): `sum_range_pow_mul_qBinom`,
  `sum_Icc_pow_mul_qBinom`, `sum_Icc_pow_sub_mul_qBinom`, `sum_Icc_pow_add_mul_qBinom`.
- `rc.tex:946-955`: `rectBox`, `strictRectBox`, `sum_rectBox_pow`, `sum_strictRectBox_pow`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_16043

open QAnalogue

/-! ### Weak Major Index -/

section WeakMajorIndex

/-- The weak major index $\mathrm{wmaj}(\boldsymbol{\rho})$ of a sequence `rem : List ℕ`, summing
the 1-based positions $j + 1$ of weak descents $\rho_j \ge \rho_{j + 1}$. -/
@[expose] def wmaj (rem : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range (rem.length - 1),
    if rem.getD j 0 ≥ rem.getD (j + 1) 0 then j + 1 else 0

/-- Explicit unfolding of `wmaj`. -/
lemma wmaj_def (rem : List ℕ) : wmaj rem = ∑ j ∈ Finset.range (rem.length - 1),
    if rem.getD j 0 ≥ rem.getD (j + 1) 0 then j + 1 else 0 := rfl

/-- The weak major index of the empty list is `0`. -/
@[simp, grind =] lemma wmaj_nil : wmaj [] = 0 := by simp [wmaj_def]

/-- The weak major index of a singleton list is `0`. -/
@[simp, grind =] lemma wmaj_singleton (a : ℕ) : wmaj [a] = 0 := by simp [wmaj_def]

/-- The cut-off weak major index $\mathrm{wmaj}_k(\boldsymbol{\rho})$ summing weak descent
positions `j + 1` over `j < min k (rem.length - 1)`. -/
@[expose] def wmajK (k : ℕ) (rem : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range (min k (rem.length - 1)),
    if rem.getD j 0 ≥ rem.getD (j + 1) 0 then j + 1 else 0

/-- Explicit unfolding of `wmajK`. -/
lemma wmajK_def (k : ℕ) (rem : List ℕ) : wmajK k rem =
    ∑ j ∈ Finset.range (min k (rem.length - 1)),
      if rem.getD j 0 ≥ rem.getD (j + 1) 0 then j + 1 else 0 := rfl

/-- Zero cut-off gives `wmajK 0 rem = 0`. -/
@[simp, grind =] lemma wmajK_zero (rem : List ℕ) : wmajK 0 rem = 0 := by simp [wmajK_def]

/-- Cut-off weak major index of the empty list is `0`. -/
@[simp, grind =] lemma wmajK_nil (k : ℕ) : wmajK k [] = 0 := by simp [wmajK_def]

/-- Cut-off weak major index of a singleton list is `0`. -/
@[simp, grind =] lemma wmajK_singleton (k a : ℕ) : wmajK k [a] = 0 := by simp [wmajK_def]

/-- Cut-off at `rem.length - 1` equals `wmaj rem`. -/
@[simp, grind =] lemma wmajK_length_sub_one (rem : List ℕ) :
    wmajK (rem.length - 1) rem = wmaj rem := by simp [wmajK_def, wmaj_def]

/-- When `rem.length - 1 ≤ k`, `wmajK k rem` coincides with `wmaj rem`. -/
theorem wmajK_eq_wmaj {k : ℕ} {rem : List ℕ} (hk : rem.length - 1 ≤ k) :
    wmajK k rem = wmaj rem := by rw [wmajK_def, wmaj_def, min_eq_right hk]

/-- Stepping the cut-off index from `k` to `k + 1` while `k + 1 < rem.length`. -/
theorem wmajK_succ_of_lt {k : ℕ} {rem : List ℕ} (hk : k + 1 < rem.length) :
    wmajK (k + 1) rem =
      wmajK k rem + if rem.getD k 0 ≥ rem.getD (k + 1) 0 then k + 1 else 0 := by
  rw [wmajK_def, wmajK_def, min_eq_left (by omega), min_eq_left (by omega), Finset.sum_range_succ]

/-- Splitting off the final comparison of `wmaj rem` when `2 ≤ rem.length`. -/
theorem wmaj_eq_wmajK_add {rem : List ℕ} (h : 2 ≤ rem.length) :
    wmaj rem = wmajK (rem.length - 2) rem +
      if rem.getD (rem.length - 2) 0 ≥ rem.getD (rem.length - 1) 0 then
        rem.length - 1
      else 0 := by
  have hsub : rem.length - 2 + 1 = rem.length - 1 := by omega
  rw [← wmajK_length_sub_one rem, ← hsub, wmajK_succ_of_lt (by omega), hsub]

/-- Evaluation witness $\mathrm{wmaj}([2, 1, 1, 2, 1]) = 7$. -/
theorem wmaj_example_one : wmaj [2, 1, 1, 2, 1] = 7 := by decide

/-- Evaluation witness $\mathrm{wmaj}([1, 1, 2, 1, 2, 1]) = 9$. -/
theorem wmaj_example_two : wmaj [1, 1, 2, 1, 2, 1] = 9 := by decide

/-- Cut-off witness $\mathrm{wmaj}_2([2, 1, 1, 2, 1]) = 3$. -/
theorem wmajK_example_one : wmajK 2 [2, 1, 1, 2, 1] = 3 := by decide

end WeakMajorIndex

/-! ### Simple $q$-Binomial Summation -/

section SimpleQBinomSum

/-- `Finset.range` form of the $q$-hockey-stick identity over any semiring `A`:
$\sum_{k=0}^{N-1} Q^k \binom{M + k}{M}_Q = \binom{M + N}{M + 1}_Q$. -/
theorem sum_range_pow_mul_qBinom {A : Type*} [Semiring A] (Q : A) (M N : ℕ) :
    ∑ k ∈ Finset.range N, Q ^ k * qBinom Q (M + k) M = qBinom Q (M + N) (M + 1) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    exact (qBinom_eq_zero_of_lt Q (Nat.lt_succ_self M)).symm
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc, qBinom_succ_succ' Q (M + N) M,
      Nat.add_sub_cancel_left]

/-- `Finset.Icc 1 N` form of the $q$-hockey-stick identity over any semiring `A`:
$\sum_{k=1}^{N} Q^{k-1} \binom{M + k - 1}{M}_Q = \binom{M + N}{M + 1}_Q$. -/
theorem sum_Icc_pow_mul_qBinom {A : Type*} [Semiring A] (Q : A) (M N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Q ^ (k - 1) * qBinom Q (M + k - 1) M = qBinom Q (M + N) (M + 1) := by
  rw [← sum_range_pow_mul_qBinom Q M N]; symm
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
    (fun _ _ _ _ hab ↦ by omega)
    (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
      by have := Finset.mem_Icc.mp hb; omega⟩)
    (fun k _ ↦ by rw [Nat.add_sub_cancel, show M + (k + 1) - 1 = M + k by omega])

/-- Shifted $q$-hockey-stick summation over any semiring `A`:
$\sum_{i = m}^{r + m} Q^{i - m} \binom{i - 1}{m - 1}_Q = \binom{r + m}{m}_Q$ for $1 \le m$. -/
theorem sum_Icc_pow_sub_mul_qBinom {A : Type*} [Semiring A] (Q : A) {m : ℕ} (hm : 1 ≤ m)
    (r : ℕ) :
    ∑ i ∈ Finset.Icc m (r + m), Q ^ (i - m) * qBinom Q (i - 1) (m - 1) = qBinom Q (r + m) m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := sum_Icc_pow_mul_qBinom Q n (r + 1)
  rw [show n + (r + 1) = r + (n + 1) by omega] at h; rw [Nat.add_sub_cancel, ← h]; symm
  refine Finset.sum_bij (fun k _ ↦ k + n)
    (fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨_, _⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ hab ↦ by omega)
    (fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
      exact ⟨i - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
      rw [show k + n - (n + 1) = k - 1 by omega, show k + n - 1 = n + k - 1 by omega])

/-- Shifted $q$-hockey-stick summation over any commutative semiring `A`:
$\sum_{k = 1}^{N} Q^{k + c - 1} \binom{c + k - 2}{c - 1}_Q = Q^c \binom{c + N - 1}{c}_Q$ for
$1 \le c$. -/
theorem sum_Icc_pow_add_mul_qBinom {A : Type*} [CommSemiring A] (Q : A) {c : ℕ} (hc : 1 ≤ c)
    (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Q ^ (k + c - 1) * qBinom Q (c + k - 2) (c - 1) =
      Q ^ c * qBinom Q (c + N - 1) c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc
  have h := congrArg (fun x ↦ Q ^ (d + 1) * x) (sum_Icc_pow_mul_qBinom Q d N)
  rw [Finset.mul_sum] at h
  rw [Nat.add_sub_cancel, show d + 1 + N - 1 = d + N by omega, ← h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
  rw [show k + (d + 1) - 1 = (d + 1) + (k - 1) by omega,
    show d + 1 + k - 2 = d + k - 1 by omega, pow_add, mul_assoc]

end SimpleQBinomSum

/-! ### Rectangular Boxes -/

section RectBoxes

private lemma antitone_snoc {n : ℕ} {g : Fin n → ℕ} (hg : Antitone g) :
    Antitone (Fin.snoc (α := fun _ ↦ ℕ) g 0) := by
  intro i₁ i₂ hij; revert i₁ hij
  refine Fin.lastCases (fun _ _ ↦ by rw [Fin.snoc_last]; exact Nat.zero_le _) (fun j₂ ↦
    Fin.lastCases (fun h ↦ absurd h (Fin.castSucc_lt_last j₂).not_ge) fun j₁ h ↦ by
      simpa only [Fin.snoc_castSucc] using hg (Fin.castSucc_le_castSucc_iff.mp h)) i₂

private lemma le_sum_of_one_le {k : ℕ} {f : Fin k → ℕ} (hf : ∀ i, 1 ≤ f i) : k ≤ ∑ i, f i := by
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, f i := Finset.sum_le_sum fun i _ ↦ hf i

private lemma sum_fin_sub_one {k : ℕ} {f : Fin k → ℕ} (hf : ∀ i, 1 ≤ f i) :
    ∑ i : Fin k, (f i - 1) = (∑ i : Fin k, f i) - k := by
  have hadd : ∑ i : Fin k, (f i - 1) + k = ∑ i : Fin k, f i := by
    calc ∑ i : Fin k, (f i - 1) + k = ∑ i : Fin k, (f i - 1) + ∑ _i : Fin k, 1 := by simp
      _ = ∑ i : Fin k, ((f i - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin k, f i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hf i)
  omega

private lemma sum_fin_sub_one_eq_choose_two (k : ℕ) :
    ∑ i : Fin k, (k - 1 - (i : ℕ)) = k.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ k - 1 - i) k]
  cases k with
  | zero => simp
  | succ n =>
    have href : ∑ i ∈ Finset.range (n + 1), (n - i) = ∑ i ∈ Finset.range (n + 1), i := by
      simpa only [Nat.succ_sub_one] using Finset.sum_range_reflect (fun i ↦ i) (n + 1)
    simp only [Nat.add_one_sub_one]
    rw [href, Finset.sum_range_id, Nat.choose_two_right, Nat.add_one_sub_one, Nat.mul_comm]

/-- The finite set of weakly decreasing `k`-tuples `f : Fin k → ℕ` bounded by `l`. -/
@[expose] def rectBox (k l : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic l).filter Antitone

/-- Explicit unfolding of `rectBox`. -/
lemma rectBox_def (k l : ℕ) :
    rectBox k l = (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic l).filter Antitone := rfl

/-- Membership characterization for `rectBox`. -/
@[simp, grind =] lemma mem_rectBox_iff {k l : ℕ} {f : Fin k → ℕ} :
    f ∈ rectBox k l ↔ Antitone f ∧ ∀ i, f i ≤ l := by
  simp only [rectBox_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

/-- Every `rectBox k l` decomposes into a disjoint union of `rectPartitions k l j` over
`j ≤ k * l`. -/
theorem rectBox_eq_biUnion_rectPartitions (k l : ℕ) :
    rectBox k l = (Finset.Iic (k * l)).biUnion (rectPartitions k l) := by
  ext f
  simp only [mem_rectBox_iff, Finset.mem_biUnion, Finset.mem_Iic, mem_rectPartitions_iff,
    isRectPartition_iff]
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨∑ i, f i, ?_, ha, hb, rfl⟩, fun ⟨_, _, ha, hb, _⟩ ↦ ⟨ha, hb⟩⟩
  calc ∑ i : Fin k, f i ≤ ∑ _i : Fin k, l := Finset.sum_le_sum fun i _ ↦ hb i
    _ = k * l := by simp

/-- Generating function of `rectBox k l`: $\sum_{f \in \mathrm{rectBox}(k, l)} Q^{|f|} =
\binom{k + l}{k}_Q$ over any commutative semiring `A`. -/
theorem sum_rectBox_pow {A : Type*} [CommSemiring A] (Q : A) (k l : ℕ) :
    ∑ f ∈ rectBox k l, Q ^ (∑ i, f i) = qBinom Q (k + l) k := by
  induction k generalizing l with
  | zero =>
    have huniq : rectBox 0 l = {Fin.elim0} := by
      ext f; simp only [mem_rectBox_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun hf ↦ by
        subst hf; exact ⟨fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    simp [huniq]
  | succ k ihk =>
    induction l with
    | zero =>
      have huniq : rectBox (k + 1) 0 = {fun _ ↦ 0} := by
        ext f; simp only [mem_rectBox_iff, Finset.mem_singleton]
        exact ⟨fun ⟨_, hb⟩ ↦ funext fun i ↦ Nat.eq_zero_of_le_zero (hb i),
          fun hf ↦ by subst hf; exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩⟩
      simp [huniq]
    | succ l ihl =>
      have hsplit := Finset.sum_filter_add_sum_filter_not (rectBox (k + 1) (l + 1))
        (fun f ↦ f (Fin.last k) = 0) (fun f ↦ Q ^ (∑ i, f i))
      have h0 : ∑ f ∈ (rectBox (k + 1) (l + 1)).filter (fun f ↦ f (Fin.last k) = 0),
          Q ^ (∑ i, f i) = ∑ g ∈ rectBox k (l + 1), Q ^ (∑ i, g i) :=
        Finset.sum_bij (fun f _ ↦ Fin.init f)
          (fun f hf ↦ by
            simp only [Finset.mem_filter, mem_rectBox_iff] at hf ⊢
            exact ⟨fun i₁ i₂ hij ↦ hf.1.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
              fun i ↦ hf.1.2 i.castSucc⟩)
          (fun f₁ hf₁ f₂ hf₂ hinit ↦ by
            simp only [Finset.mem_filter] at hf₁ hf₂; ext i
            exact Fin.lastCases (by rw [hf₁.2, hf₂.2]) (fun j ↦ congrFun hinit j) i)
          (fun g hg ↦ by
            simp only [mem_rectBox_iff] at hg
            refine ⟨Fin.snoc (α := fun _ ↦ ℕ) g 0, ?_, by ext i; simp [Fin.init]⟩
            simp only [Finset.mem_filter, mem_rectBox_iff, Fin.snoc_last, and_true]
            exact ⟨antitone_snoc hg.1, Fin.lastCases (by rw [Fin.snoc_last]; exact Nat.zero_le _)
              fun j ↦ by simpa only [Fin.snoc_castSucc] using hg.2 j⟩)
          (fun f hf ↦ by
            simp only [Finset.mem_filter] at hf
            congr 1; rw [Fin.sum_univ_castSucc, hf.2, add_zero]; rfl)
      have h1 : ∑ f ∈ (rectBox (k + 1) (l + 1)).filter (fun f ↦ ¬ f (Fin.last k) = 0),
          Q ^ (∑ i, f i) = Q ^ (k + 1) * ∑ g ∈ rectBox (k + 1) l, Q ^ (∑ i, g i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun f _ i ↦ f i - 1)
          (fun f hf ↦ by
            simp only [Finset.mem_filter, mem_rectBox_iff] at hf ⊢
            exact ⟨fun i₁ i₂ hij ↦ Nat.sub_le_sub_right (hf.1.1 hij) 1,
              fun i ↦ Nat.sub_le_of_le_add (hf.1.2 i)⟩)
          (fun f₁ hf₁ f₂ hf₂ heq ↦ by
            simp only [Finset.mem_filter, mem_rectBox_iff] at hf₁ hf₂; ext i
            have := hf₁.1.1 (Fin.le_last i); have := hf₂.1.1 (Fin.le_last i)
            have hi := congrFun heq i; omega)
          (fun g hg ↦ by
            simp only [mem_rectBox_iff] at hg
            refine ⟨fun i ↦ g i + 1, ?_, by ext i; exact Nat.add_sub_cancel (g i) 1⟩
            simp only [Finset.mem_filter, mem_rectBox_iff]
            exact ⟨⟨fun i₁ i₂ hij ↦ Nat.add_le_add_right (hg.1 hij) 1,
              fun i ↦ Nat.add_le_add_right (hg.2 i) 1⟩, Nat.succ_ne_zero _⟩)
          (fun f hf ↦ by
            simp only [Finset.mem_filter, mem_rectBox_iff] at hf
            have hf1 : ∀ i, 1 ≤ f i := fun i ↦ by have := hf.1.1 (Fin.le_last i); omega
            have hle := le_sum_of_one_le hf1; have hsub := sum_fin_sub_one hf1
            rw [show ∑ i : Fin (k + 1), f i = (k + 1) + ∑ i : Fin (k + 1), (f i - 1) by omega,
              pow_add])
      rw [← hsplit, h0, h1, ihk (l + 1), ihl,
        show k + 1 + l = k + l + 1 by omega, show k + (l + 1) = k + l + 1 by omega,
        show k + 1 + (l + 1) = (k + l + 1) + 1 by omega, add_comm (qBinom Q (k + l + 1) k)]
      exact (qBinom_succ_succ Q (k + l + 1) k).symm

/-- Cardinality-weighted sum of `rectPartitions k l j` equals `qBinom Q (k + l) k`. -/
theorem sum_Iic_card_rectPartitions_mul_pow {A : Type*} [CommSemiring A] (Q : A) (k l : ℕ) :
    ∑ j ∈ Finset.Iic (k * l), ((rectPartitions k l j).card : A) * Q ^ j = qBinom Q (k + l) k := by
  rw [← sum_rectBox_pow Q k l, rectBox_eq_biUnion_rectPartitions, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun f hf ↦ by rw [(mem_rectPartitions_iff.mp hf).2.2],
      Finset.sum_const, nsmul_eq_mul]
  · intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro f hf₁ hf₂
    exact hne ((mem_rectPartitions_iff.mp hf₁).2.2.symm.trans (mem_rectPartitions_iff.mp hf₂).2.2)

/-- The finite set of strictly decreasing `k`-tuples `f : Fin k → ℕ` bounded by `l`. -/
@[expose] def strictRectBox (k l : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic l).filter StrictAnti

/-- Explicit unfolding of `strictRectBox`. -/
lemma strictRectBox_def (k l : ℕ) :
    strictRectBox k l = (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic l).filter StrictAnti := rfl

/-- Membership characterization for `strictRectBox`. -/
@[simp, grind =] lemma mem_strictRectBox_iff {k l : ℕ} {f : Fin k → ℕ} :
    f ∈ strictRectBox k l ↔ StrictAnti f ∧ ∀ i, f i ≤ l := by
  simp only [strictRectBox_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

/-- When `l < k - 1`, `strictRectBox k l` is empty. -/
theorem strictRectBox_eq_empty_of_lt_pred {k l : ℕ} (hl : l < k - 1) :
    strictRectBox k l = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun f hf ↦ ?_
  rw [mem_strictRectBox_iff] at hf; have hkpos : 0 < k := by omega
  have hpart : IsStrictRectPartition k l (∑ i, f i) f := ⟨hf.1, hf.2, rfl⟩
  have hgap := (isStrictRectPartition_iff_add_sub_le.mp hpart).1
    (show (⟨0, hkpos⟩ : Fin k) ≤ ⟨k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩ by simp)
  have h0 := hf.2 ⟨0, hkpos⟩; dsimp only at hgap; omega

/-- Every `strictRectBox k l` decomposes into a disjoint union of `strictRectPartitions k l j` over
`j ≤ k * l`. -/
theorem strictRectBox_eq_biUnion_strictRectPartitions (k l : ℕ) :
    strictRectBox k l = (Finset.Iic (k * l)).biUnion (strictRectPartitions k l) := by
  ext f
  simp only [mem_strictRectBox_iff, Finset.mem_biUnion, Finset.mem_Iic,
    mem_strictRectPartitions_iff, isStrictRectPartition_iff]
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨∑ i, f i, ?_, ha, hb, rfl⟩, fun ⟨_, _, ha, hb, _⟩ ↦ ⟨ha, hb⟩⟩
  calc ∑ i : Fin k, f i ≤ ∑ _i : Fin k, l := Finset.sum_le_sum fun i _ ↦ hb i
    _ = k * l := by simp

/-- Staircase-shift bijection `strictRectBox k l ≃ rectBox k (l - (k - 1))` for `k - 1 ≤ l`. -/
def strictRectBoxEquivRectBox {k l : ℕ} (hk : k - 1 ≤ l) :
    strictRectBox k l ≃ rectBox k (l - (k - 1)) where
  toFun f :=
    have hf := mem_strictRectBox_iff.mp f.2
    have hsp : IsStrictRectPartition k l (∑ i, f.1 i) f.1 := ⟨hf.1, hf.2, rfl⟩
    have hle : k * (k - 1) / 2 ≤ ∑ i, f.1 i := by
      calc k * (k - 1) / 2 = ∑ i : Fin k, (k - 1 - (i : ℕ)) := by
            rw [sum_fin_sub_one_eq_choose_two, Nat.choose_two_right, Nat.mul_comm]
        _ ≤ ∑ i : Fin k, f.1 i := Finset.sum_le_sum fun i _ ↦ hsp.sub_le i
    let mu := strictRectPartitionsEquiv hk hle ⟨f.1, mem_strictRectPartitions_iff.mpr hsp⟩
    ⟨mu.1, mem_rectBox_iff.mpr
      ⟨(mem_rectPartitions_iff.mp mu.2).1, (mem_rectPartitions_iff.mp mu.2).2.1⟩⟩
  invFun g :=
    have hg := mem_rectBox_iff.mp g.2
    let j := ∑ i, g.1 i + k * (k - 1) / 2
    let mu : rectPartitions k (l - (k - 1)) (j - k * (k - 1) / 2) :=
      ⟨g.1, mem_rectPartitions_iff.mpr ⟨hg.1, hg.2, (Nat.add_sub_cancel _ _).symm⟩⟩
    let lam := (strictRectPartitionsEquiv hk (Nat.le_add_left _ _)).symm mu
    ⟨lam.1, mem_strictRectBox_iff.mpr
      ⟨(mem_strictRectPartitions_iff.mp lam.2).1, (mem_strictRectPartitions_iff.mp lam.2).2.1⟩⟩
  left_inv f := by
    ext i; simp only [strictRectPartitionsEquiv_apply_coe, strictRectPartitionsEquiv_symm_apply_coe]
    have hf := mem_strictRectBox_iff.mp f.2
    exact Nat.sub_add_cancel
      (IsStrictRectPartition.sub_le (k := k) (l := l) (j := ∑ x, f.1 x) ⟨hf.1, hf.2, rfl⟩ i)
  right_inv g := by
    ext i
    simp only [strictRectPartitionsEquiv_apply_coe, strictRectPartitionsEquiv_symm_apply_coe,
      Nat.add_sub_cancel]

/-- Forward coordinate evaluation of `strictRectBoxEquivRectBox`. -/
@[simp, grind =] lemma strictRectBoxEquivRectBox_apply_coe {k l : ℕ} (hk : k - 1 ≤ l)
    (f : strictRectBox k l) (i : Fin k) :
    (strictRectBoxEquivRectBox hk f : Fin k → ℕ) i = (f : Fin k → ℕ) i - (k - 1 - (i : ℕ)) := by
  simp only [strictRectBoxEquivRectBox, Equiv.coe_fn_mk, strictRectPartitionsEquiv_apply_coe]

/-- Inverse coordinate evaluation of `strictRectBoxEquivRectBox`. -/
@[simp, grind =] lemma strictRectBoxEquivRectBox_symm_apply_coe {k l : ℕ} (hk : k - 1 ≤ l)
    (g : rectBox k (l - (k - 1))) (i : Fin k) :
    ((strictRectBoxEquivRectBox hk).symm g : Fin k → ℕ) i =
      (g : Fin k → ℕ) i + (k - 1 - (i : ℕ)) := by
  simp only [strictRectBoxEquivRectBox, Equiv.coe_fn_symm_mk,
    strictRectPartitionsEquiv_symm_apply_coe]

/-- Generating function of `strictRectBox k l`:
$\sum_{f \in \mathrm{strictRectBox}(k, l)} Q^{|f|} = Q^{\binom{k}{2}} \binom{l + 1}{k}_Q$ over any
commutative semiring `A`. -/
theorem sum_strictRectBox_pow {A : Type*} [CommSemiring A] (Q : A) (k l : ℕ) :
    ∑ f ∈ strictRectBox k l, Q ^ (∑ i, f i) = Q ^ (k.choose 2) * qBinom Q (l + 1) k := by
  cases k with
  | zero =>
    have huniq : strictRectBox 0 l = {Fin.elim0} := by
      ext f; simp only [mem_strictRectBox_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun hf ↦ by
        subst hf; exact ⟨fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    simp [huniq]
  | succ n =>
    by_cases hl : l < n
    · rw [strictRectBox_eq_empty_of_lt_pred (by omega), Finset.sum_empty,
        qBinom_eq_zero_of_lt Q (by omega : l + 1 < n + 1), mul_zero]
    · have hk : (n + 1) - 1 ≤ l := by omega
      have hsum : ∑ f ∈ strictRectBox (n + 1) l, Q ^ (∑ i, f i) =
          ∑ g ∈ rectBox (n + 1) (l - n), Q ^ ((n + 1).choose 2 + ∑ i, g i) := by
        refine Finset.sum_bij (fun f hf ↦ (strictRectBoxEquivRectBox hk ⟨f, hf⟩).1)
          (fun _ hf ↦ (strictRectBoxEquivRectBox hk ⟨_, hf⟩).2)
          (fun _ _ _ _ heq ↦ congrArg Subtype.val
            ((strictRectBoxEquivRectBox hk).injective (Subtype.ext heq)))
          (fun g hg ↦ ⟨((strictRectBoxEquivRectBox hk).symm ⟨g, hg⟩).1,
            ((strictRectBoxEquivRectBox hk).symm ⟨g, hg⟩).2,
            congrArg Subtype.val ((strictRectBoxEquivRectBox hk).apply_symm_apply ⟨g, hg⟩)⟩)
          (fun f hf ↦ by
            congr 1; have hf' := mem_strictRectBox_iff.mp hf
            have hsub : ∀ i : Fin (n + 1), (n - (i : ℕ)) ≤ f i := by
              simpa only [Nat.add_one_sub_one] using (IsStrictRectPartition.sub_le (k := n + 1)
                (l := l) (j := ∑ i, f i) ⟨hf'.1, hf'.2, rfl⟩)
            rw [show ∑ i : Fin (n + 1), f i =
                ∑ i : Fin (n + 1), (n - (i : ℕ) + (f i - (n - (i : ℕ)))) from
                Finset.sum_congr rfl fun i _ ↦ (Nat.add_sub_of_le (hsub i)).symm,
              Finset.sum_add_distrib]
            congr 1
            · simpa only [Nat.add_one_sub_one] using sum_fin_sub_one_eq_choose_two (n + 1)
            · exact Finset.sum_congr rfl fun i _ ↦ by
                have hco := strictRectBoxEquivRectBox_apply_coe hk ⟨f, hf⟩ i
                simp only [Nat.add_one_sub_one] at hco; exact hco.symm)
      simp_rw [pow_add, ← Finset.mul_sum] at hsum
      rw [hsum, sum_rectBox_pow, show (n + 1) + (l - n) = l + 1 by omega]

/-- Cardinality-weighted sum of `strictRectPartitions k l j` equals
$Q^{\binom{k}{2}} \binom{l + 1}{k}_Q$. -/
theorem sum_Iic_card_strictRectPartitions_mul_pow {A : Type*} [CommSemiring A] (Q : A)
    (k l : ℕ) :
    ∑ j ∈ Finset.Iic (k * l), ((strictRectPartitions k l j).card : A) * Q ^ j =
      Q ^ (k.choose 2) * qBinom Q (l + 1) k := by
  rw [← sum_strictRectBox_pow Q k l, strictRectBox_eq_biUnion_strictRectPartitions,
    Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun f hf ↦ by rw [(mem_strictRectPartitions_iff.mp hf).2.2],
      Finset.sum_const, nsmul_eq_mul]
  · intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro f hf₁ hf₂
    exact hne ((mem_strictRectPartitions_iff.mp hf₁).2.2.symm.trans
      (mem_strictRectPartitions_iff.mp hf₂).2.2)

end RectBoxes

end Papers.arxiv_2407_16043
