module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.AsymNegOneDown
public import Papers.arxiv_2404_04014.AsymOnePartitions
public import Papers.arxiv_2404_04014.RibbonIdentities

/-!
# Triangular Growth Grids, Diagonal Validity, and Local-Rule Diagrams

Upper-triangular array size sums `triArraySum`, skew and straight triangular growth and dual-growth
grid predicates (`IsSkewTriangularGrowth`, `IsTriangularGrowth`, `IsSkewTriangularDualGrowth`,
`IsTriangularDualGrowth`), diagonal validity (`IsValidTriDiag`, `IsUniformIndexSet`), and
local-rule triangular diagram predicates (`IsTriangularGrowthDiagram`,
`IsTriangularDualGrowthDiagram`) for Florian Schreier-Aigner, *Growth diagram proofs for the
Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 3.2). All declarations in
this module rely only on standard Lean axioms.

## Main declarations

- `triArraySum`, `triArraySum_succ_right`, `triArraySum_diag_step`, `triArraySum_square_step`,
  `triArraySum_last_step`.
- `IsSkewTriangularGrowth`, `IsTriangularGrowth`, `IsSkewTriangularDualGrowth`,
  `IsTriangularDualGrowth`.
- `IsValidTriDiag`, `IsUniformIndexSet`, `isValidTriDiag_allPart`, `isValidTriDiag_evenRow`,
  `isValidTriDiag_zeroDiag`, `isValidTriDiag_negOneAsym`, and uniformity theorems.
- `IsTriangularGrowthDiagram`, `IsTriangularDualGrowthDiagram`, and grid-strip extractions.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Triangular Array Size Sums and Grid Predicates -/

/-- Upper-triangular size sum `∑_{k < l < i} C_{k,l} + ∑_{k < i, k ≤ l < j} C_{k,l}`. -/
def triArraySum {n : ℕ} (C : Fin n → Fin n → ℕ) (i j : Fin (n + 1)) : ℕ :=
  (∑ k : Fin n, ∑ l : Fin n, if k.1 < l.1 ∧ l.1 < i.1 then C k l else 0) +
    (∑ k : Fin n, ∑ l : Fin n, if k.1 < i.1 ∧ k.1 ≤ l.1 ∧ l.1 < j.1 then C k l else 0)

theorem triArraySum_def {n : ℕ} (C : Fin n → Fin n → ℕ) (i j : Fin (n + 1)) :
    triArraySum C i j =
      (∑ k : Fin n, ∑ l : Fin n, if k.1 < l.1 ∧ l.1 < i.1 then C k l else 0) +
        (∑ k : Fin n, ∑ l : Fin n, if k.1 < i.1 ∧ k.1 ≤ l.1 ∧ l.1 < j.1 then C k l else 0) :=
  by rfl

@[simp, grind =] theorem triArraySum_zero_left {n : ℕ} (C : Fin n → Fin n → ℕ)
    (j : Fin (n + 1)) : triArraySum C 0 j = 0 := by
  simp [triArraySum_def]

private theorem sum_fin_ite_lt {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (∑ k : Fin n, if k.1 < i.1 + 1 then f k else 0) =
      (∑ k : Fin n, if k.1 < i.1 then f k else 0) + f i := by
  have h : ∀ k : Fin n, (if k.1 < i.1 + 1 then f k else 0) =
      (if k.1 < i.1 then f k else 0) + (if k = i then f k else 0) := fun k ↦ by
    by_cases hk : k = i <;> [subst hk; have : k.1 ≠ i.1 := fun h1 ↦ hk (Fin.ext h1)] <;>
      split_ifs <;> omega
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem triArraySum_succ_right {n : ℕ} (C : Fin n → Fin n → ℕ) {i : Fin (n + 1)} {j : Fin n}
    (hij : i.1 ≤ j.1) : triArraySum C i j.succ =
      triArraySum C i j.castSucc + ∑ k : Fin n, if k.1 < i.1 then C k j else 0 := by
  simp only [triArraySum_def, Fin.val_succ, Fin.val_castSucc]
  have h2 : ∀ k l : Fin n,
      (if k.1 < i.1 ∧ k.1 ≤ l.1 ∧ l.1 < j.1 + 1 then C k l else 0) =
        (if k.1 < i.1 ∧ k.1 ≤ l.1 ∧ l.1 < j.1 then C k l else 0) +
          (if l = j then (if k.1 < i.1 then C k l else 0) else 0) := fun k l ↦ by
    by_cases hl : l = j <;> [subst hl; have : l.1 ≠ j.1 := fun h1 ↦ hl (Fin.ext h1)] <;>
      split_ifs <;> omega
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  omega

theorem triArraySum_diag_step {n : ℕ} (C : Fin n → Fin n → ℕ) (i : Fin n) :
    triArraySum C i.succ i.succ + triArraySum C i.castSucc i.castSucc =
      2 * triArraySum C i.castSucc i.succ + C i i := by
  have hr := triArraySum_succ_right C (i := i.castSucc) (j := i) le_rfl
  simp only [triArraySum_def, Fin.val_succ, Fin.val_castSucc] at hr ⊢
  have h1 : ∀ k l : Fin n,
      (if k.1 < l.1 ∧ l.1 < i.1 + 1 then C k l else 0) =
        (if k.1 < l.1 ∧ l.1 < i.1 then C k l else 0) +
          (if l = i then (if k.1 < i.1 then C k l else 0) else 0) := fun k l ↦ by
    by_cases hl : l.1 = i.1
    · have heq : l = i := Fin.ext hl; subst heq; split_ifs <;> omega
    · have hne : l ≠ i := fun h ↦ hl (congrArg Fin.val h); split_ifs <;> omega
  have h2 : ∀ k : Fin n,
      (∑ l : Fin n, if k.1 < i.1 + 1 ∧ k.1 ≤ l.1 ∧ l.1 < i.1 + 1 then C k l else 0) =
        (∑ l : Fin n, if k.1 < i.1 ∧ k.1 ≤ l.1 ∧ l.1 < i.1 + 1 then C k l else 0) +
          (if k = i then C i i else 0) := fun k ↦ by
    by_cases hk : k.1 = i.1
    · have heq : k = i := Fin.ext hk; rw [heq]
      have h0 : (∑ l : Fin n, if i.1 < i.1 ∧ i.1 ≤ l.1 ∧ l.1 < i.1 + 1 then C i l else 0) = 0 :=
        by simp
      have h1' : (∑ l : Fin n, if i.1 < i.1 + 1 ∧ i.1 ≤ l.1 ∧ l.1 < i.1 + 1 then C i l else 0) =
          C i i := by
        rw [Finset.sum_eq_single i (fun l _ hl ↦ ite_eq_right_iff.mpr fun h ↦ by
            have : l.1 ≠ i.1 := fun h1 ↦ hl (Fin.ext h1); omega)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp
      rw [h0, h1', zero_add, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    · have hne : k ≠ i := fun h ↦ hk (congrArg Fin.val h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]
      exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> omega
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  omega

theorem triArraySum_square_step {n : ℕ} (C : Fin n → Fin n → ℕ) {i j : Fin n}
    (hij : i.1 < j.1) : triArraySum C i.succ j.succ + triArraySum C i.castSucc j.castSucc =
      triArraySum C i.castSucc j.succ + triArraySum C i.succ j.castSucc + C i j := by
  have hs := triArraySum_succ_right C (i := i.succ) (j := j) hij
  have hc := triArraySum_succ_right C (i := i.castSucc) (j := j) (le_of_lt hij)
  simp only [Fin.val_succ, Fin.val_castSucc] at hs hc
  rw [hs, hc, sum_fin_ite_lt (fun k ↦ C k j) i]
  omega

theorem triArraySum_last_step {n : ℕ} (C : Fin n → Fin n → ℕ) (r : Fin n) :
    triArraySum C r.succ (Fin.last n) =
      triArraySum C r.castSucc (Fin.last n) + C r r +
        (∑ j ∈ Finset.Ioi r, C r j) + (∑ i ∈ Finset.Iio r, C i r) := by
  simp only [triArraySum_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  have h1 : ∀ k l : Fin n,
      (if k.1 < l.1 ∧ l.1 < r.1 + 1 then C k l else 0) =
        (if k.1 < l.1 ∧ l.1 < r.1 then C k l else 0) +
          (if l = r then (if k.1 < r.1 then C k l else 0) else 0) := fun k l ↦ by
    by_cases hl : l.1 = r.1
    · have heq : l = r := Fin.ext hl; subst heq; split_ifs <;> omega
    · have hne : l ≠ r := fun h ↦ hl (congrArg Fin.val h); split_ifs <;> omega
  have h2 : ∀ k : Fin n,
      (∑ l : Fin n, if k.1 < r.1 + 1 ∧ k.1 ≤ l.1 ∧ l.1 < n then C k l else 0) =
        (∑ l : Fin n, if k.1 < r.1 ∧ k.1 ≤ l.1 ∧ l.1 < n then C k l else 0) +
          (if k = r then C r r + ∑ j : Fin n, if r.1 < j.1 then C r j else 0 else 0) := by
    intro k; by_cases hk : k.1 = r.1
    · have heq : k = r := Fin.ext hk; rw [heq]
      have h0 : (∑ l : Fin n, if r.1 < r.1 ∧ r.1 ≤ l.1 ∧ l.1 < n then C r l else 0) = 0 :=
        by simp
      have h1' : ∀ l : Fin n, (if r.1 < r.1 + 1 ∧ r.1 ≤ l.1 ∧ l.1 < n then C r l else 0) =
          (if l = r then C r l else 0) + (if r.1 < l.1 then C r l else 0) := fun l ↦ by
        have hl := l.isLt
        by_cases hlk : l.1 = r.1
        · have heql : l = r := Fin.ext hlk; subst heql; simp
        · have hnel : l ≠ r := fun h ↦ hlk (congrArg Fin.val h); split_ifs <;> omega
      rw [h0, zero_add, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
      simp_rw [h1', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hne : k ≠ r := fun h ↦ hk (congrArg Fin.val h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]
      exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> omega
  have hIoi : (∑ j ∈ Finset.Ioi r, C r j) = ∑ j : Fin n, if r.1 < j.1 then C r j else 0 := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
    simp [Finset.mem_Ioi]
  have hIio : (∑ i ∈ Finset.Iio r, C i r) = ∑ i : Fin n, if i.1 < r.1 then C i r else 0 := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
    simp [Finset.mem_Iio]
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hIoi, hIio]; omega

/-- Skew triangular growth associated with `C` and boundary top chain `S`. -/
def IsSkewTriangularGrowth {n : ℕ} (C : Fin n → Fin n → ℕ)
    (S : Fin (n + 1) → YoungDiagram) (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) : Prop :=
  (∀ j : Fin (n + 1), Λ 0 j = S j) ∧
  (∀ (i : Fin n) (j : Fin (n + 1)), i.1 < j.1 → (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
  (∀ (i : Fin (n + 1)) (j : Fin n), i.1 ≤ j.1 → (Λ i j.succ).InterlacedBy (Λ i j.castSucc)) ∧
  (∀ (i j : Fin (n + 1)), i.1 ≤ j.1 →
    (Λ i j).card + (S 0).card = (S i).card + (S j).card + triArraySum C i j)

theorem isSkewTriangularGrowth_def {n : ℕ} (C : Fin n → Fin n → ℕ)
    (S : Fin (n + 1) → YoungDiagram) (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) :
    IsSkewTriangularGrowth C S Λ =
      ((∀ j : Fin (n + 1), Λ 0 j = S j) ∧
      (∀ (i : Fin n) (j : Fin (n + 1)),
        i.1 < j.1 → (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin n),
        i.1 ≤ j.1 → (Λ i j.succ).InterlacedBy (Λ i j.castSucc)) ∧
      (∀ (i j : Fin (n + 1)), i.1 ≤ j.1 →
        (Λ i j).card + (S 0).card = (S i).card + (S j).card + triArraySum C i j)) := by rfl

/-- Straight triangular growth associated with `C` (`S = ⊥`). -/
def IsTriangularGrowth {n : ℕ} (C : Fin n → Fin n → ℕ)
    (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) : Prop :=
  IsSkewTriangularGrowth C (fun _ ↦ ⊥) Λ

theorem isTriangularGrowth_def {n : ℕ} (C : Fin n → Fin n → ℕ)
    (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) :
    IsTriangularGrowth C Λ = IsSkewTriangularGrowth C (fun _ ↦ ⊥) Λ := by rfl

/-- Skew triangular dual growth associated with `C` and vertical-strip top chain `S`. -/
def IsSkewTriangularDualGrowth {n : ℕ} (C : Fin n → Fin n → ℕ)
    (S : Fin (n + 1) → YoungDiagram) (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) : Prop :=
  (∀ j : Fin (n + 1), Λ 0 j = S j) ∧
  (∀ (i : Fin n) (j : Fin (n + 1)), i.1 < j.1 → (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
  (∀ (i : Fin (n + 1)) (j : Fin n), i.1 ≤ j.1 →
    (Λ i j.succ).IsVerticalStrip (Λ i j.castSucc)) ∧
  (∀ (i j : Fin (n + 1)), i.1 ≤ j.1 →
    (Λ i j).card + (S 0).card = (S i).card + (S j).card + triArraySum C i j)

theorem isSkewTriangularDualGrowth_def {n : ℕ} (C : Fin n → Fin n → ℕ)
    (S : Fin (n + 1) → YoungDiagram) (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) :
    IsSkewTriangularDualGrowth C S Λ =
      ((∀ j : Fin (n + 1), Λ 0 j = S j) ∧
      (∀ (i : Fin n) (j : Fin (n + 1)),
        i.1 < j.1 → (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin n),
        i.1 ≤ j.1 → (Λ i j.succ).IsVerticalStrip (Λ i j.castSucc)) ∧
      (∀ (i j : Fin (n + 1)), i.1 ≤ j.1 →
        (Λ i j).card + (S 0).card = (S i).card + (S j).card + triArraySum C i j)) := by rfl

/-- Straight triangular dual growth associated with `C` (`S = ⊥`). -/
def IsTriangularDualGrowth {n : ℕ} (C : Fin n → Fin n → ℕ)
    (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) : Prop :=
  IsSkewTriangularDualGrowth C (fun _ ↦ ⊥) Λ

theorem isTriangularDualGrowth_def {n : ℕ} (C : Fin n → Fin n → ℕ)
    (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) :
    IsTriangularDualGrowth C Λ = IsSkewTriangularDualGrowth C (fun _ ↦ ⊥) Λ := by rfl

/-- Uniform validity condition on the diagonal of `C` with respect to `indexSet`. -/
def IsValidTriDiag {n : ℕ} (indexSet : YoungDiagram → ℕ → Finset ℕ)
    (C : Fin n → Fin n → ℕ) : Prop :=
  ∀ (i : Fin n) (lam : YoungDiagram) (d : ℕ), d ∈ indexSet lam (d + C i i)

theorem isValidTriDiag_def {n : ℕ} (indexSet : YoungDiagram → ℕ → Finset ℕ)
    (C : Fin n → Fin n → ℕ) : IsValidTriDiag indexSet C =
      ∀ (i : Fin n) (lam : YoungDiagram) (d : ℕ), d ∈ indexSet lam (d + C i i) := by rfl

@[simp, grind =] theorem isValidTriDiag_iff {n : ℕ}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {C : Fin n → Fin n → ℕ} :
    IsValidTriDiag indexSet C ↔
      ∀ (i : Fin n) (lam : YoungDiagram) (d : ℕ), d ∈ indexSet lam (d + C i i) := Iff.rfl

/-- Uniformity of `indexSet` under difference `k - d = c`. -/
def IsUniformIndexSet (indexSet : YoungDiagram → ℕ → Finset ℕ) : Prop :=
  ∀ (lam₁ lam₂ : YoungDiagram) (d₁ d₂ c : ℕ),
    d₁ ∈ indexSet lam₁ (d₁ + c) → d₂ ∈ indexSet lam₂ (d₂ + c)

theorem isUniformIndexSet_def (indexSet : YoungDiagram → ℕ → Finset ℕ) :
    IsUniformIndexSet indexSet = ∀ (lam₁ lam₂ : YoungDiagram) (d₁ d₂ c : ℕ),
      d₁ ∈ indexSet lam₁ (d₁ + c) → d₂ ∈ indexSet lam₂ (d₂ + c) := by rfl

theorem isValidTriDiag_allPart {n : ℕ} (C : Fin n → Fin n → ℕ) :
    IsValidTriDiag allPartIndexSet C := fun _ _ _ ↦ by simp

theorem isValidTriDiag_evenRow {n : ℕ} (C : Fin n → Fin n → ℕ) :
    IsValidTriDiag evenRowIndexSet C ↔ ∀ i : Fin n, Even (C i i) := by
  simp [isValidTriDiag_iff]

theorem isValidTriDiag_zeroDiag {n : ℕ} (C : Fin n → Fin n → ℕ) :
    IsValidTriDiag zeroDiagIndexSet C ↔ ∀ i : Fin n, C i i = 0 := by
  simp [isValidTriDiag_iff]

theorem isValidTriDiag_negOneAsym {n : ℕ} (C : Fin n → Fin n → ℕ) :
    IsValidTriDiag negOneAsymIndexSet C ↔ ∀ i : Fin n, C i i = 0 ∨ C i i = 2 := by
  simp only [isValidTriDiag_iff, mem_negOneAsymIndexSet]
  refine ⟨fun h i ↦ by have hi := h i ⊥ 0; omega, fun h i _ d ↦ ?_⟩
  rcases h i with h0 | h2 <;> [left; right] <;> omega

theorem isUniformIndexSet_allPart : IsUniformIndexSet allPartIndexSet := fun _ _ _ _ _ _ ↦ by
  simp
theorem isUniformIndexSet_evenRow : IsUniformIndexSet evenRowIndexSet := fun _ _ _ _ _ h ↦ by
  simp only [mem_evenRowIndexSet, Nat.add_sub_cancel_left] at h ⊢; exact ⟨Nat.le_add_right _ _, h.2⟩
theorem isUniformIndexSet_zeroDiag : IsUniformIndexSet zeroDiagIndexSet := fun _ _ _ _ _ h ↦ by
  simp only [mem_zeroDiagIndexSet] at h ⊢; omega
theorem isUniformIndexSet_negOneAsym : IsUniformIndexSet negOneAsymIndexSet :=
  fun _ _ _ _ _ h ↦ by simp only [mem_negOneAsymIndexSet] at h ⊢; omega

/-- Local-rule triangular `F`-growth diagram predicate on `Λ`. -/
def IsTriangularGrowthDiagram {n : ℕ} {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (F : LocalTriangularGrowthRules X indexSet) (C : Fin n → Fin n → ℕ)
    (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) : Prop :=
  Λ 0 0 ∈ X ∧
  (∀ (i j : Fin n), i.1 < j.1 →
    ∃ h : Λ i.castSucc j.castSucc ∈
        downSetUpTo (Λ i.succ j.castSucc) (Λ i.castSucc j.succ)
          ((Λ i.succ j.castSucc ⊓ Λ i.castSucc j.succ).card -
            (Λ i.castSucc j.castSucc).card + C i j),
      Λ i.succ j.succ = (F.rule _ _ _ ⟨Λ i.castSucc j.castSucc, h⟩).1) ∧
  (∀ i : Fin n,
    ∃ h : Λ i.castSucc i.castSucc ∈
        projDownUnion X indexSet (Λ i.castSucc i.succ)
          ((Λ i.castSucc i.succ).card - (Λ i.castSucc i.castSucc).card + C i i),
      Λ i.succ i.succ = (F.projRule _ _ ⟨Λ i.castSucc i.castSucc, h⟩).1)

/-- Local-rule triangular dual `F*`-growth diagram predicate on `Λ`. -/
def IsTriangularDualGrowthDiagram {n : ℕ} {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (Fstar : LocalTriangularDualGrowthRules X indexSet) (C : Fin n → Fin n → ℕ)
    (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) : Prop :=
  Λ 0 0 ∈ X ∧
  (∀ (i j : Fin n), i.1 < j.1 →
    ∃ h : Λ i.castSucc j.castSucc ∈
        downDualSetPair (Λ i.succ j.castSucc) (Λ i.castSucc j.succ)
          ((Λ i.succ j.castSucc ⊓ Λ i.castSucc j.succ).card -
            (Λ i.castSucc j.castSucc).card + C i j),
      Λ i.succ j.succ = (Fstar.rule _ _ _ ⟨Λ i.castSucc j.castSucc, h⟩).1) ∧
  (∀ i : Fin n,
    ∃ h : Λ i.castSucc i.castSucc ∈
        projDualDownUnion X indexSet (Λ i.castSucc i.succ)
          ((Λ i.castSucc i.succ).card - (Λ i.castSucc i.castSucc).card + C i i),
      Λ i.succ i.succ = (Fstar.projRule _ _ ⟨Λ i.castSucc i.castSucc, h⟩).1)

theorem isTriangularGrowthDiagram_def {n : ℕ} {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (F : LocalTriangularGrowthRules X indexSet) (C : Fin n → Fin n → ℕ)
    (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) :
    IsTriangularGrowthDiagram F C Λ =
      (Λ 0 0 ∈ X ∧
      (∀ (i j : Fin n), i.1 < j.1 →
        ∃ h : Λ i.castSucc j.castSucc ∈
            downSetUpTo (Λ i.succ j.castSucc) (Λ i.castSucc j.succ)
              ((Λ i.succ j.castSucc ⊓ Λ i.castSucc j.succ).card -
                (Λ i.castSucc j.castSucc).card + C i j),
          Λ i.succ j.succ = (F.rule _ _ _ ⟨Λ i.castSucc j.castSucc, h⟩).1) ∧
      (∀ i : Fin n,
        ∃ h : Λ i.castSucc i.castSucc ∈
            projDownUnion X indexSet (Λ i.castSucc i.succ)
              ((Λ i.castSucc i.succ).card - (Λ i.castSucc i.castSucc).card + C i i),
          Λ i.succ i.succ = (F.projRule _ _ ⟨Λ i.castSucc i.castSucc, h⟩).1)) := by rfl

theorem isTriangularDualGrowthDiagram_def {n : ℕ} {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ}
    (Fstar : LocalTriangularDualGrowthRules X indexSet) (C : Fin n → Fin n → ℕ)
    (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram) :
    IsTriangularDualGrowthDiagram Fstar C Λ =
      (Λ 0 0 ∈ X ∧
      (∀ (i j : Fin n), i.1 < j.1 →
        ∃ h : Λ i.castSucc j.castSucc ∈
            downDualSetPair (Λ i.succ j.castSucc) (Λ i.castSucc j.succ)
              ((Λ i.succ j.castSucc ⊓ Λ i.castSucc j.succ).card -
                (Λ i.castSucc j.castSucc).card + C i j),
          Λ i.succ j.succ = (Fstar.rule _ _ _ ⟨Λ i.castSucc j.castSucc, h⟩).1) ∧
      (∀ i : Fin n,
        ∃ h : Λ i.castSucc i.castSucc ∈
            projDualDownUnion X indexSet (Λ i.castSucc i.succ)
              ((Λ i.castSucc i.succ).card - (Λ i.castSucc i.castSucc).card + C i i),
          Λ i.succ i.succ = (Fstar.projRule _ _ ⟨Λ i.castSucc i.castSucc, h⟩).1)) := by rfl

private theorem card_sup_add_card_inf (lam rho : YoungDiagram) :
    (lam ⊔ rho).card + (lam ⊓ rho).card = lam.card + rho.card :=
  Finset.card_union_add_card_inter lam.cells rho.cells

private theorem card_mono_diagram {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.card ≤ ν.card :=
  Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h)

private theorem tri_card_induction {n : ℕ} (C : Fin n → Fin n → ℕ)
    (Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram)
    (hsq : ∀ i j : Fin n, i.1 < j.1 →
      (Λ i.succ j.succ).card + (Λ i.castSucc j.castSucc).card =
        (Λ i.succ j.castSucc).card + (Λ i.castSucc j.succ).card + C i j)
    (hdiag : ∀ i : Fin n,
      (Λ i.succ i.succ).card + (Λ i.castSucc i.castSucc).card =
        2 * (Λ i.castSucc i.succ).card + C i i) :
    ∀ (i j : Fin (n + 1)), i.1 ≤ j.1 →
      (Λ i j).card + (Λ 0 0).card =
        (Λ 0 i).card + (Λ 0 j).card + triArraySum C i j := by
  suffices h : ∀ (j i : Fin (n + 1)), i.1 ≤ j.1 →
      (Λ i j).card + (Λ 0 0).card =
        (Λ 0 i).card + (Λ 0 j).card + triArraySum C i j from fun i j hij ↦ h j i hij
  intro j; induction j using Fin.induction with
  | zero => intro i hi; have hi0 : i = 0 := Fin.ext (by simp at hi; omega); subst hi0; simp
  | succ j ihj =>
    intro i; induction i using Fin.induction with
    | zero => intro _; simp [triArraySum_zero_left, add_comm]
    | succ i ihi =>
      intro hij
      have hij' : i.1 ≤ j.1 := by simp only [Fin.val_succ] at hij; omega
      rcases Nat.lt_or_eq_of_le hij' with hlt | heq
      · have h1 := hsq i j hlt; have h2 := ihj i.succ (by simp [hlt])
        have h3 := ihi (by simp; omega); have h4 := ihj i.castSucc (by simp; omega)
        have hs := triArraySum_square_step C hlt; omega
      · have hij_eq : i = j := Fin.ext heq; subst hij_eq
        have h1 := hdiag i; have h2 := ihi (by simp); have h3 := ihj i.castSucc le_rfl
        have hs := triArraySum_diag_step C i; omega

theorem IsTriangularGrowthDiagram.isSkewTriangularGrowth {n : ℕ} {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {F : LocalTriangularGrowthRules X indexSet}
    {C : Fin n → Fin n → ℕ} {Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularGrowthDiagram F C Λ) :
    IsSkewTriangularGrowth C (fun j ↦ Λ 0 j) Λ := by
  obtain ⟨_, hsq, hdiag⟩ := hΛ
  refine ⟨fun _ ↦ rfl, fun i j hij ↦ ?_, fun i j hij ↦ ?_, tri_card_induction C Λ ?_ ?_⟩
  · obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j = j'.succ :=
      ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | heq
    · obtain ⟨hmem, hν⟩ := hsq i j' hlt
      have hu := (F.rule _ _ _ ⟨_, hmem⟩).2; rw [← hν, mem_upSet] at hu; exact hu.2.1
    · have hij' : i = j' := Fin.ext heq; subst hij'
      obtain ⟨hmem, hν⟩ := hdiag i
      have hu := (F.projRule _ _ ⟨_, hmem⟩).2; rw [← hν, mem_projUpSet] at hu; exact hu.2.1
  · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi' : i = 0 := Fin.ext hi0; subst hi'
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have hjc : j.castSucc = 0 := Fin.ext (by simp [hj0])
        obtain ⟨hmem, _⟩ := hdiag j; rw [hjc] at hmem ⊢
        exact (mem_projDownUnion_iff_card.mp hmem).2.1
      · let z : Fin n := ⟨0, by omega⟩
        have hzc : z.castSucc = 0 := rfl
        obtain ⟨hmem, _⟩ := hsq z j (by simp [z, hjpos]); rw [hzc] at hmem
        exact (mem_downSetUpTo_iff_card.mp hmem).2.1
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin n, i = i'.succ :=
        ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      obtain ⟨hmem, hν⟩ := hsq i' j hij
      have hu := (F.rule _ _ _ ⟨_, hmem⟩).2; rw [← hν, mem_upSet] at hu; exact hu.1
  · intro i j hij; obtain ⟨hmem, hν⟩ := hsq i j hij
    have hu := (F.rule _ _ _ ⟨_, hmem⟩).2; rw [← hν, mem_upSet] at hu
    have hd := mem_downSetUpTo_iff_card.mp hmem
    have hinf := card_mono_diagram (le_inf hd.1.le hd.2.1.le)
    have hsup := card_sup_add_card_inf (Λ i.succ j.castSucc) (Λ i.castSucc j.succ); omega
  · intro i; obtain ⟨hmem, hν⟩ := hdiag i
    have hu := (F.projRule _ _ ⟨_, hmem⟩).2; rw [← hν, mem_projUpSet] at hu
    have hd := mem_projDownUnion_iff_card.mp hmem
    have hle := card_mono_diagram hd.2.1.le; omega

theorem IsTriangularDualGrowthDiagram.isSkewTriangularDualGrowth {n : ℕ} {X : Set YoungDiagram}
    {indexSet : YoungDiagram → ℕ → Finset ℕ} {Fstar : LocalTriangularDualGrowthRules X indexSet}
    {C : Fin n → Fin n → ℕ} {Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularDualGrowthDiagram Fstar C Λ) :
    IsSkewTriangularDualGrowth C (fun j ↦ Λ 0 j) Λ := by
  obtain ⟨_, hsq, hdiag⟩ := hΛ
  refine ⟨fun _ ↦ rfl, fun i j hij ↦ ?_, fun i j hij ↦ ?_, tri_card_induction C Λ ?_ ?_⟩
  · obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j = j'.succ :=
      ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | heq
    · obtain ⟨hmem, hν⟩ := hsq i j' hlt
      have hu := (Fstar.rule _ _ _ ⟨_, hmem⟩).2; rw [← hν, mem_upDualSet] at hu; exact hu.2.1
    · have hij' : i = j' := Fin.ext heq; subst hij'
      obtain ⟨hmem, hν⟩ := hdiag i
      have hu := (Fstar.projRule _ _ ⟨_, hmem⟩).2; rw [← hν, mem_projUpSet] at hu; exact hu.2.1
  · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi' : i = 0 := Fin.ext hi0; subst hi'
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have hjc : j.castSucc = 0 := Fin.ext (by simp [hj0])
        obtain ⟨hmem, _⟩ := hdiag j; rw [hjc] at hmem ⊢
        exact (mem_projDualDownUnion_iff_card.mp hmem).2.1
      · let z : Fin n := ⟨0, by omega⟩
        have hzc : z.castSucc = 0 := rfl
        obtain ⟨hmem, _⟩ := hsq z j (by simp [z, hjpos]); rw [hzc] at hmem
        exact (mem_downDualSetPair_iff_card.mp hmem).2.1
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin n, i = i'.succ :=
        ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      obtain ⟨hmem, hν⟩ := hsq i' j hij
      have hu := (Fstar.rule _ _ _ ⟨_, hmem⟩).2; rw [← hν, mem_upDualSet] at hu; exact hu.1
  · intro i j hij; obtain ⟨hmem, hν⟩ := hsq i j hij
    have hu := (Fstar.rule _ _ _ ⟨_, hmem⟩).2; rw [← hν, mem_upDualSet] at hu
    have hd := mem_downDualSetPair_iff_card.mp hmem
    have hinf := card_mono_diagram (le_inf hd.1.le hd.2.1.le)
    have hsup := card_sup_add_card_inf (Λ i.succ j.castSucc) (Λ i.castSucc j.succ); omega
  · intro i; obtain ⟨hmem, hν⟩ := hdiag i
    have hu := (Fstar.projRule _ _ ⟨_, hmem⟩).2; rw [← hν, mem_projUpSet] at hu
    have hd := mem_projDualDownUnion_iff_card.mp hmem
    have hle := card_mono_diagram hd.2.1.le; omega

end Papers.arxiv_2404_04014
