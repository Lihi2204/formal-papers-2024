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

public import Papers.arxiv_2404_04014.RibbonIdentities
public import PaperLib.Combinatorics.Young.DualTableau

/-!
# Fomin Growth Diagrams, Skew RSK Correspondences, and Symmetry

Rectangular and skew growths and dual growths (`Definition 2.6`), local growth rules and backward
reconstruction, weight-preserving bijections `skewRSKEquiv`, `skewDualRSKEquiv`, `rskEquiv`, and
`dualRskEquiv`, and symmetry for symmetric local growth rules (`Remark 2.12`) for Florian
Schreier-Aigner, *Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Sections 2.3 and 2.4). All
declarations in this module rely only on standard Lean axioms.

## Main declarations

- Grid predicates & readers: `IsSkewGrowth`, `IsGrowth`, `IsSkewDualGrowth`, `IsDualGrowth`,
  `IsLocalGrowthSquare`, `IsLocalDualGrowthSquare`, `IsGrowthDiagram`, `IsDualGrowthDiagram`,
  `readP`, `readQ`, `readDualQ`, `readStraightP`, `readStraightQ`, `readStraightDualQ`.
- Forward fill, backward reconstruction, and master equivalences: `fillSkewGrowth`,
  `unfillSkewGrowth`, `fillSkewDualGrowth`, `unfillSkewDualGrowth`, `skewRSKEquiv`,
  `skewDualRSKEquiv`, `rskEquiv`, `dualRskEquiv`, and weight-preservation theorems.
- Symmetry: `isGrowthDiagram_transpose_iff`, `skewRSKEquiv_transpose`, `rskEquiv_transpose`.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Grid Helpers, Predicates, and Local Squares -/

private theorem card_bot_yd : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
private theorem card_sup_add_card_inf (lam rho : YoungDiagram) :
    (lam ⊔ rho).card + (lam ⊓ rho).card = lam.card + rho.card :=
  Finset.card_union_add_card_inter lam.cells rho.cells
private theorem card_mono_yd {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.card ≤ ν.card :=
  Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h)
private theorem eq_bot_of_card_zero {μ : YoungDiagram} (h : μ.card = 0) : μ = ⊥ :=
  YoungDiagram.ext (Finset.card_eq_zero.mp h)
private theorem sum_lt_succ {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (∑ a : Fin n, if a.1 < i.1 + 1 then f a else 0) =
      (∑ a : Fin n, if a.1 < i.1 then f a else 0) + f i := by
  have h : ∀ a : Fin n, (if a.1 < i.1 + 1 then f a else 0) =
      (if a.1 < i.1 then f a else 0) + (if a = i then f a else 0) := fun a ↦ by
    by_cases ha : a = i <;> [subst ha; have : a.1 ≠ i.1 := fun h1 ↦ ha (Fin.ext h1)] <;>
      split_ifs <;> omega
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private theorem sum_prefix_row_succ {n m : ℕ} (A : Fin n → Fin m → ℕ) (i : Fin n) (y : ℕ) :
    (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 + 1 ∧ b.1 < y then A a b else 0) =
      (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < y then A a b else 0) +
        ∑ b : Fin m, if b.1 < y then A i b else 0 := by
  have hite : ∀ x, (∑ a : Fin n, ∑ b : Fin m, if a.1 < x ∧ b.1 < y then A a b else 0) =
      ∑ a : Fin n, if a.1 < x then (∑ b : Fin m, if b.1 < y then A a b else 0) else 0 :=
    fun x ↦ Finset.sum_congr rfl fun a _ ↦ by by_cases h : a.1 < x <;> simp [h]
  rw [hite, hite, sum_lt_succ]
private theorem sum_prefix_col_succ {n m : ℕ} (A : Fin n → Fin m → ℕ) (x : ℕ) (j : Fin m) :
    (∑ a : Fin n, ∑ b : Fin m, if a.1 < x ∧ b.1 < j.1 + 1 then A a b else 0) =
      (∑ a : Fin n, ∑ b : Fin m, if a.1 < x ∧ b.1 < j.1 then A a b else 0) +
        ∑ a : Fin n, if a.1 < x then A a j else 0 := by
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => arg 1; rw [Finset.sum_comm]
  simpa only [and_comm] using sum_prefix_row_succ (fun b a ↦ A a b) j x
private theorem grid_card_eq_sum {n m : ℕ} (A : Fin n → Fin m → ℕ)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (hsq : ∀ (i : Fin n) (j : Fin m), (Λ i.succ j.succ).card + (Λ i.castSucc j.castSucc).card =
      (Λ i.succ j.castSucc).card + (Λ i.castSucc j.succ).card + A i j)
    (i : Fin (n + 1)) (j : Fin (m + 1)) : (Λ i j).card + (Λ 0 0).card =
      (Λ i 0).card + (Λ 0 j).card +
        ∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then A a b else 0 := by
  induction i using Fin.induction generalizing j with
  | zero => simp [add_comm]
  | succ i ihi =>
    induction j using Fin.induction with
    | zero => simp
    | succ j ihj =>
      have h1 := ihi j.castSucc; have h2 := ihi j.succ; have h3 := ihj; have hs := hsq i j
      have hp : (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 + 1 ∧ b.1 < j.1 + 1 then A a b else 0) +
          (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then A a b else 0) =
        (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 + 1 ∧ b.1 < j.1 then A a b else 0) +
          (∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 + 1 then A a b else 0) +
          A i j := by
        rw [sum_prefix_row_succ A i (j.1 + 1), sum_prefix_row_succ A i j.1]
        have hlt := sum_lt_succ (A i) j; omega
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 h3 hp ⊢; omega

/-- Skew growth associated with `(A, S_chain, T_chain)` (`Definition 2.6(1)` and §2.4). -/
def IsSkewGrowth {n m : ℕ} (A : Fin n → Fin m → ℕ)
    (S_chain : Fin (n + 1) → YoungDiagram) (T_chain : Fin (m + 1) → YoungDiagram)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : Prop :=
  (∀ i : Fin (n + 1), Λ i 0 = S_chain i) ∧ (∀ j : Fin (m + 1), Λ 0 j = T_chain j) ∧
  (∀ (i : Fin n) (j : Fin (m + 1)), (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
  (∀ (i : Fin (n + 1)) (j : Fin m), (Λ i j.succ).InterlacedBy (Λ i j.castSucc)) ∧
  (∀ (i : Fin (n + 1)) (j : Fin (m + 1)), (Λ i j).card + (S_chain 0).card =
    (S_chain i).card + (T_chain j).card +
      ∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then A a b else 0)
theorem isSkewGrowth_def {n m : ℕ} (A : Fin n → Fin m → ℕ)
    (S_chain : Fin (n + 1) → YoungDiagram) (T_chain : Fin (m + 1) → YoungDiagram)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : IsSkewGrowth A S_chain T_chain Λ =
      ((∀ i : Fin (n + 1), Λ i 0 = S_chain i) ∧ (∀ j : Fin (m + 1), Λ 0 j = T_chain j) ∧
      (∀ (i : Fin n) (j : Fin (m + 1)), (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin m), (Λ i j.succ).InterlacedBy (Λ i j.castSucc)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin (m + 1)), (Λ i j).card + (S_chain 0).card =
        (S_chain i).card + (T_chain j).card +
          ∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then A a b else 0)) := by rfl
@[simp, grind =] theorem isSkewGrowth_iff {n m : ℕ} (A : Fin n → Fin m → ℕ)
    (S_chain : Fin (n + 1) → YoungDiagram) (T_chain : Fin (m + 1) → YoungDiagram)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : IsSkewGrowth A S_chain T_chain Λ ↔
      ((∀ i : Fin (n + 1), Λ i 0 = S_chain i) ∧ (∀ j : Fin (m + 1), Λ 0 j = T_chain j) ∧
      (∀ (i : Fin n) (j : Fin (m + 1)), (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin m), (Λ i j.succ).InterlacedBy (Λ i j.castSucc)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin (m + 1)), (Λ i j).card + (S_chain 0).card =
        (S_chain i).card + (T_chain j).card +
          ∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then A a b else 0)) := Iff.rfl

/-- Growth associated with `A` (`Definition 2.6(1)`). -/
def IsGrowth {n m : ℕ} (A : Fin n → Fin m → ℕ)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : Prop :=
  IsSkewGrowth A (fun _ ↦ ⊥) (fun _ ↦ ⊥) Λ
theorem isGrowth_def {n m : ℕ} (A : Fin n → Fin m → ℕ)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) :
    IsGrowth A Λ = IsSkewGrowth A (fun _ ↦ ⊥) (fun _ ↦ ⊥) Λ := by rfl
theorem isGrowth_iff {n m : ℕ} (A : Fin n → Fin m → ℕ)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : IsGrowth A Λ ↔
      (∀ (i : Fin n) (j : Fin (m + 1)), (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin m), (Λ i j.succ).InterlacedBy (Λ i j.castSucc)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin (m + 1)), (Λ i j).card =
        ∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then A a b else 0) := by
  rw [isGrowth_def, isSkewGrowth_iff]
  refine ⟨fun ⟨_, _, h1, h2, h3⟩ ↦ ⟨h1, h2, fun i j ↦ by simpa [card_bot_yd] using h3 i j⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ eq_bot_of_card_zero (by simpa using h3 i 0),
      fun j ↦ eq_bot_of_card_zero (by simpa using h3 0 j), h1, h2,
      fun i j ↦ by simpa [card_bot_yd] using h3 i j⟩⟩

/-- Skew dual growth associated with `{0,1}`-matrix `B` and chains `(S_chain, T_chain)`. -/
def IsSkewDualGrowth {n m : ℕ} (B : Fin n → Fin m → ℕ)
    (S_chain : Fin (n + 1) → YoungDiagram) (T_chain : Fin (m + 1) → YoungDiagram)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : Prop :=
  (∀ i j, B i j ≤ 1) ∧
  (∀ i : Fin (n + 1), Λ i 0 = S_chain i) ∧ (∀ j : Fin (m + 1), Λ 0 j = T_chain j) ∧
  (∀ (i : Fin n) (j : Fin (m + 1)), (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
  (∀ (i : Fin (n + 1)) (j : Fin m), (Λ i j.succ).IsVerticalStrip (Λ i j.castSucc)) ∧
  (∀ (i : Fin (n + 1)) (j : Fin (m + 1)), (Λ i j).card + (S_chain 0).card =
    (S_chain i).card + (T_chain j).card +
      ∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then B a b else 0)

theorem isSkewDualGrowth_def {n m : ℕ} (B : Fin n → Fin m → ℕ)
    (S_chain : Fin (n + 1) → YoungDiagram) (T_chain : Fin (m + 1) → YoungDiagram)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : IsSkewDualGrowth B S_chain T_chain Λ =
      ((∀ i j, B i j ≤ 1) ∧
      (∀ i : Fin (n + 1), Λ i 0 = S_chain i) ∧ (∀ j : Fin (m + 1), Λ 0 j = T_chain j) ∧
      (∀ (i : Fin n) (j : Fin (m + 1)), (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin m), (Λ i j.succ).IsVerticalStrip (Λ i j.castSucc)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin (m + 1)), (Λ i j).card + (S_chain 0).card =
        (S_chain i).card + (T_chain j).card +
          ∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then B a b else 0)) := by rfl

@[simp, grind =] theorem isSkewDualGrowth_iff {n m : ℕ} (B : Fin n → Fin m → ℕ)
    (S_chain : Fin (n + 1) → YoungDiagram) (T_chain : Fin (m + 1) → YoungDiagram)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : IsSkewDualGrowth B S_chain T_chain Λ ↔
      ((∀ i j, B i j ≤ 1) ∧
      (∀ i : Fin (n + 1), Λ i 0 = S_chain i) ∧ (∀ j : Fin (m + 1), Λ 0 j = T_chain j) ∧
      (∀ (i : Fin n) (j : Fin (m + 1)), (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin m), (Λ i j.succ).IsVerticalStrip (Λ i j.castSucc)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin (m + 1)), (Λ i j).card + (S_chain 0).card =
        (S_chain i).card + (T_chain j).card +
          ∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then B a b else 0)) := Iff.rfl

/-- Dual growth associated with `{0,1}`-matrix `B` (`Definition 2.6(2)`). -/
def IsDualGrowth {n m : ℕ} (B : Fin n → Fin m → ℕ)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : Prop :=
  IsSkewDualGrowth B (fun _ ↦ ⊥) (fun _ ↦ ⊥) Λ

theorem isDualGrowth_def {n m : ℕ} (B : Fin n → Fin m → ℕ)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) :
    IsDualGrowth B Λ = IsSkewDualGrowth B (fun _ ↦ ⊥) (fun _ ↦ ⊥) Λ := by rfl

theorem isDualGrowth_iff {n m : ℕ} (B : Fin n → Fin m → ℕ)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : IsDualGrowth B Λ ↔
      (∀ i j, B i j ≤ 1) ∧
      (∀ (i : Fin n) (j : Fin (m + 1)), (Λ i.succ j).InterlacedBy (Λ i.castSucc j)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin m), (Λ i j.succ).IsVerticalStrip (Λ i j.castSucc)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin (m + 1)), (Λ i j).card =
        ∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then B a b else 0) := by
  rw [isDualGrowth_def, isSkewDualGrowth_iff]
  refine ⟨fun ⟨hB, _, _, h1, h2, h3⟩ ↦
      ⟨hB, h1, h2, fun i j ↦ by simpa [card_bot_yd] using h3 i j⟩,
    fun ⟨hB, h1, h2, h3⟩ ↦ ⟨hB, fun i ↦ eq_bot_of_card_zero (by simpa using h3 i 0),
      fun j ↦ eq_bot_of_card_zero (by simpa using h3 0 j), h1, h2,
      fun i j ↦ by simpa [card_bot_yd] using h3 i j⟩⟩

/-- Local growth square condition `(μ, rho, lam, ν, a)` under local growth rules `F`. -/
def IsLocalGrowthSquare (F : LocalGrowthRules) (μ rho lam ν : YoungDiagram) (a : ℕ) : Prop :=
  ∃ hμ : μ ∈ downSetUpTo lam rho ((lam ⊓ rho).card - μ.card + a),
    ν = (F.rule lam rho ((lam ⊓ rho).card - μ.card + a) ⟨μ, hμ⟩).1

theorem isLocalGrowthSquare_def (F : LocalGrowthRules) (μ rho lam ν : YoungDiagram) (a : ℕ) :
    IsLocalGrowthSquare F μ rho lam ν a =
      (∃ hμ : μ ∈ downSetUpTo lam rho ((lam ⊓ rho).card - μ.card + a),
        ν = (F.rule lam rho ((lam ⊓ rho).card - μ.card + a) ⟨μ, hμ⟩).1) := by rfl

/-- Local dual growth square condition `(μ, rho, lam, ν, b)` under `Fstar`. -/
def IsLocalDualGrowthSquare (Fstar : LocalDualGrowthRules) (μ rho lam ν : YoungDiagram)
    (b : ℕ) : Prop :=
  b ≤ 1 ∧ ∃ hμ : μ ∈ downDualSetPair lam rho ((lam ⊓ rho).card - μ.card + b),
    ν = (Fstar.rule lam rho ((lam ⊓ rho).card - μ.card + b) ⟨μ, hμ⟩).1

theorem isLocalDualGrowthSquare_def (Fstar : LocalDualGrowthRules) (μ rho lam ν : YoungDiagram)
    (b : ℕ) : IsLocalDualGrowthSquare Fstar μ rho lam ν b =
      (b ≤ 1 ∧ ∃ hμ : μ ∈ downDualSetPair lam rho ((lam ⊓ rho).card - μ.card + b),
        ν = (Fstar.rule lam rho ((lam ⊓ rho).card - μ.card + b) ⟨μ, hμ⟩).1) := by rfl

/-- `F`-growth diagram associated with `A` (`Definition 2.8`). -/
def IsGrowthDiagram {n m : ℕ} (F : LocalGrowthRules) (A : Fin n → Fin m → ℕ)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : Prop :=
  IsSkewGrowth A (fun i ↦ Λ i 0) (fun j ↦ Λ 0 j) Λ ∧
    ∀ (i : Fin n) (j : Fin m), IsLocalGrowthSquare F
      (Λ i.castSucc j.castSucc) (Λ i.castSucc j.succ)
      (Λ i.succ j.castSucc) (Λ i.succ j.succ) (A i j)

theorem isGrowthDiagram_def {n m : ℕ} (F : LocalGrowthRules) (A : Fin n → Fin m → ℕ)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : IsGrowthDiagram F A Λ =
      (IsSkewGrowth A (fun i ↦ Λ i 0) (fun j ↦ Λ 0 j) Λ ∧
        ∀ (i : Fin n) (j : Fin m), IsLocalGrowthSquare F
          (Λ i.castSucc j.castSucc) (Λ i.castSucc j.succ)
          (Λ i.succ j.castSucc) (Λ i.succ j.succ) (A i j)) := by rfl

/-- `Fstar`-dual growth diagram associated with `{0,1}`-matrix `B` (`Definition 2.8`). -/
def IsDualGrowthDiagram {n m : ℕ} (Fstar : LocalDualGrowthRules) (B : Fin n → Fin m → ℕ)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : Prop :=
  IsSkewDualGrowth B (fun i ↦ Λ i 0) (fun j ↦ Λ 0 j) Λ ∧
    ∀ (i : Fin n) (j : Fin m), IsLocalDualGrowthSquare Fstar
      (Λ i.castSucc j.castSucc) (Λ i.castSucc j.succ)
      (Λ i.succ j.castSucc) (Λ i.succ j.succ) (B i j)

theorem isDualGrowthDiagram_def {n m : ℕ} (Fstar : LocalDualGrowthRules) (B : Fin n → Fin m → ℕ)
    (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : IsDualGrowthDiagram Fstar B Λ =
      (IsSkewDualGrowth B (fun i ↦ Λ i 0) (fun j ↦ Λ 0 j) Λ ∧
        ∀ (i : Fin n) (j : Fin m), IsLocalDualGrowthSquare Fstar
          (Λ i.castSucc j.castSucc) (Λ i.castSucc j.succ)
          (Λ i.succ j.castSucc) (Λ i.succ j.succ) (B i j)) := by rfl

/-! ### Tableau Readers -/

/-- Read skew insertion tableau `P(Λ)` from the rightmost column of `Λ`. -/
def readP {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h : ∀ i : Fin n, (Λ i.succ (Fin.last m)).InterlacedBy (Λ i.castSucc (Fin.last m))) :
    TauCeti.BoundedSkewSSYT n (Λ 0 (Fin.last m)) (Λ (Fin.last n) (Fin.last m)) :=
  YoungDiagram.horizontalChainEquivBoundedSkewSSYT n _ _ ⟨fun i ↦ Λ i (Fin.last m), rfl, rfl, h⟩

/-- Read skew recording tableau `Q(Λ)` from the bottommost row of `Λ` in the primal case. -/
def readQ {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).InterlacedBy (Λ (Fin.last n) j.castSucc)) :
    TauCeti.BoundedSkewSSYT m (Λ (Fin.last n) 0) (Λ (Fin.last n) (Fin.last m)) :=
  YoungDiagram.horizontalChainEquivBoundedSkewSSYT m _ _ ⟨fun j ↦ Λ (Fin.last n) j, rfl, rfl, h⟩

/-- Read skew dual recording tableau `Q(Λ)` from the bottommost row of `Λ` in the dual case. -/
def readDualQ {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).IsVerticalStrip (Λ (Fin.last n) j.castSucc)) :
    YoungDiagram.BoundedSkewDualSSYT m (Λ (Fin.last n) 0) (Λ (Fin.last n) (Fin.last m)) :=
  YoungDiagram.verticalChainEquivBoundedSkewDualSSYT m _ _ ⟨fun j ↦ Λ (Fin.last n) j, rfl, rfl, h⟩

/-- Read straight insertion tableau `P(Λ)` when the top-right corner is `⊥`. -/
def readStraightP {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h0 : Λ 0 (Fin.last m) = ⊥)
    (h : ∀ i : Fin n, (Λ i.succ (Fin.last m)).InterlacedBy (Λ i.castSucc (Fin.last m))) :
    TauCeti.BoundedSSYT n (Λ (Fin.last n) (Fin.last m)) :=
  TauCeti.BoundedSkewSSYT.botEquiv n _ (YoungDiagram.horizontalChainEquivBoundedSkewSSYT n ⊥ _
    ⟨fun i ↦ Λ i (Fin.last m), h0, rfl, h⟩)

/-- Read straight recording tableau `Q(Λ)` when the bottom-left corner is `⊥`. -/
def readStraightQ {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h0 : Λ (Fin.last n) 0 = ⊥)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).InterlacedBy (Λ (Fin.last n) j.castSucc)) :
    TauCeti.BoundedSSYT m (Λ (Fin.last n) (Fin.last m)) :=
  TauCeti.BoundedSkewSSYT.botEquiv m _ (YoungDiagram.horizontalChainEquivBoundedSkewSSYT m ⊥ _
    ⟨fun j ↦ Λ (Fin.last n) j, h0, rfl, h⟩)

/-- Read straight dual recording tableau `Q(Λ)` when the bottom-left corner is `⊥`. -/
def readStraightDualQ {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h0 : Λ (Fin.last n) 0 = ⊥)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).IsVerticalStrip (Λ (Fin.last n) j.castSucc)) :
    YoungDiagram.BoundedDualSSYT m (Λ (Fin.last n) (Fin.last m)) :=
  YoungDiagram.BoundedSkewDualSSYT.botEquiv m _
    (YoungDiagram.verticalChainEquivBoundedSkewDualSSYT m ⊥ _
      ⟨fun j ↦ Λ (Fin.last n) j, h0, rfl, h⟩)

theorem readP_apply {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h : ∀ i : Fin n, (Λ i.succ (Fin.last m)).InterlacedBy (Λ i.castSucc (Fin.last m)))
    (r c : ℕ) : (readP Λ h).1 r c =
      if (r, c) ∈ (Λ (Fin.last n) (Fin.last m)).cells \ (Λ 0 (Fin.last m)).cells then
        (Finset.univ.filter fun k : Fin n ↦ (r, c) ∉ Λ k.succ (Fin.last m)).card else 0 := by
  rw [readP, YoungDiagram.horizontalChainEquivBoundedSkewSSYT_apply]

theorem readQ_apply {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).InterlacedBy (Λ (Fin.last n) j.castSucc))
    (r c : ℕ) : (readQ Λ h).1 r c =
      if (r, c) ∈ (Λ (Fin.last n) (Fin.last m)).cells \ (Λ (Fin.last n) 0).cells then
        (Finset.univ.filter fun k : Fin m ↦ (r, c) ∉ Λ (Fin.last n) k.succ).card else 0 := by
  rw [readQ, YoungDiagram.horizontalChainEquivBoundedSkewSSYT_apply]

theorem readDualQ_apply {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).IsVerticalStrip (Λ (Fin.last n) j.castSucc))
    (r c : ℕ) : (readDualQ Λ h).1 r c =
      if (r, c) ∈ (Λ (Fin.last n) (Fin.last m)).cells \ (Λ (Fin.last n) 0).cells then
        (Finset.univ.filter fun k : Fin m ↦ (r, c) ∉ Λ (Fin.last n) k.succ).card else 0 := by
  rw [readDualQ, YoungDiagram.verticalChainEquivBoundedSkewDualSSYT_apply]

theorem readStraightP_apply {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h0 : Λ 0 (Fin.last m) = ⊥)
    (h : ∀ i : Fin n, (Λ i.succ (Fin.last m)).InterlacedBy (Λ i.castSucc (Fin.last m)))
    (r c : ℕ) : (readStraightP Λ h0 h).1 r c =
      if (r, c) ∈ Λ (Fin.last n) (Fin.last m) then
        (Finset.univ.filter fun k : Fin n ↦ (r, c) ∉ Λ k.succ (Fin.last m)).card else 0 := by
  rw [readStraightP, TauCeti.BoundedSkewSSYT.botEquiv_apply,
    YoungDiagram.horizontalChainEquivBoundedSkewSSYT_apply]; simp [YoungDiagram.mem_cells]

theorem readStraightQ_apply {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h0 : Λ (Fin.last n) 0 = ⊥)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).InterlacedBy (Λ (Fin.last n) j.castSucc))
    (r c : ℕ) : (readStraightQ Λ h0 h).1 r c =
      if (r, c) ∈ Λ (Fin.last n) (Fin.last m) then
        (Finset.univ.filter fun k : Fin m ↦ (r, c) ∉ Λ (Fin.last n) k.succ).card else 0 := by
  rw [readStraightQ, TauCeti.BoundedSkewSSYT.botEquiv_apply,
    YoungDiagram.horizontalChainEquivBoundedSkewSSYT_apply]; simp [YoungDiagram.mem_cells]

theorem readStraightDualQ_apply {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h0 : Λ (Fin.last n) 0 = ⊥)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).IsVerticalStrip (Λ (Fin.last n) j.castSucc))
    (r c : ℕ) : (readStraightDualQ Λ h0 h).1 r c =
      if (r, c) ∈ Λ (Fin.last n) (Fin.last m) then
        (Finset.univ.filter fun k : Fin m ↦ (r, c) ∉ Λ (Fin.last n) k.succ).card else 0 := by
  rw [readStraightDualQ, YoungDiagram.BoundedSkewDualSSYT.botEquiv_apply,
    YoungDiagram.verticalChainEquivBoundedSkewDualSSYT_apply]; simp [YoungDiagram.mem_cells]

theorem weight_readP {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h : ∀ i : Fin n, (Λ i.succ (Fin.last m)).InterlacedBy (Λ i.castSucc (Fin.last m)))
    (i : Fin n) :
    (readP Λ h).weight i = (Λ i.succ (Fin.last m)).card - (Λ i.castSucc (Fin.last m)).card :=
  YoungDiagram.weight_horizontalChainEquivBoundedSkewSSYT _ i

theorem weight_readQ {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).InterlacedBy (Λ (Fin.last n) j.castSucc))
    (j : Fin m) :
    (readQ Λ h).weight j = (Λ (Fin.last n) j.succ).card - (Λ (Fin.last n) j.castSucc).card :=
  YoungDiagram.weight_horizontalChainEquivBoundedSkewSSYT _ j

theorem weight_readDualQ {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).IsVerticalStrip (Λ (Fin.last n) j.castSucc))
    (j : Fin m) : (readDualQ Λ h).weight j =
      (Λ (Fin.last n) j.succ).card - (Λ (Fin.last n) j.castSucc).card :=
  YoungDiagram.weight_verticalChainEquivBoundedSkewDualSSYT _ j

theorem weight_readStraightP {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h0 : Λ 0 (Fin.last m) = ⊥)
    (h : ∀ i : Fin n, (Λ i.succ (Fin.last m)).InterlacedBy (Λ i.castSucc (Fin.last m)))
    (i : Fin n) : (readStraightP Λ h0 h).weight i =
      (Λ i.succ (Fin.last m)).card - (Λ i.castSucc (Fin.last m)).card := by
  rw [readStraightP, TauCeti.BoundedSkewSSYT.weight_botEquiv,
    YoungDiagram.weight_horizontalChainEquivBoundedSkewSSYT]

theorem weight_readStraightQ {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h0 : Λ (Fin.last n) 0 = ⊥)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).InterlacedBy (Λ (Fin.last n) j.castSucc))
    (j : Fin m) : (readStraightQ Λ h0 h).weight j =
      (Λ (Fin.last n) j.succ).card - (Λ (Fin.last n) j.castSucc).card := by
  rw [readStraightQ, TauCeti.BoundedSkewSSYT.weight_botEquiv,
    YoungDiagram.weight_horizontalChainEquivBoundedSkewSSYT]

theorem weight_readStraightDualQ {n m : ℕ} (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram)
    (h0 : Λ (Fin.last n) 0 = ⊥)
    (h : ∀ j : Fin m, (Λ (Fin.last n) j.succ).IsVerticalStrip (Λ (Fin.last n) j.castSucc))
    (j : Fin m) : (readStraightDualQ Λ h0 h).weight j =
      (Λ (Fin.last n) j.succ).card - (Λ (Fin.last n) j.castSucc).card := by
  rw [readStraightDualQ, YoungDiagram.BoundedSkewDualSSYT.weight_botEquiv,
    YoungDiagram.weight_verticalChainEquivBoundedSkewDualSSYT]

/-! ### Unified Grid Fill, Backward Reconstruction, and Chain Equivalences -/

private structure GridRule (validA : ℕ → Prop) where
  V : Set (YoungDiagram × YoungDiagram)
  H : Set (YoungDiagram × YoungDiagram)
  D : YoungDiagram → YoungDiagram → ℕ → Finset YoungDiagram
  U : YoungDiagram → YoungDiagram → ℕ → Finset YoungDiagram
  rule : ∀ lam rho k, {μ // μ ∈ D lam rho k} ≃ {ν // ν ∈ U lam rho k}
  V_le : ∀ {a b}, (a, b) ∈ V → b ≤ a
  H_le : ∀ {a b}, (a, b) ∈ H → b ≤ a
  mem_D : ∀ {lam rho μ k},
    μ ∈ D lam rho k ↔
      (lam, μ) ∈ V ∧ (rho, μ) ∈ H ∧ ∃ a, validA a ∧ μ.card + k = (lam ⊓ rho).card + a
  mk_D : ∀ {lam rho μ a},
    (lam, μ) ∈ V → (rho, μ) ∈ H → validA a → μ ∈ D lam rho ((lam ⊓ rho).card - μ.card + a)
  mem_U : ∀ {lam rho ν k},
    ν ∈ U lam rho k ↔ (ν, lam) ∈ H ∧ (ν, rho) ∈ V ∧ ν.card = (lam ⊔ rho).card + k

section GridEngine

private abbrev GridRule.VRel {validA : ℕ → Prop} (G : GridRule validA)
    (a b : YoungDiagram) : Prop := (a, b) ∈ G.V

private abbrev GridRule.HRel {validA : ℕ → Prop} (G : GridRule validA)
    (a b : YoungDiagram) : Prop := (a, b) ∈ G.H

private abbrev GridRule.VChain {validA : ℕ → Prop} (G : GridRule validA)
    (n : ℕ) (inner outer : YoungDiagram) : Type :=
  {c : Fin (n + 1) → YoungDiagram //
    c 0 = inner ∧ c (Fin.last n) = outer ∧ ∀ i : Fin n, G.VRel (c i.succ) (c i.castSucc)}

private abbrev GridRule.HChain {validA : ℕ → Prop} (G : GridRule validA)
    (m : ℕ) (inner outer : YoungDiagram) : Type :=
  {c : Fin (m + 1) → YoungDiagram //
    c 0 = inner ∧ c (Fin.last m) = outer ∧ ∀ j : Fin m, G.HRel (c j.succ) (c j.castSucc)}

private def GridRule.IsSq {validA : ℕ → Prop} (G : GridRule validA)
    (μ rho lam ν : YoungDiagram) (a : ℕ) : Prop :=
  validA a ∧ ∃ hμ : μ ∈ G.D lam rho ((lam ⊓ rho).card - μ.card + a),
    ν = (G.rule lam rho ((lam ⊓ rho).card - μ.card + a) ⟨μ, hμ⟩).1

private def GridRule.IsGrid {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    (A : Fin n → Fin m → ℕ) (Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram) : Prop :=
  (∀ i j, validA (A i j)) ∧ (∀ i : Fin n, G.VRel (Λ i.succ 0) (Λ i.castSucc 0)) ∧
  (∀ j : Fin m, G.HRel (Λ 0 j.succ) (Λ 0 j.castSucc)) ∧
  ∀ (i : Fin n) (j : Fin m), G.IsSq (Λ i.castSucc j.castSucc) (Λ i.castSucc j.succ)
    (Λ i.succ j.castSucc) (Λ i.succ j.succ) (A i j)

private theorem GridRule.isSq_edges {validA : ℕ → Prop} (G : GridRule validA)
    {μ rho lam ν : YoungDiagram} {a : ℕ} (h : G.IsSq μ rho lam ν a) :
    validA a ∧ G.VRel lam μ ∧ G.HRel rho μ ∧ G.HRel ν lam ∧ G.VRel ν rho ∧
      ν.card + μ.card = lam.card + rho.card + a := by
  rcases h with ⟨ha, hμ, rfl⟩; obtain ⟨hV, hH, _⟩ := G.mem_D.mp hμ
  obtain ⟨hH', hV', _⟩ := G.mem_U.mp (G.rule lam rho _ ⟨μ, hμ⟩).2
  have hinf := card_mono_yd (le_inf (G.V_le hV) (G.H_le hH))
  have hci := card_sup_add_card_inf lam rho; exact ⟨ha, hV, hH, hH', hV', by omega⟩

private theorem GridRule.isSq_symm {validA : ℕ → Prop} (G : GridRule validA)
    {μ rho lam ν : YoungDiagram} {a : ℕ} (h : G.IsSq μ rho lam ν a) :
    ∃ hν : ν ∈ G.U lam rho (ν.card - (lam ⊔ rho).card),
      μ = ((G.rule lam rho (ν.card - (lam ⊔ rho).card)).symm ⟨ν, hν⟩).1 ∧
        a = ν.card + μ.card - lam.card - rho.card := by
  rcases h with ⟨ha, hμ, rfl⟩; set k := (lam ⊓ rho).card - μ.card + a
  set res := G.rule lam rho k ⟨μ, hμ⟩; obtain ⟨hV, hH, _⟩ := G.mem_D.mp hμ
  obtain ⟨hH', hV', _⟩ := G.mem_U.mp res.2
  have hinf := card_mono_yd (le_inf (G.V_le hV) (G.H_le hH))
  have hsup := card_mono_yd (sup_le (G.H_le hH') (G.V_le hV'))
  have hk : res.1.card - (lam ⊔ rho).card = k := by omega
  have hν : res.1 ∈ G.U lam rho (res.1.card - (lam ⊔ rho).card) := G.mem_U.mpr ⟨hH', hV', by omega⟩
  have h2 : ∀ k' (_ : k' = k) (hν' : res.1 ∈ G.U lam rho k'),
      ((G.rule lam rho k').symm ⟨res.1, hν'⟩).1 = μ := by
    rintro _ rfl hν'; exact congrArg Subtype.val ((G.rule lam rho k).symm_apply_apply ⟨μ, hμ⟩)
  have hci := card_sup_add_card_inf lam rho; exact ⟨hν, (h2 _ hk hν).symm, by omega⟩

private theorem GridRule.isGrid_V {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {A : Fin n → Fin m → ℕ} {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram} (h : G.IsGrid A Λ)
    (i : Fin n) (j : Fin (m + 1)) : G.VRel (Λ i.succ j) (Λ i.castSucc j) :=
  Fin.cases (h.2.1 i) (fun j' ↦ (G.isSq_edges (h.2.2.2 i j')).2.2.2.2.1) j

private theorem GridRule.isGrid_H {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {A : Fin n → Fin m → ℕ} {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram} (h : G.IsGrid A Λ)
    (i : Fin (n + 1)) (j : Fin m) : G.HRel (Λ i j.succ) (Λ i j.castSucc) :=
  Fin.cases (h.2.2.1 j) (fun i' ↦ (G.isSq_edges (h.2.2.2 i' j)).2.2.2.1) i

private theorem GridRule.isGrid_card {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {A : Fin n → Fin m → ℕ} {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram} (h : G.IsGrid A Λ)
    (i : Fin (n + 1)) (j : Fin (m + 1)) : (Λ i j).card + (Λ 0 0).card =
      (Λ i 0).card + (Λ 0 j).card +
        ∑ a : Fin n, ∑ b : Fin m, if a.1 < i.1 ∧ b.1 < j.1 then A a b else 0 :=
  grid_card_eq_sum A Λ (fun i' j' ↦ (G.isSq_edges (h.2.2.2 i' j')).2.2.2.2.2) i j

private def GridRule.fillRow {validA : ℕ → Prop} (G : GridRule validA) {m : ℕ}
    (row : Fin (m + 1) → YoungDiagram) (hrow : ∀ j : Fin m, G.HRel (row j.succ) (row j.castSucc))
    (a : Fin m → ℕ) (ha : ∀ j, validA (a j)) (lam0 : YoungDiagram) (hlam0 : G.VRel lam0 (row 0)) :
    (j : ℕ) → (hj : j ≤ m) → {ν : YoungDiagram // G.VRel ν (row ⟨j, Nat.lt_succ_of_le hj⟩)}
  | 0, _ => ⟨lam0, hlam0⟩
  | j + 1, hj =>
    let prev := G.fillRow row hrow a ha lam0 hlam0 j (Nat.le_of_succ_le hj)
    let jF : Fin m := ⟨j, hj⟩
    let k := (prev.1 ⊓ row jF.succ).card - (row jF.castSucc).card + a jF
    let hμ := G.mk_D prev.2 (hrow jF) (ha jF)
    ⟨(G.rule prev.1 (row jF.succ) k ⟨row jF.castSucc, hμ⟩).1,
      (G.mem_U.mp (G.rule prev.1 (row jF.succ) k ⟨row jF.castSucc, hμ⟩).2).2.1⟩

private theorem GridRule.fillRow_spec {validA : ℕ → Prop} (G : GridRule validA) {m : ℕ}
    (row : Fin (m + 1) → YoungDiagram) (hrow : ∀ j : Fin m, G.HRel (row j.succ) (row j.castSucc))
    (a : Fin m → ℕ) (ha : ∀ j, validA (a j)) (lam0 : YoungDiagram) (hlam0 : G.VRel lam0 (row 0))
    (j : Fin m) :
    let ν0 := (G.fillRow row hrow a ha lam0 hlam0 j.1 (Nat.le_of_lt j.2)).1
    let ν1 := (G.fillRow row hrow a ha lam0 hlam0 (j.1 + 1) j.2).1
    G.HRel ν1 ν0 ∧ G.IsSq (row j.castSucc) (row j.succ) ν0 ν1 (a j) := by
  dsimp only [GridRule.fillRow]; set prev := G.fillRow row hrow a ha lam0 hlam0 j.1 _
  set hμ := G.mk_D prev.2 (hrow j) (ha j)
  exact ⟨(G.mem_U.mp (G.rule prev.1 (row j.succ) _ ⟨row j.castSucc, hμ⟩).2).1, ha j, hμ, rfl⟩
private def GridRule.fillGridRows {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {μ0 lam0 ρ0 : YoungDiagram} (S_chain : G.VChain n μ0 lam0) (T_chain : G.HChain m μ0 ρ0)
    (A : Fin n → Fin m → ℕ) (hA : ∀ i j, validA (A i j)) :
    (i : ℕ) → (hi : i ≤ n) → { row : Fin (m + 1) → YoungDiagram //
      (∀ j : Fin m, G.HRel (row j.succ) (row j.castSucc)) ∧
      row 0 = S_chain.1 ⟨i, Nat.lt_succ_of_le hi⟩ }
  | 0, _ => ⟨T_chain.1, T_chain.2.2.2, T_chain.2.1.trans S_chain.2.1.symm⟩
  | i + 1, hi =>
    let prev := G.fillGridRows S_chain T_chain A hA i (Nat.le_of_succ_le hi)
    let iF : Fin n := ⟨i, hi⟩
    let hlam0 : G.VRel (S_chain.1 iF.succ) (prev.1 0) := by
      rw [prev.2.2]; exact S_chain.2.2.2 iF
    ⟨fun j ↦ (G.fillRow prev.1 prev.2.1 (A iF) (hA iF) (S_chain.1 iF.succ) hlam0
        j.1 (Nat.le_of_lt_succ j.2)).1,
      fun j ↦ (G.fillRow_spec prev.1 prev.2.1 (A iF) (hA iF) (S_chain.1 iF.succ) hlam0 j).1,
      rfl⟩

private def GridRule.fillGrid {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {μ0 lam0 ρ0 : YoungDiagram} (S_chain : G.VChain n μ0 lam0) (T_chain : G.HChain m μ0 ρ0)
    (A : Fin n → Fin m → ℕ) (hA : ∀ i j, validA (A i j)) :
    Fin (n + 1) → Fin (m + 1) → YoungDiagram :=
  fun i j ↦ (G.fillGridRows S_chain T_chain A hA i.1 (Nat.le_of_lt_succ i.2)).1 j

private theorem GridRule.fillGrid_spec {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {μ0 lam0 ρ0 : YoungDiagram} (S_chain : G.VChain n μ0 lam0) (T_chain : G.HChain m μ0 ρ0)
    (A : Fin n → Fin m → ℕ) (hA : ∀ i j, validA (A i j)) :
    let Λ := G.fillGrid S_chain T_chain A hA
    G.IsGrid A Λ ∧ (∀ i : Fin (n + 1), Λ i 0 = S_chain.1 i) ∧
      (∀ j : Fin (m + 1), Λ 0 j = T_chain.1 j) := by
  intro Λ
  have hleft : ∀ i : Fin (n + 1), Λ i 0 = S_chain.1 i := fun i ↦
    (G.fillGridRows S_chain T_chain A hA i.1 (Nat.le_of_lt_succ i.2)).2.2
  refine ⟨⟨hA, fun i ↦ ?_, T_chain.2.2.2, fun i j ↦ ?_⟩, hleft, fun _ ↦ rfl⟩
  · rw [hleft i.succ, hleft i.castSucc]; exact S_chain.2.2.2 i
  · exact (G.fillRow_spec _ _ (A i) (hA i) (S_chain.1 i.succ) _ j).2

private def GridRule.unfillStep {validA : ℕ → Prop} (G : GridRule validA)
    {lam rho ν : YoungDiagram} (hH : G.HRel ν lam) (hV : G.VRel ν rho) :
    { p : YoungDiagram × ℕ // G.VRel lam p.1 ∧ G.IsSq p.1 rho lam ν p.2 } :=
  let k := ν.card - (lam ⊔ rho).card
  have hsup : lam ⊔ rho ≤ ν := sup_le (G.H_le hH) (G.V_le hV)
  have hν : ν ∈ G.U lam rho k := G.mem_U.mpr ⟨hH, hV, by have := card_mono_yd hsup; omega⟩
  let res := (G.rule lam rho k).symm ⟨ν, hν⟩
  have hD := G.mem_D.mp res.2
  let a := ν.card + res.1.card - lam.card - rho.card
  have hinf := card_mono_yd (le_inf (G.V_le hD.1) (G.H_le hD.2.1))
  have hci := card_sup_add_card_inf lam rho
  have ha : validA a := by
    rcases hD.2.2 with ⟨a', ha', heq⟩
    exact (show a = a' by have := card_mono_yd hsup; omega) ▸ ha'
  have hk : (lam ⊓ rho).card - res.1.card + a = k := by
    have := card_mono_yd hsup; omega
  have hμ : res.1 ∈ G.D lam rho ((lam ⊓ rho).card - res.1.card + a) := by rw [hk]; exact res.2
  have hrule : (G.rule lam rho ((lam ⊓ rho).card - res.1.card + a) ⟨res.1, hμ⟩).1 = ν := by
    have hsub : ∀ k' (_ : k' = k) (hμ' : res.1 ∈ G.D lam rho k'),
        (G.rule lam rho k' ⟨res.1, hμ'⟩).1 = ν := by
      rintro _ rfl hμ'; exact congrArg Subtype.val ((G.rule lam rho k).apply_symm_apply ⟨ν, hν⟩)
    exact hsub _ hk hμ
  ⟨(res.1, a), hD.1, ha, hμ, hrule.symm⟩

private theorem GridRule.unfillStep_congr {validA : ℕ → Prop} (G : GridRule validA)
    {lam₁ lam₂ rho₁ rho₂ ν₁ ν₂ : YoungDiagram} (hl : lam₁ = lam₂) (hr : rho₁ = rho₂)
    (hν : ν₁ = ν₂) (hH₁ : G.HRel ν₁ lam₁) (hV₁ : G.VRel ν₁ rho₁)
    (hH₂ : G.HRel ν₂ lam₂) (hV₂ : G.VRel ν₂ rho₂) :
    (G.unfillStep hH₁ hV₁).1 = (G.unfillStep hH₂ hV₂).1 := by subst hl; subst hr; subst hν; rfl

private def GridRule.unfillRowAt {validA : ℕ → Prop} (G : GridRule validA) {m : ℕ}
    (row : Fin (m + 1) → YoungDiagram) (hrow : ∀ j : Fin m, G.HRel (row j.succ) (row j.castSucc))
    (νm : YoungDiagram) (hνm : G.VRel (row (Fin.last m)) νm) :
    (d : ℕ) → (hd : d ≤ m) → { μ : YoungDiagram // G.VRel (row ⟨m - d, by omega⟩) μ }
  | 0, _ => ⟨νm, hνm⟩
  | d + 1, hd =>
    let prev := G.unfillRowAt row hrow νm hνm d (Nat.le_of_succ_le hd)
    let j : Fin m := ⟨m - (d + 1), by omega⟩
    have hj : j.succ = ⟨m - d, by omega⟩ := Fin.ext (by simp [j]; omega)
    let step := G.unfillStep (hrow j) (by rw [hj]; exact prev.2)
    have hjc : (⟨m - (d + 1), by omega⟩ : Fin (m + 1)) = j.castSucc := Fin.ext rfl
    ⟨step.1.1, by rw [hjc]; exact step.2.1⟩

private theorem GridRule.unfillRowAt_congr {validA : ℕ → Prop} (G : GridRule validA) {m : ℕ}
    (row : Fin (m + 1) → YoungDiagram) (hrow : ∀ j : Fin m, G.HRel (row j.succ) (row j.castSucc))
    (νm : YoungDiagram) (hνm : G.VRel (row (Fin.last m)) νm) {d₁ d₂ : ℕ}
    (hd : d₁ = d₂) (h₁ : d₁ ≤ m) (h₂ : d₂ ≤ m) :
    (G.unfillRowAt row hrow νm hνm d₁ h₁).1 = (G.unfillRowAt row hrow νm hνm d₂ h₂).1 := by
  subst hd; rfl

private def GridRule.unfillRow {validA : ℕ → Prop} (G : GridRule validA) {m : ℕ}
    (row : Fin (m + 1) → YoungDiagram) (hrow : ∀ j : Fin m, G.HRel (row j.succ) (row j.castSucc))
    (νm : YoungDiagram) (hνm : G.VRel (row (Fin.last m)) νm) :
    (Fin (m + 1) → YoungDiagram) × (Fin m → ℕ) :=
  (fun j ↦ (G.unfillRowAt row hrow νm hνm (m - j.1) (Nat.sub_le m j.1)).1,
   fun j ↦
     let prev := G.unfillRowAt row hrow νm hνm (m - j.succ.1) (Nat.sub_le m j.succ.1)
     have hj : j.succ = ⟨m - (m - j.succ.1), by
         have := j.isLt; simp only [Fin.val_succ]; omega⟩ :=
       Fin.ext (by have := j.isLt; simp only [Fin.val_succ]; omega)
     (G.unfillStep (hrow j) (by rw [hj]; exact prev.2)).1.2)

private theorem GridRule.unfillRow_spec {validA : ℕ → Prop} (G : GridRule validA) {m : ℕ}
    (row : Fin (m + 1) → YoungDiagram) (hrow : ∀ j : Fin m, G.HRel (row j.succ) (row j.castSucc))
    (νm : YoungDiagram) (hνm : G.VRel (row (Fin.last m)) νm) :
    let res := G.unfillRow row hrow νm hνm
    res.1 (Fin.last m) = νm ∧ (∀ j : Fin (m + 1), G.VRel (row j) (res.1 j)) ∧
      ∀ j : Fin m, G.IsSq (res.1 j.castSucc) (res.1 j.succ) (row j.castSucc) (row j.succ)
        (res.2 j) := by
  dsimp only [GridRule.unfillRow]; refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · exact (G.unfillRowAt_congr row hrow νm hνm (by simp) _ (Nat.zero_le m)).trans rfl
  · have hjm : j.1 ≤ m := Nat.le_of_lt_succ j.isLt
    have hrow_eq : row ⟨m - (m - j.1), by omega⟩ = row j :=
      congrArg row (Fin.ext (by dsimp; omega))
    exact Eq.mp (congrArg (fun r ↦ G.VRel r _) hrow_eq)
      (G.unfillRowAt row hrow νm hνm (m - j.1) (Nat.sub_le m j.1)).2
  · have hjm : j.1 < m := j.isLt
    have hd : m - j.castSucc.1 = (m - j.succ.1) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have htop : (G.unfillRowAt row hrow νm hνm (m - j.castSucc.1)
          (Nat.sub_le m j.castSucc.1)).1 =
        (G.unfillRowAt row hrow νm hνm ((m - j.succ.1) + 1)
          (by simp only [Fin.val_succ]; omega)).1 :=
      G.unfillRowAt_congr row hrow νm hνm hd (Nat.sub_le m j.castSucc.1) _
    dsimp only [GridRule.unfillRowAt] at htop; set d := m - j.succ.1
    set prev := G.unfillRowAt row hrow νm hνm d (Nat.sub_le m j.succ.1)
    let j' : Fin m := ⟨m - (d + 1), by simp only [d, Fin.val_succ]; omega⟩
    have hj' : j' = j := Fin.ext (by simp only [j', d, Fin.val_succ]; omega)
    have hj_succ : j.succ = ⟨m - d, by simp only [d, Fin.val_succ]; omega⟩ :=
      Fin.ext (by simp only [d, Fin.val_succ]; omega)
    have hj'_succ : j'.succ = ⟨m - d, by simp only [d, Fin.val_succ]; omega⟩ :=
      Fin.ext (by simp only [j', d, Fin.val_succ]; omega)
    have hVj' : G.VRel (row j'.succ) prev.1 :=
      Eq.mp (congrArg (fun r ↦ G.VRel r prev.1) (congrArg row hj'_succ.symm)) prev.2
    have hVj : G.VRel (row j.succ) prev.1 :=
      Eq.mp (congrArg (fun r ↦ G.VRel r prev.1) (congrArg row hj_succ.symm)) prev.2
    have hstep := G.unfillStep_congr (congrArg (fun x : Fin m ↦ row x.castSucc) hj') rfl
      (congrArg (fun x : Fin m ↦ row x.succ) hj') (hrow j') hVj' (hrow j) hVj
    have heq1 : (G.unfillRowAt row hrow νm hνm (m - j.castSucc.1)
          (Nat.sub_le m j.castSucc.1)).1 = (G.unfillStep (hrow j) hVj).1.1 :=
      htop.trans (congrArg Prod.fst hstep)
    rw [heq1]; exact (G.unfillStep (hrow j) hVj).2.2

private def GridRule.unfillGridRows {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {lam0 ρ0 ν : YoungDiagram} (P_chain : G.VChain n ρ0 ν) (Q_chain : G.HChain m lam0 ν) :
    (d : ℕ) → (hd : d ≤ n) → { row : Fin (m + 1) → YoungDiagram //
      (∀ j : Fin m, G.HRel (row j.succ) (row j.castSucc)) ∧
      row (Fin.last m) = P_chain.1 ⟨n - d, by omega⟩ }
  | 0, _ => ⟨Q_chain.1, Q_chain.2.2.2, Q_chain.2.2.1.trans P_chain.2.2.1.symm⟩
  | d + 1, hd =>
    let prev := G.unfillGridRows P_chain Q_chain d (Nat.le_of_succ_le hd)
    let i : Fin n := ⟨n - (d + 1), by omega⟩
    have hi : i.succ = ⟨n - d, by omega⟩ := Fin.ext (by simp [i]; omega)
    have hVi : G.VRel (prev.1 (Fin.last m)) (P_chain.1 i.castSucc) := by
      rw [prev.2.2, ← hi]; exact P_chain.2.2.2 i
    let ur := G.unfillRow prev.1 prev.2.1 (P_chain.1 i.castSucc) hVi
    ⟨ur.1, fun j ↦ (G.isSq_edges ((G.unfillRow_spec prev.1 prev.2.1 _ hVi).2.2 j)).2.2.1,
      (G.unfillRow_spec prev.1 prev.2.1 _ hVi).1⟩

private theorem GridRule.unfillGridRows_congr {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {lam0 ρ0 ν : YoungDiagram} (P_chain : G.VChain n ρ0 ν) (Q_chain : G.HChain m lam0 ν)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : d₁ ≤ n) (h₂ : d₂ ≤ n) :
    (G.unfillGridRows P_chain Q_chain d₁ h₁).1 = (G.unfillGridRows P_chain Q_chain d₂ h₂).1 := by
  subst hd; rfl

private theorem GridRule.unfillRow_congr {validA : ℕ → Prop} (G : GridRule validA) {m : ℕ}
    {row₁ row₂ : Fin (m + 1) → YoungDiagram} (hr : row₁ = row₂)
    (hrow₁ : ∀ j : Fin m, G.HRel (row₁ j.succ) (row₁ j.castSucc))
    (hrow₂ : ∀ j : Fin m, G.HRel (row₂ j.succ) (row₂ j.castSucc))
    {ν₁ ν₂ : YoungDiagram} (hν : ν₁ = ν₂)
    (hν₁ : G.VRel (row₁ (Fin.last m)) ν₁) (hν₂ : G.VRel (row₂ (Fin.last m)) ν₂) :
    G.unfillRow row₁ hrow₁ ν₁ hν₁ = G.unfillRow row₂ hrow₂ ν₂ hν₂ := by subst hr; subst hν; rfl

private def GridRule.unfillGrid {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {lam0 ρ0 ν : YoungDiagram} (P_chain : G.VChain n ρ0 ν) (Q_chain : G.HChain m lam0 ν) :
    (Fin n → Fin m → ℕ) × (Fin (n + 1) → Fin (m + 1) → YoungDiagram) :=
  (fun i ↦
     let prev := G.unfillGridRows P_chain Q_chain (n - i.succ.1) (Nat.sub_le n i.succ.1)
     have hi : i.succ = ⟨n - (n - i.succ.1), by
         have := i.isLt; simp only [Fin.val_succ]; omega⟩ :=
       Fin.ext (by have := i.isLt; simp only [Fin.val_succ]; omega)
     have hVi : G.VRel (prev.1 (Fin.last m)) (P_chain.1 i.castSucc) := by
       rw [prev.2.2, ← hi]; exact P_chain.2.2.2 i
     (G.unfillRow prev.1 prev.2.1 (P_chain.1 i.castSucc) hVi).2,
   fun i j ↦ (G.unfillGridRows P_chain Q_chain (n - i.1) (Nat.sub_le n i.1)).1 j)

private theorem GridRule.unfillGrid_spec {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {lam0 ρ0 ν : YoungDiagram} (P_chain : G.VChain n ρ0 ν) (Q_chain : G.HChain m lam0 ν) :
    let res := G.unfillGrid P_chain Q_chain
    G.IsGrid res.1 res.2 ∧ (∀ i : Fin (n + 1), res.2 i (Fin.last m) = P_chain.1 i) ∧
      (∀ j : Fin (m + 1), res.2 (Fin.last n) j = Q_chain.1 j) := by
  intro res
  have hright : ∀ i : Fin (n + 1), res.2 i (Fin.last m) = P_chain.1 i := fun i ↦ by
    have hin : i.1 ≤ n := Nat.le_of_lt_succ i.isLt
    change (G.unfillGridRows P_chain Q_chain (n - i.1) (Nat.sub_le n i.1)).1 (Fin.last m) =
      P_chain.1 i
    rw [(G.unfillGridRows P_chain Q_chain (n - i.1) (Nat.sub_le n i.1)).2.2]
    exact congrArg P_chain.1 (Fin.ext (by dsimp; omega))
  have hrow_step : ∀ i : Fin n,
      let prev := G.unfillGridRows P_chain Q_chain (n - i.succ.1) (Nat.sub_le n i.succ.1)
      have hi : i.succ = ⟨n - (n - i.succ.1), by
          have := i.isLt; simp only [Fin.val_succ]; omega⟩ :=
        Fin.ext (by have := i.isLt; simp only [Fin.val_succ]; omega)
      have hVi : G.VRel (prev.1 (Fin.last m)) (P_chain.1 i.castSucc) := by
        rw [prev.2.2, ← hi]; exact P_chain.2.2.2 i
      (res.2 i.castSucc = (G.unfillRow prev.1 prev.2.1 (P_chain.1 i.castSucc) hVi).1) ∧
      (res.2 i.succ = prev.1) ∧
      (res.1 i = (G.unfillRow prev.1 prev.2.1 (P_chain.1 i.castSucc) hVi).2) := by
    intro i; have hin : i.1 < n := i.isLt
    have hd : n - i.castSucc.1 = (n - i.succ.1) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have hrow := G.unfillGridRows_congr P_chain Q_chain hd (Nat.sub_le n i.castSucc.1)
      (by simp only [Fin.val_succ]; omega)
    dsimp only [GridRule.unfillGridRows] at hrow; set d := n - i.succ.1
    set prev := G.unfillGridRows P_chain Q_chain d (Nat.sub_le n i.succ.1)
    let i' : Fin n := ⟨n - (d + 1), by simp only [d, Fin.val_succ]; omega⟩
    have hi' : i' = i := Fin.ext (by simp only [i', d, Fin.val_succ]; omega)
    have hVi' : G.VRel (prev.1 (Fin.last m)) (P_chain.1 i'.castSucc) := by
      have hi's : i'.succ = ⟨n - d, by simp only [d, Fin.val_succ]; omega⟩ :=
        Fin.ext (by simp only [i', d, Fin.val_succ]; omega)
      rw [prev.2.2, ← hi's]; exact P_chain.2.2.2 i'
    have hVi : G.VRel (prev.1 (Fin.last m)) (P_chain.1 i.castSucc) := by
      have his : i.succ = ⟨n - d, by simp only [d, Fin.val_succ]; omega⟩ :=
        Fin.ext (by simp only [d, Fin.val_succ]; omega)
      rw [prev.2.2, ← his]; exact P_chain.2.2.2 i
    have hur := G.unfillRow_congr rfl prev.2.1 prev.2.1
      (congrArg (fun x : Fin n ↦ P_chain.1 x.castSucc) hi') hVi' hVi
    refine ⟨?_, rfl, rfl⟩
    change (G.unfillGridRows P_chain Q_chain (n - i.castSucc.1) _).1 = _
    exact hrow.trans (congrArg Prod.fst hur)
  have hsq : ∀ (i : Fin n) (j : Fin m),
      G.IsSq (res.2 i.castSucc j.castSucc) (res.2 i.castSucc j.succ)
        (res.2 i.succ j.castSucc) (res.2 i.succ j.succ) (res.1 i j) := fun i j ↦ by
    rcases hrow_step i with ⟨h1, h2, h3⟩; rw [h1, h2, h3]
    exact (G.unfillRow_spec _ _ _ _).2.2 j
  have hV0 : ∀ i : Fin n, G.VRel (res.2 i.succ 0) (res.2 i.castSucc 0) := fun i ↦ by
    rcases hrow_step i with ⟨h1, h2, _⟩; rw [h1, h2]; exact (G.unfillRow_spec _ _ _ _).2.1 0
  refine ⟨⟨fun i j ↦ (hsq i j).1, hV0,
      (G.unfillGridRows P_chain Q_chain (n - 0) (Nat.sub_le n 0)).2.1, hsq⟩,
    hright, fun j ↦ ?_⟩
  change (G.unfillGridRows P_chain Q_chain (n - n) _).1 j = Q_chain.1 j
  rw [G.unfillGridRows_congr P_chain Q_chain (Nat.sub_self n) _ (Nat.zero_le n)]; rfl

private theorem GridRule.isGrid_unique_of_top_left {validA : ℕ → Prop} (G : GridRule validA)
    {n m : ℕ} {A : Fin n → Fin m → ℕ} {Λ₁ Λ₂ : Fin (n + 1) → Fin (m + 1) → YoungDiagram}
    (h1 : G.IsGrid A Λ₁) (h2 : G.IsGrid A Λ₂)
    (hL : ∀ i : Fin (n + 1), Λ₁ i 0 = Λ₂ i 0) (hT : ∀ j : Fin (m + 1), Λ₁ 0 j = Λ₂ 0 j) :
    Λ₁ = Λ₂ := by
  funext i j; induction i using Fin.induction generalizing j with
  | zero => exact hT j
  | succ i ihi =>
    induction j using Fin.induction with
    | zero => exact hL i.succ
    | succ j ihj =>
      rcases h1.2.2.2 i j with ⟨_, hμ1, hν1⟩; rcases h2.2.2.2 i j with ⟨_, hμ2, hν2⟩
      have hcongr : ∀ {lam₁ lam₂ rho₁ rho₂ μ₁ μ₂ : YoungDiagram}
          (hl : lam₁ = lam₂) (hr : rho₁ = rho₂) (hm : μ₁ = μ₂)
          (h₁ : μ₁ ∈ G.D lam₁ rho₁ ((lam₁ ⊓ rho₁).card - μ₁.card + A i j))
          (h₂ : μ₂ ∈ G.D lam₂ rho₂ ((lam₂ ⊓ rho₂).card - μ₂.card + A i j)),
          (G.rule lam₁ rho₁ _ ⟨μ₁, h₁⟩).1 = (G.rule lam₂ rho₂ _ ⟨μ₂, h₂⟩).1 := by
        rintro _ _ _ _ _ _ rfl rfl rfl _ _; rfl
      exact hν1.trans ((hcongr ihj (ihi j.succ) (ihi j.castSucc) hμ1 hμ2).trans hν2.symm)

private theorem GridRule.isGrid_unique_of_bottom_right {validA : ℕ → Prop} (G : GridRule validA)
    {n m : ℕ} {A₁ A₂ : Fin n → Fin m → ℕ} {Λ₁ Λ₂ : Fin (n + 1) → Fin (m + 1) → YoungDiagram}
    (h1 : G.IsGrid A₁ Λ₁) (h2 : G.IsGrid A₂ Λ₂)
    (hR : ∀ i : Fin (n + 1), Λ₁ i (Fin.last m) = Λ₂ i (Fin.last m))
    (hB : ∀ j : Fin (m + 1), Λ₁ (Fin.last n) j = Λ₂ (Fin.last n) j) :
    A₁ = A₂ ∧ Λ₁ = Λ₂ := by
  have hrev : ∀ (d : ℕ) (hd : d ≤ n) (e : ℕ) (he : e ≤ m),
      Λ₁ ⟨n - d, by omega⟩ ⟨m - e, by omega⟩ = Λ₂ ⟨n - d, by omega⟩ ⟨m - e, by omega⟩ := by
    intro d; induction d with
    | zero => intro _ e he; exact hB ⟨m - e, by omega⟩
    | succ d ihd =>
      intro hd e; induction e with
      | zero => intro _; exact hR ⟨n - (d + 1), by omega⟩
      | succ e ihe =>
        intro he; let i : Fin n := ⟨n - (d + 1), by omega⟩; let j : Fin m := ⟨m - (e + 1), by omega⟩
        have h11 : Λ₁ i.succ j.succ = Λ₂ i.succ j.succ := by
          simpa [i, j, show n - (d + 1) + 1 = n - d by omega,
            show m - (e + 1) + 1 = m - e by omega] using
            ihd (Nat.le_of_succ_le hd) e (Nat.le_of_succ_le he)
        have h10 : Λ₁ i.succ j.castSucc = Λ₂ i.succ j.castSucc := by
          simpa [i, j, show n - (d + 1) + 1 = n - d by omega] using
            ihd (Nat.le_of_succ_le hd) (e + 1) he
        have h01 : Λ₁ i.castSucc j.succ = Λ₂ i.castSucc j.succ := by
          simpa [i, j, show m - (e + 1) + 1 = m - e by omega] using ihe (Nat.le_of_succ_le he)
        obtain ⟨hν1, hμ1, _⟩ := G.isSq_symm (h1.2.2.2 i j)
        obtain ⟨hν2, hμ2, _⟩ := G.isSq_symm (h2.2.2.2 i j)
        have hcongr : ∀ {lam₁ lam₂ rho₁ rho₂ ν₁ ν₂ : YoungDiagram}
            (hl : lam₁ = lam₂) (hr : rho₁ = rho₂) (hn : ν₁ = ν₂)
            (h₁ : ν₁ ∈ G.U lam₁ rho₁ (ν₁.card - (lam₁ ⊔ rho₁).card))
            (h₂ : ν₂ ∈ G.U lam₂ rho₂ (ν₂.card - (lam₂ ⊔ rho₂).card)),
            ((G.rule lam₁ rho₁ _).symm ⟨ν₁, h₁⟩).1 =
              ((G.rule lam₂ rho₂ _).symm ⟨ν₂, h₂⟩).1 := by
          rintro _ _ _ _ _ _ rfl rfl rfl _ _; rfl
        exact hμ1.trans ((hcongr h10 h01 h11 hν1 hν2).trans hμ2.symm)
  have hΛ : Λ₁ = Λ₂ := funext fun i ↦ funext fun j ↦ by
    have hin : i.1 ≤ n := Nat.le_of_lt_succ i.isLt
    have hjm : j.1 ≤ m := Nat.le_of_lt_succ j.isLt
    have hi : i = ⟨n - (n - i.1), by omega⟩ := Fin.ext (by dsimp; omega)
    have hj : j = ⟨m - (m - j.1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi, hj]; exact hrev (n - i.1) (Nat.sub_le n i.1) (m - j.1) (Nat.sub_le m j.1)
  refine ⟨funext fun i ↦ funext fun j ↦ ?_, hΛ⟩
  obtain ⟨_, _, ha1⟩ := G.isSq_symm (h1.2.2.2 i j)
  obtain ⟨_, _, ha2⟩ := G.isSq_symm (h2.2.2.2 i j)
  rw [ha1, ha2, hΛ]

private theorem GridRule.master_left_eq {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {lam rho : YoungDiagram}
    {x' x : Σ μ : YoungDiagram, (Fin n → Fin m → {a // validA a}) ×
      G.VChain n μ lam × G.HChain m μ rho}
    (hμ : x'.1 = x.1) (hA : x'.2.1 = x.2.1)
    (hS : x'.2.2.1.1 = x.2.2.1.1) (hT : x'.2.2.2.1 = x.2.2.2.1) : x' = x := by
  rcases x' with ⟨_, _, _, _⟩; rcases x with ⟨_, _, _, _⟩
  dsimp only at hμ hA hS hT; subst hμ; subst hA; rw [Subtype.ext hS, Subtype.ext hT]

private theorem GridRule.master_right_eq {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {lam rho : YoungDiagram}
    {y' y : Σ ν : YoungDiagram, G.VChain n rho ν × G.HChain m lam ν}
    (hν : y'.1 = y.1) (hP : y'.2.1.1 = y.2.1.1) (hQ : y'.2.2.1 = y.2.2.1) : y' = y := by
  rcases y' with ⟨_, _, _⟩; rcases y with ⟨_, _, _⟩
  dsimp only at hν hP hQ; subst hν; rw [Subtype.ext hP, Subtype.ext hQ]

private noncomputable def GridRule.masterToFun {validA : ℕ → Prop} (G : GridRule validA)
    (n m : ℕ) (lam rho : YoungDiagram)
    (x : Σ μ : YoungDiagram, (Fin n → Fin m → {a // validA a}) ×
      G.VChain n μ lam × G.HChain m μ rho) :
    Σ ν : YoungDiagram, G.VChain n rho ν × G.HChain m lam ν :=
  let A : Fin n → Fin m → ℕ := fun i j ↦ (x.2.1 i j).1
  let hA : ∀ i j, validA (A i j) := fun i j ↦ (x.2.1 i j).2
  let Λ := G.fillGrid x.2.2.1 x.2.2.2 A hA
  let hspec := G.fillGrid_spec x.2.2.1 x.2.2.2 A hA
  ⟨Λ (Fin.last n) (Fin.last m),
    ⟨fun i ↦ Λ i (Fin.last m), (hspec.2.2 (Fin.last m)).trans x.2.2.2.2.2.1, rfl,
      fun i ↦ G.isGrid_V hspec.1 i (Fin.last m)⟩,
    ⟨fun j ↦ Λ (Fin.last n) j, (hspec.2.1 (Fin.last n)).trans x.2.2.1.2.2.1, rfl,
      fun j ↦ G.isGrid_H hspec.1 (Fin.last n) j⟩⟩

private noncomputable def GridRule.masterInvFun {validA : ℕ → Prop} (G : GridRule validA)
    (n m : ℕ) (lam rho : YoungDiagram)
    (y : Σ ν : YoungDiagram, G.VChain n rho ν × G.HChain m lam ν) :
    Σ μ : YoungDiagram, (Fin n → Fin m → {a // validA a}) ×
      G.VChain n μ lam × G.HChain m μ rho :=
  let ug := G.unfillGrid y.2.1 y.2.2
  let hspec := G.unfillGrid_spec y.2.1 y.2.2
  ⟨ug.2 0 0, fun i j ↦ ⟨ug.1 i j, hspec.1.1 i j⟩,
    ⟨fun i ↦ ug.2 i 0, rfl, (hspec.2.2 0).trans y.2.2.2.1, fun i ↦ G.isGrid_V hspec.1 i 0⟩,
    ⟨fun j ↦ ug.2 0 j, rfl, (hspec.2.1 0).trans y.2.1.2.1, fun j ↦ G.isGrid_H hspec.1 0 j⟩⟩

private theorem GridRule.masterToFun_spec {validA : ℕ → Prop} (G : GridRule validA)
    (n m : ℕ) (lam rho : YoungDiagram) (x : Σ μ : YoungDiagram,
      (Fin n → Fin m → {a // validA a}) × G.VChain n μ lam × G.HChain m μ rho) :
    let y := G.masterToFun n m lam rho x
    let Λ := G.fillGrid x.2.2.1 x.2.2.2 (fun i j ↦ (x.2.1 i j).1) (fun i j ↦ (x.2.1 i j).2)
    G.IsGrid (fun i j ↦ (x.2.1 i j).1) Λ ∧ (∀ i, Λ i 0 = x.2.2.1.1 i) ∧
      (∀ j, Λ 0 j = x.2.2.2.1 j) ∧ y.1 = Λ (Fin.last n) (Fin.last m) ∧
      (∀ i, y.2.1.1 i = Λ i (Fin.last m)) ∧ (∀ j, y.2.2.1 j = Λ (Fin.last n) j) := by
  have h := G.fillGrid_spec x.2.2.1 x.2.2.2 (fun i j ↦ (x.2.1 i j).1) (fun i j ↦ (x.2.1 i j).2)
  exact ⟨h.1, h.2.1, h.2.2, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem GridRule.masterInvFun_spec {validA : ℕ → Prop} (G : GridRule validA)
    (n m : ℕ) (lam rho : YoungDiagram)
    (y : Σ ν : YoungDiagram, G.VChain n rho ν × G.HChain m lam ν) :
    let x := G.masterInvFun n m lam rho y
    let ug := G.unfillGrid y.2.1 y.2.2
    G.IsGrid (fun i j ↦ (x.2.1 i j).1) ug.2 ∧ x.1 = ug.2 0 0 ∧
      (∀ i, x.2.2.1.1 i = ug.2 i 0) ∧ (∀ j, x.2.2.2.1 j = ug.2 0 j) ∧
      (∀ i, ug.2 i (Fin.last m) = y.2.1.1 i) ∧ (∀ j, ug.2 (Fin.last n) j = y.2.2.1 j) := by
  have h := G.unfillGrid_spec y.2.1 y.2.2
  exact ⟨h.1, rfl, fun _ ↦ rfl, fun _ ↦ rfl, h.2.1, h.2.2⟩

private noncomputable def GridRule.masterEquiv {validA : ℕ → Prop} (G : GridRule validA)
    (n m : ℕ) (lam rho : YoungDiagram) :
    (Σ μ : YoungDiagram, (Fin n → Fin m → {a // validA a}) ×
      G.VChain n μ lam × G.HChain m μ rho) ≃
      (Σ ν : YoungDiagram, G.VChain n rho ν × G.HChain m lam ν) where
  toFun := G.masterToFun n m lam rho
  invFun := G.masterInvFun n m lam rho
  left_inv x := by
    obtain ⟨hg1, hL1, hT1, _, hP1, hQ1⟩ := G.masterToFun_spec n m lam rho x
    obtain ⟨hg2, hμ2, hL2, hT2, hP2, hQ2⟩ :=
      G.masterInvFun_spec n m lam rho (G.masterToFun n m lam rho x)
    obtain ⟨hAeq, hΛeq⟩ := G.isGrid_unique_of_bottom_right hg2 hg1
      (fun i ↦ (hP2 i).trans (hP1 i)) (fun j ↦ (hQ2 j).trans (hQ1 j))
    exact G.master_left_eq (by rw [hμ2, hΛeq, hL1 0, x.2.2.1.2.1])
      (funext fun i ↦ funext fun j ↦ Subtype.ext (congrFun (congrFun hAeq i) j))
      (funext fun i ↦ by rw [hL2 i, hΛeq, hL1 i])
      (funext fun j ↦ by rw [hT2 j, hΛeq, hT1 j])
  right_inv y := by
    obtain ⟨hg1, _, hL1, hT1, hP1, hQ1⟩ := G.masterInvFun_spec n m lam rho y
    obtain ⟨hg2, hL2, hT2, hν2, hP2, hQ2⟩ :=
      G.masterToFun_spec n m lam rho (G.masterInvFun n m lam rho y)
    have hΛeq := G.isGrid_unique_of_top_left hg2 hg1
      (fun i ↦ (hL2 i).trans (hL1 i)) (fun j ↦ (hT2 j).trans (hT1 j))
    exact G.master_right_eq (by rw [hν2, hΛeq, hP1 (Fin.last n), y.2.1.2.2.1])
      (funext fun i ↦ by rw [hP2 i, hΛeq, hP1 i])
      (funext fun j ↦ by rw [hQ2 j, hΛeq, hQ1 j])

private theorem sum_prefix_last_col {n m : ℕ} (A : Fin n → Fin m → ℕ) (x : ℕ) :
    (∑ a : Fin n, ∑ b : Fin m, if a.1 < x ∧ b.1 < (Fin.last m).1 then A a b else 0) =
      ∑ a : Fin n, if a.1 < x then ∑ b : Fin m, A a b else 0 := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a.1 < x
  · simp only [Fin.val_last, ha, true_and]
    exact Finset.sum_congr rfl fun b _ ↦ ite_eq_left_iff.mpr fun hb ↦ absurd b.isLt hb
  · simp [ha]

private theorem GridRule.isGrid_col_card_diff {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {A : Fin n → Fin m → ℕ} {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram}
    (h : G.IsGrid A Λ) (i : Fin n) :
    (Λ i.succ (Fin.last m)).card - (Λ i.castSucc (Fin.last m)).card =
      ((Λ i.succ 0).card - (Λ i.castSucc 0).card) + ∑ j : Fin m, A i j := by
  have h1 := G.isGrid_card h i.succ (Fin.last m); have h0 := G.isGrid_card h i.castSucc (Fin.last m)
  have hle0 := card_mono_yd (G.V_le (G.isGrid_V h i 0))
  have hlem := card_mono_yd (G.V_le (G.isGrid_V h i (Fin.last m)))
  rw [sum_prefix_last_col, Fin.val_succ, sum_lt_succ] at h1
  rw [sum_prefix_last_col, Fin.val_castSucc] at h0; omega

private theorem GridRule.isGrid_row_card_diff {validA : ℕ → Prop} (G : GridRule validA) {n m : ℕ}
    {A : Fin n → Fin m → ℕ} {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram}
    (h : G.IsGrid A Λ) (j : Fin m) :
    (Λ (Fin.last n) j.succ).card - (Λ (Fin.last n) j.castSucc).card =
      ((Λ 0 j.succ).card - (Λ 0 j.castSucc).card) + ∑ i : Fin n, A i j := by
  have h1 := G.isGrid_card h (Fin.last n) j.succ; have h0 := G.isGrid_card h (Fin.last n) j.castSucc
  have hle0 := card_mono_yd (G.H_le (G.isGrid_H h 0 j))
  have hlen := card_mono_yd (G.H_le (G.isGrid_H h (Fin.last n) j))
  have hswap : ∀ y, (∑ a : Fin n, ∑ b : Fin m,
        if a.1 < (Fin.last n).1 ∧ b.1 < y then A a b else 0) =
      ∑ b : Fin m, if b.1 < y then ∑ a : Fin n, A a b else 0 := fun y ↦ by
    rw [Finset.sum_comm]
    simpa only [and_comm] using sum_prefix_last_col (fun b a ↦ A a b) y
  rw [hswap, Fin.val_succ, sum_lt_succ] at h1; rw [hswap, Fin.val_castSucc] at h0; omega

end GridEngine

/-! ### Primal and Dual Growth Diagram Instantiations -/

private def primalGridRule (F : LocalGrowthRules) : GridRule (fun _ ↦ True) where
  V := {p | p.1.InterlacedBy p.2}
  H := {p | p.1.InterlacedBy p.2}
  D := downSetUpTo
  U := upSet
  rule := F.rule
  V_le h := h.le
  H_le h := h.le
  mem_D {lam rho μ k} := by
    rw [mem_downSetUpTo_iff_card]
    refine ⟨fun ⟨h1, h2, hc⟩ ↦ ⟨h1, h2, μ.card + k - (lam ⊓ rho).card, trivial, by omega⟩, ?_⟩
    rintro ⟨h1, h2, a, _, ha⟩; exact ⟨h1, h2, by omega⟩
  mk_D hV hH _ := mem_downSetUpTo_iff_card.mpr ⟨hV, hH, by
    have := card_mono_yd (le_inf hV.le hH.le); omega⟩
  mem_U := mem_upSet

private def dualGridRule (Fstar : LocalDualGrowthRules) : GridRule (· ≤ 1) where
  V := {p | p.1.InterlacedBy p.2}
  H := {p | p.1.IsVerticalStrip p.2}
  D := downDualSetPair
  U := upDualSet
  rule := Fstar.rule
  V_le h := h.le
  H_le h := h.le
  mem_D {lam rho μ k} := by
    rw [mem_downDualSetPair_iff_card]; refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2, hc | hc⟩
      · exact ⟨h1, h2, 0, by omega, by omega⟩
      · exact ⟨h1, h2, 1, by omega, by omega⟩
    · rintro ⟨h1, h2, a, ha, hc⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
        [exact ⟨h1, h2, Or.inl (by omega)⟩; exact ⟨h1, h2, Or.inr (by omega)⟩]
  mk_D hV hH ha := mem_downDualSetPair_iff_card.mpr ⟨hV, hH, by
    simp only [Set.mem_ofPred_eq] at hV hH
    have := card_mono_yd (le_inf hV.le hH.le)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> [left; right] <;> omega⟩
  mem_U := mem_upDualSet

private theorem primal_isGrid_iff {F : LocalGrowthRules} {n m : ℕ} {A : Fin n → Fin m → ℕ}
    {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram} :
    (primalGridRule F).IsGrid A Λ ↔ IsGrowthDiagram F A Λ := by
  refine ⟨fun h ↦ ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i j ↦ (primalGridRule F).isGrid_V h i j,
      fun i j ↦ (primalGridRule F).isGrid_H h i j,
      fun i j ↦ (primalGridRule F).isGrid_card h i j⟩,
    fun i j ↦ (h.2.2.2 i j).2⟩, fun ⟨hsk, hsq⟩ ↦ ?_⟩
  rw [isSkewGrowth_iff] at hsk
  exact ⟨fun _ _ ↦ trivial, fun i ↦ hsk.2.2.1 i 0, fun j ↦ hsk.2.2.2.1 0 j,
    fun i j ↦ ⟨trivial, hsq i j⟩⟩

private theorem dual_isGrid_iff {Fstar : LocalDualGrowthRules} {n m : ℕ} {B : Fin n → Fin m → ℕ}
    {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram} :
    (dualGridRule Fstar).IsGrid B Λ ↔ IsDualGrowthDiagram Fstar B Λ := by
  refine ⟨fun h ↦ ⟨⟨h.1, fun _ ↦ rfl, fun _ ↦ rfl,
      fun i j ↦ (dualGridRule Fstar).isGrid_V h i j,
      fun i j ↦ (dualGridRule Fstar).isGrid_H h i j,
      fun i j ↦ (dualGridRule Fstar).isGrid_card h i j⟩,
    fun i j ↦ ⟨(h.2.2.2 i j).1, (h.2.2.2 i j).2⟩⟩, fun ⟨hsk, hsq⟩ ↦ ?_⟩
  rw [isSkewDualGrowth_iff] at hsk
  exact ⟨hsk.1, fun i ↦ hsk.2.2.2.1 i 0, fun j ↦ hsk.2.2.2.2.1 0 j,
    fun i j ↦ ⟨(hsq i j).1, (hsq i j).2⟩⟩

/-- Forward fill of an `F`-growth diagram from horizontal-strip chains and matrix `A`. -/
noncomputable def fillSkewGrowth (F : LocalGrowthRules) {n m : ℕ} {μ lam rho : YoungDiagram}
    (A : Fin n → Fin m → ℕ) (S_chain : YoungDiagram.HorizontalStripChain n μ lam)
    (T_chain : YoungDiagram.HorizontalStripChain m μ rho) :
    Fin (n + 1) → Fin (m + 1) → YoungDiagram :=
  (primalGridRule F).fillGrid S_chain T_chain A (fun _ _ ↦ trivial)

/-- Specification for `fillSkewGrowth`: yields an `F`-growth diagram matching `(S, T)`. -/
theorem fillSkewGrowth_spec (F : LocalGrowthRules) {n m : ℕ} {μ lam rho : YoungDiagram}
    (A : Fin n → Fin m → ℕ) (S_chain : YoungDiagram.HorizontalStripChain n μ lam)
    (T_chain : YoungDiagram.HorizontalStripChain m μ rho) :
    let Λ := fillSkewGrowth F A S_chain T_chain
    IsGrowthDiagram F A Λ ∧ (∀ i : Fin (n + 1), Λ i 0 = S_chain.1 i) ∧
      (∀ j : Fin (m + 1), Λ 0 j = T_chain.1 j) := by
  have h := (primalGridRule F).fillGrid_spec S_chain T_chain A (fun _ _ ↦ trivial)
  exact ⟨primal_isGrid_iff.mp h.1, h.2⟩

/-- Backward reconstruction of `(A, Λ)` from right/bottom horizontal-strip chains. -/
noncomputable def unfillSkewGrowth (F : LocalGrowthRules) {n m : ℕ} {lam rho ν : YoungDiagram}
    (P_chain : YoungDiagram.HorizontalStripChain n rho ν)
    (Q_chain : YoungDiagram.HorizontalStripChain m lam ν) :
    (Fin n → Fin m → ℕ) × (Fin (n + 1) → Fin (m + 1) → YoungDiagram) :=
  (primalGridRule F).unfillGrid P_chain Q_chain

/-- Specification for `unfillSkewGrowth`: reconstructs an `F`-growth diagram matching `(P, Q)`. -/
theorem unfillSkewGrowth_spec (F : LocalGrowthRules) {n m : ℕ} {lam rho ν : YoungDiagram}
    (P_chain : YoungDiagram.HorizontalStripChain n rho ν)
    (Q_chain : YoungDiagram.HorizontalStripChain m lam ν) :
    let res := unfillSkewGrowth F P_chain Q_chain
    IsGrowthDiagram F res.1 res.2 ∧ (∀ i : Fin (n + 1), res.2 i (Fin.last m) = P_chain.1 i) ∧
      (∀ j : Fin (m + 1), res.2 (Fin.last n) j = Q_chain.1 j) := by
  have h := (primalGridRule F).unfillGrid_spec P_chain Q_chain
  exact ⟨primal_isGrid_iff.mp h.1, h.2⟩

/-- Uniqueness of an `F`-growth diagram determined by its matrix `A`, left column, and top row. -/
theorem isGrowthDiagram_unique_of_top_left {F : LocalGrowthRules} {n m : ℕ}
    {A : Fin n → Fin m → ℕ} {Λ₁ Λ₂ : Fin (n + 1) → Fin (m + 1) → YoungDiagram}
    (h1 : IsGrowthDiagram F A Λ₁) (h2 : IsGrowthDiagram F A Λ₂)
    (hL : ∀ i : Fin (n + 1), Λ₁ i 0 = Λ₂ i 0) (hT : ∀ j : Fin (m + 1), Λ₁ 0 j = Λ₂ 0 j) :
    Λ₁ = Λ₂ :=
  (primalGridRule F).isGrid_unique_of_top_left (primal_isGrid_iff.mpr h1)
    (primal_isGrid_iff.mpr h2) hL hT

/-- Uniqueness of `(A, Λ)` in an `F`-growth diagram from its rightmost column and bottom row. -/
theorem isGrowthDiagram_unique_of_bottom_right {F : LocalGrowthRules} {n m : ℕ}
    {A₁ A₂ : Fin n → Fin m → ℕ} {Λ₁ Λ₂ : Fin (n + 1) → Fin (m + 1) → YoungDiagram}
    (h1 : IsGrowthDiagram F A₁ Λ₁) (h2 : IsGrowthDiagram F A₂ Λ₂)
    (hR : ∀ i : Fin (n + 1), Λ₁ i (Fin.last m) = Λ₂ i (Fin.last m))
    (hB : ∀ j : Fin (m + 1), Λ₁ (Fin.last n) j = Λ₂ (Fin.last n) j) :
    A₁ = A₂ ∧ Λ₁ = Λ₂ :=
  (primalGridRule F).isGrid_unique_of_bottom_right (primal_isGrid_iff.mpr h1)
    (primal_isGrid_iff.mpr h2) hR hB

/-- Forward fill of an `Fstar`-dual growth diagram from `(S_chain, T_chain)` and `{0,1}` `B`. -/
noncomputable def fillSkewDualGrowth (Fstar : LocalDualGrowthRules) {n m : ℕ}
    {μ lam rho : YoungDiagram} (B : Fin n → Fin m → ℕ) (hB : ∀ i j, B i j ≤ 1)
    (S_chain : YoungDiagram.HorizontalStripChain n μ lam)
    (T_chain : YoungDiagram.VerticalStripChain m μ rho) :
    Fin (n + 1) → Fin (m + 1) → YoungDiagram :=
  (dualGridRule Fstar).fillGrid S_chain T_chain B hB

/-- Specification for `fillSkewDualGrowth`: yields a dual growth diagram matching `(S, T)`. -/
theorem fillSkewDualGrowth_spec (Fstar : LocalDualGrowthRules) {n m : ℕ}
    {μ lam rho : YoungDiagram} (B : Fin n → Fin m → ℕ) (hB : ∀ i j, B i j ≤ 1)
    (S_chain : YoungDiagram.HorizontalStripChain n μ lam)
    (T_chain : YoungDiagram.VerticalStripChain m μ rho) :
    let Λ := fillSkewDualGrowth Fstar B hB S_chain T_chain
    IsDualGrowthDiagram Fstar B Λ ∧ (∀ i : Fin (n + 1), Λ i 0 = S_chain.1 i) ∧
      (∀ j : Fin (m + 1), Λ 0 j = T_chain.1 j) := by
  have h := (dualGridRule Fstar).fillGrid_spec S_chain T_chain B hB
  exact ⟨dual_isGrid_iff.mp h.1, h.2⟩

/-- Backward reconstruction of `(B, Λ)` from horizontal right and vertical bottom chains. -/
noncomputable def unfillSkewDualGrowth (Fstar : LocalDualGrowthRules) {n m : ℕ}
    {lam rho ν : YoungDiagram} (P_chain : YoungDiagram.HorizontalStripChain n rho ν)
    (Q_chain : YoungDiagram.VerticalStripChain m lam ν) :
    (Fin n → Fin m → ℕ) × (Fin (n + 1) → Fin (m + 1) → YoungDiagram) :=
  (dualGridRule Fstar).unfillGrid P_chain Q_chain

/-- Specification for `unfillSkewDualGrowth`: reconstructs a dual growth matching `(P, Q)`. -/
theorem unfillSkewDualGrowth_spec (Fstar : LocalDualGrowthRules) {n m : ℕ}
    {lam rho ν : YoungDiagram} (P_chain : YoungDiagram.HorizontalStripChain n rho ν)
    (Q_chain : YoungDiagram.VerticalStripChain m lam ν) :
    let res := unfillSkewDualGrowth Fstar P_chain Q_chain
    IsDualGrowthDiagram Fstar res.1 res.2 ∧
      (∀ i : Fin (n + 1), res.2 i (Fin.last m) = P_chain.1 i) ∧
      (∀ j : Fin (m + 1), res.2 (Fin.last n) j = Q_chain.1 j) := by
  have h := (dualGridRule Fstar).unfillGrid_spec P_chain Q_chain
  exact ⟨dual_isGrid_iff.mp h.1, h.2⟩

/-- Uniqueness of an `Fstar`-dual growth diagram from `{0,1}`-matrix `B`, left col, and top row. -/
theorem isDualGrowthDiagram_unique_of_top_left {Fstar : LocalDualGrowthRules} {n m : ℕ}
    {B : Fin n → Fin m → ℕ} {Λ₁ Λ₂ : Fin (n + 1) → Fin (m + 1) → YoungDiagram}
    (h1 : IsDualGrowthDiagram Fstar B Λ₁) (h2 : IsDualGrowthDiagram Fstar B Λ₂)
    (hL : ∀ i : Fin (n + 1), Λ₁ i 0 = Λ₂ i 0) (hT : ∀ j : Fin (m + 1), Λ₁ 0 j = Λ₂ 0 j) :
    Λ₁ = Λ₂ :=
  (dualGridRule Fstar).isGrid_unique_of_top_left (dual_isGrid_iff.mpr h1)
    (dual_isGrid_iff.mpr h2) hL hT

/-- Uniqueness of `(B, Λ)` in an `Fstar`-dual growth diagram from rightmost col and bottom row. -/
theorem isDualGrowthDiagram_unique_of_bottom_right {Fstar : LocalDualGrowthRules} {n m : ℕ}
    {B₁ B₂ : Fin n → Fin m → ℕ} {Λ₁ Λ₂ : Fin (n + 1) → Fin (m + 1) → YoungDiagram}
    (h1 : IsDualGrowthDiagram Fstar B₁ Λ₁) (h2 : IsDualGrowthDiagram Fstar B₂ Λ₂)
    (hR : ∀ i : Fin (n + 1), Λ₁ i (Fin.last m) = Λ₂ i (Fin.last m))
    (hB : ∀ j : Fin (m + 1), Λ₁ (Fin.last n) j = Λ₂ (Fin.last n) j) :
    B₁ = B₂ ∧ Λ₁ = Λ₂ :=
  (dualGridRule Fstar).isGrid_unique_of_bottom_right (dual_isGrid_iff.mpr h1)
    (dual_isGrid_iff.mpr h2) hR hB

/-- Every `F`-growth diagram is a skew growth with respect to its left column and top row. -/
theorem isGrowthDiagram_isSkewGrowth {F : LocalGrowthRules} {n m : ℕ} {A : Fin n → Fin m → ℕ}
    {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram} (h : IsGrowthDiagram F A Λ) :
    IsSkewGrowth A (fun i ↦ Λ i 0) (fun j ↦ Λ 0 j) Λ := h.1

/-- An `F`-growth diagram with `⊥` left column and `⊥` top row is a growth (`Definition 2.6(1)`). -/
theorem isGrowthDiagram_isGrowth {F : LocalGrowthRules} {n m : ℕ} {A : Fin n → Fin m → ℕ}
    {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram} (h : IsGrowthDiagram F A Λ)
    (hL : ∀ i : Fin (n + 1), Λ i 0 = ⊥) (hT : ∀ j : Fin (m + 1), Λ 0 j = ⊥) :
    IsGrowth A Λ := by
  have hsk := h.1; rw [isGrowth_def, isSkewGrowth_iff]; rw [isSkewGrowth_iff] at hsk
  refine ⟨hL, hT, hsk.2.2.1, hsk.2.2.2.1, fun i j ↦ ?_⟩
  have hc := hsk.2.2.2.2 i j; simp only [hL, hT] at hc; exact hc

/-- Every `Fstar`-dual growth diagram is a skew dual growth wrt its left/top boundaries. -/
theorem isDualGrowthDiagram_isSkewDualGrowth {Fstar : LocalDualGrowthRules} {n m : ℕ}
    {B : Fin n → Fin m → ℕ} {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram}
    (h : IsDualGrowthDiagram Fstar B Λ) :
    IsSkewDualGrowth B (fun i ↦ Λ i 0) (fun j ↦ Λ 0 j) Λ := h.1

/-- An `Fstar`-dual growth diagram with `⊥` left/top boundaries is a dual growth. -/
theorem isDualGrowthDiagram_isDualGrowth {Fstar : LocalDualGrowthRules} {n m : ℕ}
    {B : Fin n → Fin m → ℕ} {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram}
    (h : IsDualGrowthDiagram Fstar B Λ)
    (hL : ∀ i : Fin (n + 1), Λ i 0 = ⊥) (hT : ∀ j : Fin (m + 1), Λ 0 j = ⊥) :
    IsDualGrowth B Λ := by
  have hsk := h.1; rw [isDualGrowth_def, isSkewDualGrowth_iff]
  rw [isSkewDualGrowth_iff] at hsk
  refine ⟨hsk.1, hL, hT, hsk.2.2.2.1, hsk.2.2.2.2.1, fun i j ↦ ?_⟩
  have hc := hsk.2.2.2.2.2 i j; simp only [hL, hT] at hc; exact hc

/-! ### Skew and Straight RSK Bijections, Diagrams, and Weight Preservation -/

private theorem boundedSkewSSYT_heq {n : ℕ} {i₁ i₂ o₁ o₂ : YoungDiagram} (hi : i₁ = i₂)
    (ho : o₁ = o₂) {T₁ : TauCeti.BoundedSkewSSYT n i₁ o₁} {T₂ : TauCeti.BoundedSkewSSYT n i₂ o₂}
    (h : ∀ r c, T₁.1 r c = T₂.1 r c) : HEq T₁ T₂ := by
  subst hi; subst ho; exact heq_of_eq (TauCeti.BoundedSkewSSYT.ext fun r c _ ↦ h r c)

private theorem boundedSkewDualSSYT_heq {m : ℕ} {i₁ i₂ o₁ o₂ : YoungDiagram} (hi : i₁ = i₂)
    (ho : o₁ = o₂) {T₁ : YoungDiagram.BoundedSkewDualSSYT m i₁ o₁}
    {T₂ : YoungDiagram.BoundedSkewDualSSYT m i₂ o₂} (h : ∀ r c, T₁.1 r c = T₂.1 r c) :
    HEq T₁ T₂ := by
  subst hi; subst ho; exact heq_of_eq (YoungDiagram.BoundedSkewDualSSYT.ext fun r c _ ↦ h r c)

/-- Growth diagram `Λ` associated with skew RSK triple `(A, S, T)` (`Section 2.4`). -/
noncomputable def skewRSKDiagram (F : LocalGrowthRules) {n m : ℕ} {μ lam rho : YoungDiagram}
    (A : Fin n → Fin m → ℕ) (S : TauCeti.BoundedSkewSSYT n μ lam)
    (T : TauCeti.BoundedSkewSSYT m μ rho) : Fin (n + 1) → Fin (m + 1) → YoungDiagram :=
  fillSkewGrowth F A
    ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT n μ lam).symm S)
    ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT m μ rho).symm T)

/-- Master weight-preserving bijection `RSK_{F_•}` on skew triples `(A, S, T)` (`Section 2.4`). -/
noncomputable def skewRSKEquiv (F : LocalGrowthRules) (n m : ℕ) (lam rho : YoungDiagram) :
    (Σ μ : YoungDiagram, (Fin n → Fin m → ℕ) ×
      TauCeti.BoundedSkewSSYT n μ lam × TauCeti.BoundedSkewSSYT m μ rho) ≃
      (Σ ν : YoungDiagram,
        TauCeti.BoundedSkewSSYT n rho ν × TauCeti.BoundedSkewSSYT m lam ν) :=
  (Equiv.sigmaCongrRight fun μ ↦ Equiv.prodCongr
    (Equiv.piCongrRight fun _ ↦ Equiv.piCongrRight fun _ ↦
      (Equiv.subtypeUnivEquiv fun _ ↦ trivial).symm)
    (Equiv.prodCongr
      (YoungDiagram.horizontalChainEquivBoundedSkewSSYT n μ lam).symm
      (YoungDiagram.horizontalChainEquivBoundedSkewSSYT m μ rho).symm)).trans <|
    ((primalGridRule F).masterEquiv n m lam rho).trans <|
      Equiv.sigmaCongrRight fun ν ↦ Equiv.prodCongr
        (YoungDiagram.horizontalChainEquivBoundedSkewSSYT n rho ν)
        (YoungDiagram.horizontalChainEquivBoundedSkewSSYT m lam ν)

/-- Specification for `skewRSKDiagram` relating its boundaries and readers to `skewRSKEquiv`. -/
theorem skewRSKDiagram_spec (F : LocalGrowthRules) {n m : ℕ} {μ lam rho : YoungDiagram}
    (A : Fin n → Fin m → ℕ) (S : TauCeti.BoundedSkewSSYT n μ lam)
    (T : TauCeti.BoundedSkewSSYT m μ rho) :
    let Λ := skewRSKDiagram F A S T
    let res := skewRSKEquiv F n m lam rho ⟨μ, A, S, T⟩
    IsGrowthDiagram F A Λ ∧
    (∀ i : Fin (n + 1),
      Λ i 0 = ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT n μ lam).symm S).1 i) ∧
    (∀ j : Fin (m + 1),
      Λ 0 j = ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT m μ rho).symm T).1 j) ∧
    res.1 = Λ (Fin.last n) (Fin.last m) ∧
    (∀ hP : ∀ i : Fin n, (Λ i.succ (Fin.last m)).InterlacedBy (Λ i.castSucc (Fin.last m)),
      (∀ r c, res.2.1.1 r c = (readP Λ hP).1 r c) ∧ HEq res.2.1 (readP Λ hP)) ∧
    (∀ hQ : ∀ j : Fin m, (Λ (Fin.last n) j.succ).InterlacedBy (Λ (Fin.last n) j.castSucc),
      (∀ r c, res.2.2.1 r c = (readQ Λ hQ).1 r c) ∧ HEq res.2.2 (readQ Λ hQ)) := by
  intro Λ res
  set Sc := (YoungDiagram.horizontalChainEquivBoundedSkewSSYT n μ lam).symm S
  set Tc := (YoungDiagram.horizontalChainEquivBoundedSkewSSYT m μ rho).symm T
  obtain ⟨hG, hL, hT⟩ := fillSkewGrowth_spec F A Sc Tc
  have h0m : Λ 0 (Fin.last m) = rho := (hT (Fin.last m)).trans Tc.2.2.1
  have hn0 : Λ (Fin.last n) 0 = lam := (hL (Fin.last n)).trans Sc.2.2.1
  refine ⟨hG, hL, hT, rfl, fun hP ↦ ?_, fun hQ ↦ ?_⟩
  · have he : ∀ r c, res.2.1.1 r c = (readP Λ hP).1 r c := fun r c ↦ by
      rw [readP_apply, h0m]
      exact YoungDiagram.horizontalChainEquivBoundedSkewSSYT_apply n rho _ _ r c
    exact ⟨he, boundedSkewSSYT_heq h0m.symm rfl he⟩
  · have he : ∀ r c, res.2.2.1 r c = (readQ Λ hQ).1 r c := fun r c ↦ by
      rw [readQ_apply, hn0]
      exact YoungDiagram.horizontalChainEquivBoundedSkewSSYT_apply m lam _ _ r c
    exact ⟨he, boundedSkewSSYT_heq hn0.symm rfl he⟩

/-- Dual growth diagram `Λ` associated with skew dual RSK triple `(B, S, T)`. -/
noncomputable def skewDualRSKDiagram (Fstar : LocalDualGrowthRules) {n m : ℕ}
    {μ lam rho : YoungDiagram} (B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1})
    (S : TauCeti.BoundedSkewSSYT n μ lam) (T : YoungDiagram.BoundedSkewDualSSYT m μ rho) :
    Fin (n + 1) → Fin (m + 1) → YoungDiagram :=
  fillSkewDualGrowth Fstar B.1 B.2
    ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT n μ lam).symm S)
    ((YoungDiagram.verticalChainEquivBoundedSkewDualSSYT m μ rho).symm T)

/-- Master weight-preserving bijection `RSK^*_{F^*_•}` on skew triples `(B, S, T)`. -/
noncomputable def skewDualRSKEquiv (Fstar : LocalDualGrowthRules) (n m : ℕ)
    (lam rho : YoungDiagram) :
    (Σ μ : YoungDiagram, {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} ×
      TauCeti.BoundedSkewSSYT n μ lam × YoungDiagram.BoundedSkewDualSSYT m μ rho) ≃
      (Σ ν : YoungDiagram,
        TauCeti.BoundedSkewSSYT n rho ν × YoungDiagram.BoundedSkewDualSSYT m lam ν) :=
  (Equiv.sigmaCongrRight fun μ ↦ Equiv.prodCongr
    { toFun := fun B i j ↦ ⟨B.1 i j, B.2 i j⟩
      invFun := fun B ↦ ⟨fun i j ↦ (B i j).1, fun i j ↦ (B i j).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (Equiv.prodCongr
      (YoungDiagram.horizontalChainEquivBoundedSkewSSYT n μ lam).symm
      (YoungDiagram.verticalChainEquivBoundedSkewDualSSYT m μ rho).symm)).trans <|
    ((dualGridRule Fstar).masterEquiv n m lam rho).trans <|
      Equiv.sigmaCongrRight fun ν ↦ Equiv.prodCongr
        (YoungDiagram.horizontalChainEquivBoundedSkewSSYT n rho ν)
        (YoungDiagram.verticalChainEquivBoundedSkewDualSSYT m lam ν)

/-- Specification for `skewDualRSKDiagram` relating its boundaries and readers to
`skewDualRSKEquiv`. -/
theorem skewDualRSKDiagram_spec (Fstar : LocalDualGrowthRules) {n m : ℕ}
    {μ lam rho : YoungDiagram} (B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1})
    (S : TauCeti.BoundedSkewSSYT n μ lam) (T : YoungDiagram.BoundedSkewDualSSYT m μ rho) :
    let Λ := skewDualRSKDiagram Fstar B S T
    let res := skewDualRSKEquiv Fstar n m lam rho ⟨μ, B, S, T⟩
    IsDualGrowthDiagram Fstar B.1 Λ ∧
    (∀ i : Fin (n + 1),
      Λ i 0 = ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT n μ lam).symm S).1 i) ∧
    (∀ j : Fin (m + 1),
      Λ 0 j = ((YoungDiagram.verticalChainEquivBoundedSkewDualSSYT m μ rho).symm T).1 j) ∧
    res.1 = Λ (Fin.last n) (Fin.last m) ∧
    (∀ hP : ∀ i : Fin n, (Λ i.succ (Fin.last m)).InterlacedBy (Λ i.castSucc (Fin.last m)),
      (∀ r c, res.2.1.1 r c = (readP Λ hP).1 r c) ∧ HEq res.2.1 (readP Λ hP)) ∧
    (∀ hQ : ∀ j : Fin m, (Λ (Fin.last n) j.succ).IsVerticalStrip (Λ (Fin.last n) j.castSucc),
      (∀ r c, res.2.2.1 r c = (readDualQ Λ hQ).1 r c) ∧ HEq res.2.2 (readDualQ Λ hQ)) := by
  intro Λ res
  set Sc := (YoungDiagram.horizontalChainEquivBoundedSkewSSYT n μ lam).symm S
  set Tc := (YoungDiagram.verticalChainEquivBoundedSkewDualSSYT m μ rho).symm T
  obtain ⟨hG, hL, hT⟩ := fillSkewDualGrowth_spec Fstar B.1 B.2 Sc Tc
  have h0m : Λ 0 (Fin.last m) = rho := (hT (Fin.last m)).trans Tc.2.2.1
  have hn0 : Λ (Fin.last n) 0 = lam := (hL (Fin.last n)).trans Sc.2.2.1
  refine ⟨hG, hL, hT, rfl, fun hP ↦ ?_, fun hQ ↦ ?_⟩
  · have he : ∀ r c, res.2.1.1 r c = (readP Λ hP).1 r c := fun r c ↦ by
      rw [readP_apply, h0m]
      exact YoungDiagram.horizontalChainEquivBoundedSkewSSYT_apply n rho _ _ r c
    exact ⟨he, boundedSkewSSYT_heq h0m.symm rfl he⟩
  · have he : ∀ r c, res.2.2.1 r c = (readDualQ Λ hQ).1 r c := fun r c ↦ by
      rw [readDualQ_apply, hn0]
      exact YoungDiagram.verticalChainEquivBoundedSkewDualSSYT_apply m lam _ _ r c
    exact ⟨he, boundedSkewDualSSYT_heq hn0.symm rfl he⟩

/-- Rectangular `RSK_{F_•}` bijection between `n × m` nonnegative integer matrices and same-shape
pairs of bounded semistandard Young tableaux (`Section 2.3`). -/
noncomputable def rskEquiv (F : LocalGrowthRules) (n m : ℕ) :
    (Fin n → Fin m → ℕ) ≃
      (Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν × TauCeti.BoundedSSYT m ν) :=
  ({ toFun := fun A ↦ ⟨⊥, A, default, default⟩
     invFun := fun x ↦ x.2.1
     left_inv := fun _ ↦ rfl
     right_inv := fun ⟨μ, A, S, T⟩ ↦ by
       have hμ : μ = ⊥ := le_bot_iff.mp S.1.le
       subst hμ; rw [Subsingleton.elim S default, Subsingleton.elim T default] } :
      (Fin n → Fin m → ℕ) ≃ Σ μ, (Fin n → Fin m → ℕ) ×
        TauCeti.BoundedSkewSSYT n μ ⊥ × TauCeti.BoundedSkewSSYT m μ ⊥).trans <|
    (skewRSKEquiv F n m ⊥ ⊥).trans <| Equiv.sigmaCongrRight fun ν ↦
      Equiv.prodCongr (TauCeti.BoundedSkewSSYT.botEquiv n ν) (TauCeti.BoundedSkewSSYT.botEquiv m ν)

/-- Rectangular dual `RSK^*_{F^*_•}` bijection between `n × m` `{0,1}`-matrices and same-shape
pairs `(P, Q)` where `P` is a bounded SSYT and `Q` is a bounded dual SSYT (`Section 2.3`). -/
noncomputable def dualRskEquiv (Fstar : LocalDualGrowthRules) (n m : ℕ) :
    {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} ≃
      (Σ ν : YoungDiagram, TauCeti.BoundedSSYT n ν × YoungDiagram.BoundedDualSSYT m ν) :=
  ({ toFun := fun B ↦ ⟨⊥, B, default, default⟩
     invFun := fun x ↦ x.2.1
     left_inv := fun _ ↦ rfl
     right_inv := fun ⟨μ, B, S, T⟩ ↦ by
       have hμ : μ = ⊥ := le_bot_iff.mp S.1.le
       subst hμ; rw [Subsingleton.elim S default, Subsingleton.elim T default] } :
      {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} ≃
        Σ μ, {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1} ×
          TauCeti.BoundedSkewSSYT n μ ⊥ × YoungDiagram.BoundedSkewDualSSYT m μ ⊥).trans <|
    (skewDualRSKEquiv Fstar n m ⊥ ⊥).trans <| Equiv.sigmaCongrRight fun ν ↦
      Equiv.prodCongr (TauCeti.BoundedSkewSSYT.botEquiv n ν)
        (YoungDiagram.BoundedSkewDualSSYT.botEquiv m ν)

theorem rskEquiv_def (F : LocalGrowthRules) (n m : ℕ) (A : Fin n → Fin m → ℕ) :
    rskEquiv F n m A = let z := skewRSKEquiv F n m ⊥ ⊥ ⟨⊥, A, default, default⟩
      ⟨z.1, (TauCeti.BoundedSkewSSYT.botEquiv n z.1 z.2.1,
        TauCeti.BoundedSkewSSYT.botEquiv m z.1 z.2.2)⟩ := by rfl

theorem dualRskEquiv_def (Fstar : LocalDualGrowthRules) (n m : ℕ)
    (B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1}) : dualRskEquiv Fstar n m B =
      let z := skewDualRSKEquiv Fstar n m ⊥ ⊥ ⟨⊥, B, default, default⟩
      ⟨z.1, (TauCeti.BoundedSkewSSYT.botEquiv n z.1 z.2.1,
        YoungDiagram.BoundedSkewDualSSYT.botEquiv m z.1 z.2.2)⟩ := by rfl

/-- Insertion tableau weight preservation for `skewRSKEquiv`. -/
theorem weight_skewRSKEquiv_fst (F : LocalGrowthRules) {n m : ℕ} {μ lam rho : YoungDiagram}
    (A : Fin n → Fin m → ℕ) (S : TauCeti.BoundedSkewSSYT n μ lam)
    (T : TauCeti.BoundedSkewSSYT m μ rho) (i : Fin n) :
    (skewRSKEquiv F n m lam rho ⟨μ, A, S, T⟩).2.1.weight i = S.weight i + ∑ j : Fin m, A i j := by
  have ⟨hG, hL, _⟩ := skewRSKDiagram_spec F A S T
  refine (YoungDiagram.weight_horizontalChainEquivBoundedSkewSSYT _ i).trans ?_
  change (skewRSKDiagram F A S T i.succ (Fin.last m)).card -
      (skewRSKDiagram F A S T i.castSucc (Fin.last m)).card = _
  rw [(primalGridRule F).isGrid_col_card_diff (primal_isGrid_iff.mpr hG) i,
    hL i.succ, hL i.castSucc, ← YoungDiagram.weight_eq_card_sub_horizontalChain]

/-- Recording tableau weight preservation for `skewRSKEquiv`. -/
theorem weight_skewRSKEquiv_snd (F : LocalGrowthRules) {n m : ℕ} {μ lam rho : YoungDiagram}
    (A : Fin n → Fin m → ℕ) (S : TauCeti.BoundedSkewSSYT n μ lam)
    (T : TauCeti.BoundedSkewSSYT m μ rho) (j : Fin m) :
    (skewRSKEquiv F n m lam rho ⟨μ, A, S, T⟩).2.2.weight j = T.weight j + ∑ i : Fin n, A i j := by
  have ⟨hG, _, hT, _⟩ := skewRSKDiagram_spec F A S T
  refine (YoungDiagram.weight_horizontalChainEquivBoundedSkewSSYT _ j).trans ?_
  change (skewRSKDiagram F A S T (Fin.last n) j.succ).card -
      (skewRSKDiagram F A S T (Fin.last n) j.castSucc).card = _
  rw [(primalGridRule F).isGrid_row_card_diff (primal_isGrid_iff.mpr hG) j,
    hT j.succ, hT j.castSucc, ← YoungDiagram.weight_eq_card_sub_horizontalChain]

/-- Insertion tableau weight preservation for `skewDualRSKEquiv`. -/
theorem weight_skewDualRSKEquiv_fst (Fstar : LocalDualGrowthRules) {n m : ℕ}
    {μ lam rho : YoungDiagram} (B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1})
    (S : TauCeti.BoundedSkewSSYT n μ lam) (T : YoungDiagram.BoundedSkewDualSSYT m μ rho)
    (i : Fin n) :
    (skewDualRSKEquiv Fstar n m lam rho ⟨μ, B, S, T⟩).2.1.weight i =
      S.weight i + ∑ j : Fin m, B.1 i j := by
  have ⟨hG, hL, _⟩ := skewDualRSKDiagram_spec Fstar B S T
  refine (YoungDiagram.weight_horizontalChainEquivBoundedSkewSSYT _ i).trans ?_
  change (skewDualRSKDiagram Fstar B S T i.succ (Fin.last m)).card -
      (skewDualRSKDiagram Fstar B S T i.castSucc (Fin.last m)).card = _
  rw [(dualGridRule Fstar).isGrid_col_card_diff (dual_isGrid_iff.mpr hG) i,
    hL i.succ, hL i.castSucc, ← YoungDiagram.weight_eq_card_sub_horizontalChain]

/-- Recording dual tableau weight preservation for `skewDualRSKEquiv`. -/
theorem weight_skewDualRSKEquiv_snd (Fstar : LocalDualGrowthRules) {n m : ℕ}
    {μ lam rho : YoungDiagram} (B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1})
    (S : TauCeti.BoundedSkewSSYT n μ lam) (T : YoungDiagram.BoundedSkewDualSSYT m μ rho)
    (j : Fin m) :
    (skewDualRSKEquiv Fstar n m lam rho ⟨μ, B, S, T⟩).2.2.weight j =
      T.weight j + ∑ i : Fin n, B.1 i j := by
  have ⟨hG, _, hT, _⟩ := skewDualRSKDiagram_spec Fstar B S T
  refine (YoungDiagram.weight_verticalChainEquivBoundedSkewDualSSYT _ j).trans ?_
  change (skewDualRSKDiagram Fstar B S T (Fin.last n) j.succ).card -
      (skewDualRSKDiagram Fstar B S T (Fin.last n) j.castSucc).card = _
  rw [(dualGridRule Fstar).isGrid_row_card_diff (dual_isGrid_iff.mpr hG) j,
    hT j.succ, hT j.castSucc, ← YoungDiagram.weight_eq_card_sub_verticalChain]

private theorem default_skew_weight (n : ℕ) (i : Fin n) :
    (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥).weight i = 0 := by
  rw [TauCeti.BoundedSkewSSYT.weight_apply, TauCeti.SkewSemistandardYoungTableau.content_apply]
  simp

private theorem default_skewDual_weight (m : ℕ) (j : Fin m) :
    (default : YoungDiagram.BoundedSkewDualSSYT m ⊥ ⊥).weight j = 0 := by
  rw [YoungDiagram.weight_eq_card_sub_verticalChain]
  have hbot : ∀ k, ((YoungDiagram.verticalChainEquivBoundedSkewDualSSYT m ⊥ ⊥).symm
      default).1 k = ⊥ := fun k ↦ by
    ext ⟨r, c⟩; simp [YoungDiagram.mem_verticalChainEquivBoundedSkewDualSSYT_symm_apply]
  rw [hbot j.succ, hbot j.castSucc, card_bot_yd]

/-- Insertion tableau weight preservation for rectangular `rskEquiv`. -/
theorem weight_rskEquiv_fst (F : LocalGrowthRules) {n m : ℕ} (A : Fin n → Fin m → ℕ) (i : Fin n) :
    (rskEquiv F n m A).2.1.weight i = ∑ j : Fin m, A i j :=
  (DFunLike.congr_fun (TauCeti.BoundedSkewSSYT.weight_botEquiv
      (skewRSKEquiv F n m ⊥ ⊥ ⟨⊥, A, default, default⟩).2.1) i).trans <| by
    rw [weight_skewRSKEquiv_fst, default_skew_weight, zero_add]

/-- Recording tableau weight preservation for rectangular `rskEquiv`. -/
theorem weight_rskEquiv_snd (F : LocalGrowthRules) {n m : ℕ} (A : Fin n → Fin m → ℕ) (j : Fin m) :
    (rskEquiv F n m A).2.2.weight j = ∑ i : Fin n, A i j :=
  (DFunLike.congr_fun (TauCeti.BoundedSkewSSYT.weight_botEquiv
      (skewRSKEquiv F n m ⊥ ⊥ ⟨⊥, A, default, default⟩).2.2) j).trans <| by
    rw [weight_skewRSKEquiv_snd, default_skew_weight, zero_add]

/-- Insertion tableau weight preservation for rectangular `dualRskEquiv`. -/
theorem weight_dualRskEquiv_fst (Fstar : LocalDualGrowthRules) {n m : ℕ}
    (B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1}) (i : Fin n) :
    (dualRskEquiv Fstar n m B).2.1.weight i = ∑ j : Fin m, B.1 i j :=
  (DFunLike.congr_fun (TauCeti.BoundedSkewSSYT.weight_botEquiv
      (skewDualRSKEquiv Fstar n m ⊥ ⊥ ⟨⊥, B, default, default⟩).2.1) i).trans <| by
    rw [weight_skewDualRSKEquiv_fst, default_skew_weight, zero_add]

/-- Recording dual tableau weight preservation for rectangular `dualRskEquiv`. -/
theorem weight_dualRskEquiv_snd (Fstar : LocalDualGrowthRules) {n m : ℕ}
    (B : {B : Fin n → Fin m → ℕ // ∀ i j, B i j ≤ 1}) (j : Fin m) :
    (dualRskEquiv Fstar n m B).2.2.weight j = ∑ i : Fin n, B.1 i j :=
  (DFunLike.congr_fun (YoungDiagram.BoundedSkewDualSSYT.weight_botEquiv
      (skewDualRSKEquiv Fstar n m ⊥ ⊥ ⟨⊥, B, default, default⟩).2.2) j).trans <| by
    rw [weight_skewDualRSKEquiv_snd, default_skewDual_weight, zero_add]

/-! ### Symmetry for Symmetric Local Growth Rules (`Remark 2.12`) -/

private theorem isLocalGrowthSquare_comm {F : LocalGrowthRules} (hF : F.IsSymmetric)
    {μ rho lam ν : YoungDiagram} {a : ℕ} (h : IsLocalGrowthSquare F μ rho lam ν a) :
    IsLocalGrowthSquare F μ lam rho ν a := by
  rcases h with ⟨hμ, rfl⟩
  have hμ' : μ ∈ downSetUpTo rho lam ((rho ⊓ lam).card - μ.card + a) := by
    rw [inf_comm]; exact mem_downSetUpTo_comm.mp hμ
  refine ⟨hμ', ?_⟩
  have heq : ∀ k (_ : k = (lam ⊓ rho).card - μ.card + a)
      (h1 : μ ∈ downSetUpTo lam rho ((lam ⊓ rho).card - μ.card + a))
      (h2 : μ ∈ downSetUpTo rho lam k),
      (F.rule lam rho _ ⟨μ, h1⟩).1 = (F.rule rho lam k ⟨μ, h2⟩).1 := by
    rintro _ rfl h1 h2; exact hF.apply_eq lam rho _ μ h1 h2
  exact heq _ (by rw [inf_comm]) hμ hμ'

private theorem isGrowthDiagram_transpose_imp {F : LocalGrowthRules} (hF : F.IsSymmetric)
    {n m : ℕ} {A : Fin n → Fin m → ℕ} {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram}
    (h : IsGrowthDiagram F A Λ) :
    IsGrowthDiagram F (fun j i ↦ A i j) (fun i j ↦ Λ j i) := by
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i j ↦ h.1.2.2.2.1 j i, fun i j ↦ h.1.2.2.1 j i,
      fun i j ↦ ?_⟩, fun j i ↦ isLocalGrowthSquare_comm hF (h.2 i j)⟩
  have hc := h.1.2.2.2.2 j i; dsimp only at hc ⊢; rw [Finset.sum_comm]
  have hsum : (∑ y : Fin n, ∑ x : Fin m, if x.1 < i.1 ∧ y.1 < j.1 then A y x else 0) =
      ∑ a : Fin n, ∑ b : Fin m, if a.1 < j.1 ∧ b.1 < i.1 then A a b else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [and_comm]
  rw [hsum]; omega

/-- Transpose invariance of `F`-growth diagrams when `F` is symmetric (`Remark 2.12`). -/
theorem isGrowthDiagram_transpose_iff {F : LocalGrowthRules} (hF : F.IsSymmetric) {n m : ℕ}
    {A : Fin n → Fin m → ℕ} {Λ : Fin (n + 1) → Fin (m + 1) → YoungDiagram} :
    IsGrowthDiagram F (fun j i ↦ A i j) (fun i j ↦ Λ j i) ↔ IsGrowthDiagram F A Λ :=
  ⟨fun h ↦ isGrowthDiagram_transpose_imp hF h, fun h ↦ isGrowthDiagram_transpose_imp hF h⟩

/-- Symmetry of skew `RSK_{F_•}` under matrix transpose and swapping `(S, T)` for symmetric `F`
(`Remark 2.12`). -/
theorem skewRSKEquiv_transpose {F : LocalGrowthRules} (hF : F.IsSymmetric) (n m : ℕ)
    (lam rho μ : YoungDiagram) (A : Fin n → Fin m → ℕ)
    (S : TauCeti.BoundedSkewSSYT n μ lam) (T : TauCeti.BoundedSkewSSYT m μ rho) :
    skewRSKEquiv F m n rho lam ⟨μ, fun j i ↦ A i j, T, S⟩ =
      ⟨(skewRSKEquiv F n m lam rho ⟨μ, A, S, T⟩).1,
        ((skewRSKEquiv F n m lam rho ⟨μ, A, S, T⟩).2.2,
         (skewRSKEquiv F n m lam rho ⟨μ, A, S, T⟩).2.1)⟩ := by
  have ⟨hG1, hL1, hT1, hν1, hP1, hQ1⟩ := skewRSKDiagram_spec F A S T
  have ⟨hG2, hL2, hT2, hν2, hP2, hQ2⟩ := skewRSKDiagram_spec F (fun j i ↦ A i j) T S
  set Λ₁ := skewRSKDiagram F A S T
  set Λ₂ := skewRSKDiagram F (fun j i ↦ A i j) T S
  have hΛ : Λ₂ = fun i j ↦ Λ₁ j i :=
    isGrowthDiagram_unique_of_top_left hG2 ((isGrowthDiagram_transpose_iff hF).mpr hG1)
      (fun j ↦ (hL2 j).trans (hT1 j).symm) (fun i ↦ (hT2 i).trans (hL1 i).symm)
  have hν : (skewRSKEquiv F m n rho lam ⟨μ, fun j i ↦ A i j, T, S⟩).1 =
      (skewRSKEquiv F n m lam rho ⟨μ, A, S, T⟩).1 := by rw [hν2, hν1, hΛ]
  have hP := hP2 fun j ↦ by rw [hΛ]; exact hG1.1.2.2.2.1 (Fin.last n) j
  have hQ := hQ2 fun i ↦ by rw [hΛ]; exact hG1.1.2.2.1 i (Fin.last m)
  have hP1' := hP1 fun i ↦ hG1.1.2.2.1 i (Fin.last m)
  have hQ1' := hQ1 fun j ↦ hG1.1.2.2.2.1 (Fin.last n) j
  have h1 : ∀ r c, (skewRSKEquiv F m n rho lam ⟨μ, fun j i ↦ A i j, T, S⟩).2.1.1 r c =
      (skewRSKEquiv F n m lam rho ⟨μ, A, S, T⟩).2.2.1 r c := fun r c ↦ by
    rw [hP.1 r c, hQ1'.1 r c, readP_apply, readQ_apply]; simp only [hΛ]
  have h2 : ∀ r c, (skewRSKEquiv F m n rho lam ⟨μ, fun j i ↦ A i j, T, S⟩).2.2.1 r c =
      (skewRSKEquiv F n m lam rho ⟨μ, A, S, T⟩).2.1.1 r c := fun r c ↦ by
    rw [hQ.1 r c, hP1'.1 r c, readQ_apply, readP_apply]; simp only [hΛ]
  generalize h1_pair : skewRSKEquiv F m n rho lam ⟨μ, fun j i ↦ A i j, T, S⟩ = z₂ at hν h1 h2
  generalize h2_pair : skewRSKEquiv F n m lam rho ⟨μ, A, S, T⟩ = z₁ at hν h1 h2
  rcases z₂ with ⟨ν₂, P₂, Q₂⟩; rcases z₁ with ⟨ν₁, P₁, Q₁⟩
  dsimp only at hν h1 h2; subst hν
  congr 1; exact Prod.ext (TauCeti.BoundedSkewSSYT.ext fun r c _ ↦ h1 r c)
    (TauCeti.BoundedSkewSSYT.ext fun r c _ ↦ h2 r c)

/-- Symmetry of rectangular `RSK_{F_•}` under matrix transpose for symmetric `F`
(`Remark 2.12`, Equation `(23)`). -/
theorem rskEquiv_transpose {F : LocalGrowthRules} (hF : F.IsSymmetric) (n m : ℕ)
    (A : Fin n → Fin m → ℕ) :
    rskEquiv F m n (fun j i ↦ A i j) =
      ⟨(rskEquiv F n m A).1, ((rskEquiv F n m A).2.2, (rskEquiv F n m A).2.1)⟩ :=
  congrArg (fun z : Σ ν, TauCeti.BoundedSkewSSYT m ⊥ ν × TauCeti.BoundedSkewSSYT n ⊥ ν ↦
    (⟨z.1, (TauCeti.BoundedSkewSSYT.botEquiv m z.1 z.2.1,
      TauCeti.BoundedSkewSSYT.botEquiv n z.1 z.2.2)⟩ :
      Σ ν, TauCeti.BoundedSSYT m ν × TauCeti.BoundedSSYT n ν))
    (skewRSKEquiv_transpose hF n m ⊥ ⊥ ⊥ A default default)

end Papers.arxiv_2404_04014
