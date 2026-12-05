module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2403_16243.CornerSets
public import Papers.arxiv_2403_16243.Corners
public import Papers.arxiv_2403_16243.GrowthDiagrams
public import Papers.arxiv_2403_16243.MacdonaldWeights
public import Papers.arxiv_2403_16243.Operators
public import Papers.arxiv_2403_16243.ProbDefs
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.VerticalStrip

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import TauCeti.Combinatorics.Young.SemistandardTableau

/-!
# Local Dual Growth Rules, `RSK*_F`, and Symmetry

This module formalizes Section 2.3 of Frieden and Schreier-Aigner (`arXiv:2403.16243`),
building on `GrowthDiagrams.lean`, under standard Lean axioms:

- `BoundedSSYTPair m n` and its involution `swapPair` / `swapEquiv`.
- `LocalDualGrowthRule` (Definition 2.8), `IsRuleGrowthDiagram`, transpose rules
  `LocalDualGrowthRule.transpose` (eq. (2.8)), and the concrete rules `rowLocalRule` and
  `colLocalRule`.
- Forward existence and uniqueness (`ruleGrowthOfMatrix`, `ruleGrowth_unique_of_matrix`) and
  backward reconstruction (`ruleGrowthFromPair`, eq. (2.7)), yielding `rskStarEquiv F :
  BoolMatrix m n ≃ BoundedSSYTPair m n` and the transposition symmetry (eq. (2.9)).
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators
open Finset

/-- Local decidable equality on `YoungDiagram`. -/
local instance instDecidableEqYDGR : DecidableEq YoungDiagram := decidableEqYD

/-! ### Tableau pairs and projections -/

/-- A family of `m × n` tableau pairs `(P, Q)` of common shape `λ ⊆ (m^n)`. -/
abbrev BoundedSSYTPair (m n : ℕ) : Type :=
  Σ lam : {d : YoungDiagram // d ∈ subDiagrams (rectDiagram m n)},
    TauCeti.BoundedSSYT m lam.1 × TauCeti.BoundedSSYT n lam.1.transpose

namespace BoundedSSYTPair

theorem transpose_le_rect {m n : ℕ} {d : YoungDiagram} (h : d ≤ rectDiagram m n) :
    d.transpose ≤ rectDiagram n m := by
  rw [le_rectDiagram_iff] at h ⊢
  exact ⟨by simpa only [YoungDiagram.colLen_transpose] using h.2,
    by simpa only [YoungDiagram.rowLen_transpose] using h.1⟩

/-- Swap `(P, Q)` to `(Q', P')` under transposition `(m, n) ↦ (n, m)`. -/
def swapPair {m n : ℕ} (PQ : BoundedSSYTPair m n) : BoundedSSYTPair n m :=
  ⟨⟨PQ.1.1.transpose, mem_subDiagrams.mpr (transpose_le_rect (mem_subDiagrams.mp PQ.1.2))⟩,
   PQ.2.2,
   cast (congrArg (TauCeti.BoundedSSYT m)
     (YoungDiagram.transpose_transpose PQ.1.1).symm) PQ.2.1⟩

theorem swapPair_def {m n : ℕ} (PQ : BoundedSSYTPair m n) :
    swapPair PQ =
      ⟨⟨PQ.1.1.transpose, mem_subDiagrams.mpr (transpose_le_rect (mem_subDiagrams.mp PQ.1.2))⟩,
       PQ.2.2,
       cast (congrArg (TauCeti.BoundedSSYT m)
         (YoungDiagram.transpose_transpose PQ.1.1).symm) PQ.2.1⟩ :=
  (rfl)

/-- Extensionality for `BoundedSSYTPair`: equality of underlying shapes and tableau entries. -/
theorem sigma_pair_ext {m n : ℕ}
    {d₁ d₂ : {d : YoungDiagram // d ∈ subDiagrams (rectDiagram m n)}}
    (hd : d₁.1 = d₂.1)
    {P₁ : TauCeti.BoundedSSYT m d₁.1} {Q₁ : TauCeti.BoundedSSYT n d₁.1.transpose}
    {P₂ : TauCeti.BoundedSSYT m d₂.1} {Q₂ : TauCeti.BoundedSSYT n d₂.1.transpose}
    (hP : ∀ r c, P₁.1 r c = P₂.1 r c) (hQ : ∀ r c, Q₁.1 r c = Q₂.1 r c) :
    (⟨d₁, P₁, Q₁⟩ : BoundedSSYTPair m n) = ⟨d₂, P₂, Q₂⟩ := by
  rcases d₁ with ⟨l₁, hl₁⟩
  rcases d₂ with ⟨l₂, hl₂⟩
  dsimp only at hd
  subst hd
  congr 1
  ext1
  · exact Subtype.ext (SemistandardYoungTableau.ext hP)
  · exact Subtype.ext (SemistandardYoungTableau.ext hQ)

@[simp]
theorem swapPair_swapPair {m n : ℕ} (PQ : BoundedSSYTPair m n) :
    swapPair (swapPair PQ) = PQ := by
  rcases PQ with ⟨⟨lam, hlam⟩, P, Q⟩
  refine sigma_pair_ext (YoungDiagram.transpose_transpose lam) (fun r c ↦ ?_) (fun r c ↦ ?_)
  · exact boundedSSYT_cast_val (YoungDiagram.transpose_transpose lam).symm P r c
  · exact boundedSSYT_cast_val (congrArg YoungDiagram.transpose
      (YoungDiagram.transpose_transpose lam)).symm Q r c

/-- Equivalence `BoundedSSYTPair m n ≃ BoundedSSYTPair n m` swapping `(P, Q)` to `(Q', P')`. -/
def swapEquiv (m n : ℕ) : BoundedSSYTPair m n ≃ BoundedSSYTPair n m where
  toFun := swapPair
  invFun := swapPair
  left_inv := swapPair_swapPair
  right_inv := swapPair_swapPair

end BoundedSSYTPair

/-- Project a `DualGrowth A` to its boundary pair `(P(Λ), Q(Λ))` in `BoundedSSYTPair m n`. -/
def DualGrowth.toPair {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) : BoundedSSYTPair m n :=
  ⟨⟨Λ.toShape, mem_subDiagrams.mpr Λ.toShape_le_rect⟩, Λ.toP, Λ.toQ⟩

theorem DualGrowth.toPair_def {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) :
    Λ.toPair = ⟨⟨Λ.toShape, mem_subDiagrams.mpr Λ.toShape_le_rect⟩, Λ.toP, Λ.toQ⟩ :=
  (rfl)

theorem DualGrowth.toPair_transpose {m n : ℕ} {A : BoolMatrix m n} (Λ : DualGrowth A) :
    Λ.transpose.toPair = BoundedSSYTPair.swapPair Λ.toPair := by
  refine BoundedSSYTPair.sigma_pair_ext (DualGrowth.transpose_toShape Λ)
    (fun r c ↦ ?_) (fun r c ↦ ?_)
  · rw [DualGrowth.toP_transpose, boundedSSYT_cast_val (DualGrowth.transpose_toShape Λ).symm]
    rfl
  · change Λ.transpose.toQ.1 r c =
      (cast (congrArg (TauCeti.BoundedSSYT m)
        (YoungDiagram.transpose_transpose Λ.toShape).symm) Λ.toP).1 r c
    rw [DualGrowth.toQ_transpose,
      boundedSSYT_cast_val (congrArg YoungDiagram.transpose (DualGrowth.transpose_toShape Λ).symm),
      boundedSSYT_cast_val (YoungDiagram.transpose_transpose Λ.toShape).symm]

/-! ### Local dual growth rules and transposition (Definition 2.8) -/

/-- **Definition 2.8**: A family of local dual growth rules assigns a bijection
`F_{λ, ρ, k} : 𝒟^k(λ, ρ) ∪ 𝒟^{k-1}(λ, ρ) ≃ 𝒰^k(λ, ρ)` for every ordered pair of partitions
`(λ, ρ)` and every `k : ℕ`. -/
structure LocalDualGrowthRule where
  /-- Local bijection `F_{λ, ρ, k}`. -/
  rule : ∀ (lam rho : YoungDiagram) (k : ℕ),
    {mu : YoungDiagram // mu ∈ DSetUnion lam rho k} ≃
      {nu : YoungDiagram // nu ∈ USet lam rho k}

/-- **Definition 2.8**: A dual growth `Λ` is an `F`-dual growth diagram when every square `(i, j)`
satisfies `Λ_{i+1,j+1} = F_{Λ_{i+1,j}, Λ_{i,j+1}, k}(Λ_{i,j})` where `k = Λ.squareK i j`. -/
def IsRuleGrowthDiagram (F : LocalDualGrowthRule) {m n : ℕ} {A : BoolMatrix m n}
    (Λ : DualGrowth A) : Prop :=
  ∀ (i : Fin m) (j : Fin n),
    Λ.grid i.succ j.succ =
      (F.rule (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ) (Λ.squareK i j)
        ⟨Λ.grid i.castSucc j.castSucc, Λ.mem_DSetUnion_square i j⟩).1

/-- Defining characterization of `IsRuleGrowthDiagram`. -/
theorem isRuleGrowthDiagram_iff (F : LocalDualGrowthRule) {m n : ℕ} {A : BoolMatrix m n}
    (Λ : DualGrowth A) :
    IsRuleGrowthDiagram F Λ ↔
      ∀ (i : Fin m) (j : Fin n),
        Λ.grid i.succ j.succ =
          (F.rule (Λ.grid i.succ j.castSucc) (Λ.grid i.castSucc j.succ) (Λ.squareK i j)
            ⟨Λ.grid i.castSucc j.castSucc, Λ.mem_DSetUnion_square i j⟩).1 :=
  Iff.rfl

private def transposeRuleMap (F : LocalDualGrowthRule) (rho lam : YoungDiagram) (k : ℕ) :
    {mu : YoungDiagram // mu ∈ DSetUnion rho lam k} ≃
      {nu : YoungDiagram // nu ∈ USet rho lam k} :=
  let eD : {mu // mu ∈ DSetUnion rho lam k} ≃
      {mu' // mu' ∈ DSetUnion lam.transpose rho.transpose k} :=
    { toFun := fun mu ↦ ⟨mu.1.transpose, mem_DSetUnion_transpose.mpr mu.2⟩
      invFun := fun mu' ↦ ⟨mu'.1.transpose, by
        have h := mem_DSetUnion_transpose.mpr mu'.2
        rwa [YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose] at h⟩
      left_inv := fun mu ↦ Subtype.ext (YoungDiagram.transpose_transpose mu.1)
      right_inv := fun mu' ↦ Subtype.ext (YoungDiagram.transpose_transpose mu'.1) }
  let eU : {nu' // nu' ∈ USet lam.transpose rho.transpose k} ≃
      {nu // nu ∈ USet rho lam k} :=
    { toFun := fun nu' ↦ ⟨nu'.1.transpose, by
        have h := mem_USet_transpose.mpr nu'.2
        rwa [YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose] at h⟩
      invFun := fun nu ↦ ⟨nu.1.transpose, mem_USet_transpose.mpr nu.2⟩
      left_inv := fun nu' ↦ Subtype.ext (YoungDiagram.transpose_transpose nu'.1)
      right_inv := fun nu ↦ Subtype.ext (YoungDiagram.transpose_transpose nu.1) }
  eD.trans ((F.rule lam.transpose rho.transpose k).trans eU)

/-- Transpose of a local dual growth rule (eq. (2.8)):
`F'_{ρ', λ', k}(μ') = ν' ↔ F_{λ, ρ, k}(μ) = ν`. -/
def LocalDualGrowthRule.transpose (F : LocalDualGrowthRule) : LocalDualGrowthRule where
  rule := transposeRuleMap F

theorem LocalDualGrowthRule.transpose_rule_apply (F : LocalDualGrowthRule)
    (rho lam : YoungDiagram) (k : ℕ) (mu : {mu // mu ∈ DSetUnion rho lam k}) :
    (F.transpose.rule rho lam k mu).1 =
      (F.rule lam.transpose rho.transpose k
        ⟨mu.1.transpose, mem_DSetUnion_transpose.mpr mu.2⟩).1.transpose :=
  (rfl)

theorem LocalDualGrowthRule.transpose_rule_symm_apply (F : LocalDualGrowthRule)
    (rho lam : YoungDiagram) (k : ℕ) (nu : {nu // nu ∈ USet rho lam k}) :
    ((F.transpose.rule rho lam k).symm nu).1 =
      ((F.rule lam.transpose rho.transpose k).symm
        ⟨nu.1.transpose, mem_USet_transpose.mpr nu.2⟩).1.transpose :=
  (rfl)

/-- The dual row insertion local growth rule `F^{row}`. -/
def rowLocalRule : LocalDualGrowthRule where
  rule := rowRule

/-- The dual column insertion local growth rule `F^{col}`. -/
def colLocalRule : LocalDualGrowthRule where
  rule := colRule

@[simp]
theorem rowLocalRule_rule : rowLocalRule.rule = rowRule :=
  (rfl)

@[simp]
theorem colLocalRule_rule : colLocalRule.rule = colRule :=
  (rfl)

theorem rule_congr_val (F : LocalDualGrowthRule) {lam₁ lam₂ rho₁ rho₂ : YoungDiagram}
    (hl : lam₁ = lam₂) (hr : rho₁ = rho₂) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {mu₁ : {m // m ∈ DSetUnion lam₁ rho₁ k₁}} {mu₂ : {m // m ∈ DSetUnion lam₂ rho₂ k₂}}
    (hm : mu₁.1 = mu₂.1) :
    (F.rule lam₁ rho₁ k₁ mu₁).1 = (F.rule lam₂ rho₂ k₂ mu₂).1 := by
  subst hl; subst hr; subst hk
  exact congrArg Subtype.val (congrArg (F.rule _ _ _) (Subtype.ext hm))

theorem rule_symm_congr_val (F : LocalDualGrowthRule) {lam₁ lam₂ rho₁ rho₂ : YoungDiagram}
    (hl : lam₁ = lam₂) (hr : rho₁ = rho₂) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {nu₁ : {n // n ∈ USet lam₁ rho₁ k₁}} {nu₂ : {n // n ∈ USet lam₂ rho₂ k₂}}
    (hn : nu₁.1 = nu₂.1) :
    ((F.rule lam₁ rho₁ k₁).symm nu₁).1 = ((F.rule lam₂ rho₂ k₂).symm nu₂).1 := by
  subst hl; subst hr; subst hk
  exact congrArg Subtype.val (congrArg (F.rule _ _ _).symm (Subtype.ext hn))

theorem rowLocalRule_transpose_apply (rho lam : YoungDiagram) (k : ℕ)
    (mu : {m // m ∈ DSetUnion rho lam k}) :
    (rowLocalRule.transpose.rule rho lam k mu).1 = (colLocalRule.rule rho lam k mu).1 := by
  rw [LocalDualGrowthRule.transpose_rule_apply]
  change (rowRule lam.transpose rho.transpose k
    ⟨mu.1.transpose, mem_DSetUnion_transpose.mpr mu.2⟩).1.transpose = (colRule rho lam k mu).1
  rw [← colRule_transpose_eq_rowRule rho lam k mu, YoungDiagram.transpose_transpose]

theorem colLocalRule_transpose_apply (rho lam : YoungDiagram) (k : ℕ)
    (mu : {m // m ∈ DSetUnion rho lam k}) :
    (colLocalRule.transpose.rule rho lam k mu).1 = (rowLocalRule.rule rho lam k mu).1 := by
  rw [LocalDualGrowthRule.transpose_rule_apply]
  change (colRule lam.transpose rho.transpose k
    ⟨mu.1.transpose, mem_DSetUnion_transpose.mpr mu.2⟩).1.transpose = (rowRule rho lam k mu).1
  rw [← rowRule_transpose_eq_colRule rho lam k mu, YoungDiagram.transpose_transpose]

/-! #### Simple non-dependent vector prepend / append helpers -/

private def vSnoc {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) (x : α) : Fin (k + 2) → α :=
  Fin.snoc (α := fun _ ↦ α) f x

private theorem vSnoc_castSucc {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) (x : α)
    (i : Fin (k + 1)) : vSnoc f x i.castSucc = f i :=
  Fin.snoc_castSucc (α := fun _ ↦ α) x f i

private theorem vSnoc_last {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) (x : α) :
    vSnoc f x (Fin.last (k + 1)) = x :=
  Fin.snoc_last (α := fun _ ↦ α) x f

private def vCons {α : Type*} {k : ℕ} (x : α) (f : Fin k → α) : Fin (k + 1) → α :=
  Fin.cons (α := fun _ ↦ α) x f

private theorem vCons_zero {α : Type*} {k : ℕ} (x : α) (f : Fin k → α) :
    vCons x f 0 = x :=
  Fin.cons_zero (α := fun _ ↦ α) x f

private theorem vCons_succ {α : Type*} {k : ℕ} (x : α) (f : Fin k → α) (i : Fin k) :
    vCons x f i.succ = f i :=
  Fin.cons_succ (α := fun _ ↦ α) x f i

/-! #### Forward existence and uniqueness of `F`-dual growth diagrams -/

private theorem card_bot_yd : (⊥ : YoungDiagram).card = 0 := by
  simp [YoungDiagram.card]

/-- Single-square forward step using a local dual growth rule `F`. -/
def forwardSquare (F : LocalDualGrowthRule) (lam rho mu : YoungDiagram)
    (h1 : lam.InterlacedBy mu) (h2 : rho.IsVerticalStrip mu) (a : Bool) :
    {nu : YoungDiagram //
      nu.IsVerticalStrip lam ∧ nu.InterlacedBy rho ∧
        nu.card + mu.card = lam.card + rho.card + (if a then 1 else 0) ∧
        ∃ (k : ℕ) (hk : mu ∈ DSetUnion lam rho k),
          nu = (F.rule lam rho k ⟨mu, hk⟩).1 ∧
            k = ((lam ⊓ rho).cells \ mu.cells).card + (if a then 1 else 0)} := by
  set k := ((lam ⊓ rho).cells \ mu.cells).card + (if a then 1 else 0) with hk_def
  have hmu_D : mu ∈ DSetUnion lam rho k := by
    rw [mem_DSetUnion]
    by_cases ha_i : a = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_i h)] at hk_def
      right
      refine ⟨by omega, mem_DSet.mpr ⟨h1, h2, by omega⟩⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha_i)] at hk_def
      left
      exact mem_DSet.mpr ⟨h1, h2, by omega⟩
  set nu := (F.rule lam rho k ⟨mu, hmu_D⟩).1
  have hnu_U := mem_USet.mp (F.rule lam rho k ⟨mu, hmu_D⟩).2
  have hsup : lam ⊔ rho ≤ nu := sup_le hnu_U.1.le hnu_U.2.1.le
  have hinf : mu ≤ lam ⊓ rho := le_inf h1.le h2.le
  have hsup_inf : (lam ⊔ rho).card + (lam ⊓ rho).card = lam.card + rho.card := by
    change (lam.cells ∪ rho.cells).card + (lam.cells ∩ rho.cells).card =
      lam.cells.card + rho.cells.card
    exact Finset.card_union_add_card_inter lam.cells rho.cells
  have hk_nu : nu.card - (lam ⊔ rho).card = k := by
    rw [← hnu_U.2.2, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hsup)]
  have hk_mu : ((lam ⊓ rho).cells \ mu.cells).card = (lam ⊓ rho).card - mu.card :=
    Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinf)
  have hle_sup : (lam ⊔ rho).card ≤ nu.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hsup)
  have hle_inf : mu.card ≤ (lam ⊓ rho).card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinf)
  exact ⟨nu, hnu_U.1, hnu_U.2.1, by omega, k, hmu_D, rfl, rfl⟩

/-- Single-row forward extension built via `vSnoc`. -/
private def forwardRowAux (F : LocalDualGrowthRule) {n : ℕ} (top : Fin (n + 1) → YoungDiagram)
    (ht0 : top 0 = ⊥) (htvert : ∀ j : Fin n, (top j.succ).IsVerticalStrip (top j.castSucc))
    (rowA : Fin n → Bool) (topCnt : Fin (n + 1) → ℕ)
    (htcnt0 : topCnt 0 = 0)
    (htcard : ∀ j : Fin (n + 1), (top j).card = topCnt j) :
    ∀ (k : ℕ) (hkn : k ≤ n),
      {b : Fin (k + 1) → YoungDiagram //
        b 0 = ⊥ ∧
        (∀ j : Fin k, (b j.succ).IsVerticalStrip (b j.castSucc)) ∧
        (∀ j : Fin (k + 1),
          (b j).InterlacedBy
            (top ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right hkn 1)⟩)) ∧
        (∀ j : Fin (k + 1),
          (b j).card =
            topCnt ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right hkn 1)⟩ +
              #{c : Fin n | c.1 < j.1 ∧ rowA c = true}) ∧
        (∀ j : Fin k,
          let j' : Fin n := ⟨j.1, Nat.lt_of_lt_of_le j.isLt hkn⟩
          let lam := b j.castSucc
          let rho := top j'.succ
          let mu := top j'.castSucc
          let nu := b j.succ
          let sqk := (nu.cells \ (lam ⊔ rho).cells).card
          ∃ hk : mu ∈ DSetUnion lam rho sqk,
            nu = (F.rule lam rho sqk ⟨mu, hk⟩).1)} := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ ↦ ⊥, rfl, fun j ↦ j.elim0, fun j ↦ by
      have hj : j.1 = 0 := Fin.val_eq_zero j
      have hidx : (⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right (Nat.zero_le n) 1)⟩ :
          Fin (n + 1)) = 0 := Fin.ext hj
      dsimp only
      rw [hidx, ht0, YoungDiagram.interlacedBy_iff]
      intro _; simp,
      fun j ↦ by
      have hj : j.1 = 0 := Fin.val_eq_zero j
      have hidx : (⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right (Nat.zero_le n) 1)⟩ :
          Fin (n + 1)) = 0 := Fin.ext hj
      have hf : (Finset.univ.filter fun c : Fin n ↦ c.1 < j.1 ∧ rowA c = true) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, hj]; omega
      rw [hidx, htcnt0, hf, Finset.card_empty, card_bot_yd],
      fun j ↦ j.elim0⟩
  | succ k ih =>
    intro hk
    let prev := ih (Nat.le_of_succ_le hk)
    let j0 : Fin n := ⟨k, hk⟩
    let lam := prev.1 (Fin.last k)
    let rho := top j0.succ
    let mu := top j0.castSucc
    have h1 : lam.InterlacedBy mu := prev.2.2.2.1 (Fin.last k)
    have h2 : rho.IsVerticalStrip mu := htvert j0
    let step := forwardSquare F lam rho mu h1 h2 (rowA j0)
    let b : Fin (k + 2) → YoungDiagram := vSnoc prev.1 step.1
    refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
    · change vSnoc prev.1 step.1 (0 : Fin (k + 1)).castSucc = ⊥
      rw [vSnoc_castSucc]; exact prev.2.1
    · intro j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · change (vSnoc prev.1 step.1 (Fin.last (k + 1))).IsVerticalStrip
          (vSnoc prev.1 step.1 (Fin.last k).castSucc)
        rw [vSnoc_last, vSnoc_castSucc]
        exact step.2.1
      · change (vSnoc prev.1 step.1 j'.succ.castSucc).IsVerticalStrip
          (vSnoc prev.1 step.1 j'.castSucc.castSucc)
        rw [vSnoc_castSucc, vSnoc_castSucc]
        exact prev.2.2.1 j'
    · intro j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · dsimp only [b]
        rw [vSnoc_last]
        have htop_eq : top ⟨(Fin.last (k + 1)).1,
            Nat.lt_of_lt_of_le (Fin.last (k + 1)).isLt (Nat.add_le_add_right hk 1)⟩ = rho :=
          congrArg top (Fin.ext rfl)
        rw [htop_eq]; exact step.2.2.1
      · dsimp only [b]
        rw [vSnoc_castSucc]
        exact prev.2.2.2.1 j'
    · intro j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · dsimp only [b]
        rw [vSnoc_last]
        have hlam_c := prev.2.2.2.2.1 (Fin.last k)
        have hrho_c : rho.card = topCnt j0.succ := htcard j0.succ
        have hmu_c : mu.card = topCnt j0.castSucc := htcard j0.castSucc
        have hstep_c : step.1.card + mu.card = lam.card + rho.card + (if rowA j0 then 1 else 0) :=
          step.2.2.2.1
        have hsum_step : #{c : Fin n | c.1 < k + 1 ∧ rowA c = true} =
            #{c : Fin n | c.1 < k ∧ rowA c = true} + (if rowA j0 then 1 else 0) := by
          classical
          rw [Finset.card_filter, Finset.card_filter,
            ← Finset.sum_erase_add _ _ (Finset.mem_univ j0)]
          have hrest :
              ∑ c ∈ Finset.univ.erase j0, (if c.1 < k + 1 ∧ rowA c = true then 1 else 0) =
                ∑ c : Fin n, (if c.1 < k ∧ rowA c = true then 1 else 0) := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j0)]
            have hj0_f : (if j0.1 < k ∧ rowA j0 = true then (1 : ℕ) else 0) = 0 := by
              simp [j0]
            rw [hj0_f, add_zero]
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            have hne : c.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h)
            by_cases hc1 : c.1 < k
            · have hc2 : c.1 < k + 1 := Nat.lt_succ_of_lt hc1
              simp [hc1, hc2]
            · have hc2 : ¬ c.1 < k + 1 := by omega
              simp [hc1, hc2]
          rw [hrest]
          simp [j0]
        have htop_eq : topCnt ⟨(Fin.last (k + 1)).1,
            Nat.lt_of_lt_of_le (Fin.last (k + 1)).isLt (Nat.add_le_add_right hk 1)⟩ =
            topCnt j0.succ := congrArg topCnt (Fin.ext rfl)
        have hlast_cnt : topCnt ⟨k, by omega⟩ = topCnt j0.castSucc :=
          congrArg topCnt (Fin.ext rfl)
        have hlam_c' : lam.card = topCnt j0.castSucc + #{c : Fin n | c.1 < k ∧ rowA c = true} := by
          change lam.card = _ at hlam_c
          simp only [Fin.val_last] at hlam_c
          rwa [hlast_cnt] at hlam_c
        rw [htop_eq, Fin.val_last]
        omega
      · dsimp only [b]
        rw [vSnoc_castSucc]
        exact prev.2.2.2.2.1 j'
    · intro j
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · change ∃ hk', vSnoc prev.1 step.1 (Fin.last (k + 1)) =
          (F.rule (vSnoc prev.1 step.1 (Fin.last k).castSucc) (top j0.succ)
            ((vSnoc prev.1 step.1 (Fin.last (k + 1))).cells \
              (vSnoc prev.1 step.1 (Fin.last k).castSucc ⊔ top j0.succ).cells).card
            ⟨top j0.castSucc, hk'⟩).1
        rw [vSnoc_last, vSnoc_castSucc]
        obtain ⟨sqk, hmuD, hnu_eq, _⟩ := step.2.2.2.2
        have hnu_u : (F.rule lam rho sqk ⟨mu, hmuD⟩).1 ∈ USet lam rho sqk :=
          (F.rule lam rho sqk ⟨mu, hmuD⟩).2
        have hsq_eq : (step.1.cells \ (lam ⊔ rho).cells).card = sqk := by
          rw [hnu_eq]; exact (mem_USet.mp hnu_u).2.2
        change ∃ hk',
          step.1 = (F.rule lam rho (step.1.cells \ (lam ⊔ rho).cells).card ⟨mu, hk'⟩).1
        rw [hsq_eq]
        exact ⟨hmuD, hnu_eq⟩
      · change ∃ hk', vSnoc prev.1 step.1 j'.succ.castSucc =
          (F.rule (vSnoc prev.1 step.1 j'.castSucc.castSucc)
            (top (⟨j'.1, Nat.lt_of_lt_of_le j'.isLt (Nat.le_of_succ_le hk)⟩ : Fin n).succ)
            ((vSnoc prev.1 step.1 j'.succ.castSucc).cells \
              (vSnoc prev.1 step.1 j'.castSucc.castSucc ⊔
                top (⟨j'.1,
                  Nat.lt_of_lt_of_le j'.isLt (Nat.le_of_succ_le hk)⟩ : Fin n).succ).cells).card
            ⟨top (⟨j'.1, Nat.lt_of_lt_of_le j'.isLt (Nat.le_of_succ_le hk)⟩ : Fin n).castSucc,
              hk'⟩).1
        rw [vSnoc_castSucc, vSnoc_castSucc]
        exact prev.2.2.2.2.2 j'

private theorem sum_nwCount_row {m n : ℕ} (A : BoolMatrix m n) (i : Fin m) (j : Fin (n + 1)) :
    nwCount A i.succ j = nwCount A i.castSucc j + #{c : Fin n | c.1 < j.1 ∧ A i c = true} := by
  classical
  have hsum : ∀ a : Fin (m + 1), nwCount A a j =
      ∑ r : Fin m, ∑ c : Fin n, if r.1 < a.1 ∧ c.1 < j.1 ∧ A r c = true then 1 else 0 := by
    intro a; rw [nwCount_def, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum, hsum, Finset.card_filter]
  have hrow : (∑ c : Fin n, if c.1 < j.1 ∧ A i c = true then 1 else 0) =
      ∑ r : Fin m, ∑ c : Fin n, if r.1 = i.1 ∧ c.1 < j.1 ∧ A r c = true then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hne
      have hne' : r.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hne']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hrow, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fin.val_succ, Fin.val_castSucc]
  by_cases hA : A r c = true
  · by_cases hc : c.1 < j.1
    · by_cases hlt : r.1 < i.1
      · have h1 : r.1 < i.1 + 1 := Nat.lt_succ_of_lt hlt
        have h2 : r.1 ≠ i.1 := Nat.ne_of_lt hlt
        simp [hA, hc, hlt, h1, h2]
      · by_cases heq : r.1 = i.1
        · simp [hA, hc, heq]
        · have h1 : ¬ r.1 < i.1 + 1 := by omega
          simp [hA, hc, hlt, heq, h1]
    · simp [hc]
  · simp [hA]

private def buildPrefixGrid (F : LocalDualGrowthRule) {m n : ℕ} (A : BoolMatrix m n) :
    ∀ (r : ℕ) (hrm : r ≤ m),
      {g : Fin (r + 1) → Fin (n + 1) → YoungDiagram //
        (∀ j, g 0 j = ⊥) ∧
        (∀ i, g i 0 = ⊥) ∧
        (∀ (i : Fin r) (j : Fin (n + 1)), (g i.succ j).InterlacedBy (g i.castSucc j)) ∧
        (∀ (i : Fin (r + 1)) (j : Fin n), (g i j.succ).IsVerticalStrip (g i j.castSucc)) ∧
        (∀ (i : Fin (r + 1)) (j : Fin (n + 1)),
          (g i j).card =
            nwCount A ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hrm 1)⟩ j) ∧
        (∀ (i : Fin r) (j : Fin n),
          let lam := g i.succ j.castSucc
          let rho := g i.castSucc j.succ
          let mu := g i.castSucc j.castSucc
          let nu := g i.succ j.succ
          let sqk := (nu.cells \ (lam ⊔ rho).cells).card
          ∃ hk : mu ∈ DSetUnion lam rho sqk,
            nu = (F.rule lam rho sqk ⟨mu, hk⟩).1)}
  | 0, _ =>
    ⟨fun _ _ ↦ ⊥, fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ i.elim0,
      fun _ _ ↦ YoungDiagram.isVerticalStrip_iff.mpr (fun _ ↦ by simp),
      fun i j ↦ by
        have hi : i.1 = 0 := Fin.val_eq_zero i
        have hidx : (⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right (Nat.zero_le m) 1)⟩ :
            Fin (m + 1)) = 0 := Fin.ext hi
        rw [hidx, nwCount_zero_left, card_bot_yd],
      fun i ↦ i.elim0⟩
  | r + 1, hr => by
    let prev := buildPrefixGrid F A r (Nat.le_of_succ_le hr)
    let i0 : Fin m := ⟨r, hr⟩
    let top := prev.1 (Fin.last r)
    let botRes := forwardRowAux F top (prev.2.2.1 (Fin.last r)) (prev.2.2.2.2.1 (Fin.last r))
      (fun j ↦ A i0 j) (fun j ↦ nwCount A i0.castSucc j) (nwCount_zero_right A i0.castSucc)
      (fun j ↦ prev.2.2.2.2.2.1 (Fin.last r) j) n le_rfl
    let g : Fin (r + 2) → Fin (n + 1) → YoungDiagram := vSnoc prev.1 botRes.1
    refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      change vSnoc prev.1 botRes.1 (0 : Fin (r + 1)).castSucc j = ⊥
      rw [vSnoc_castSucc]; exact prev.2.1 j
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · dsimp only [g]; rw [vSnoc_last]; exact botRes.2.1
      · dsimp only [g]; rw [vSnoc_castSucc]; exact prev.2.2.1 i'
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · change (vSnoc prev.1 botRes.1 (Fin.last (r + 1)) j).InterlacedBy
          (vSnoc prev.1 botRes.1 (Fin.last r).castSucc j)
        rw [vSnoc_last, vSnoc_castSucc]
        exact botRes.2.2.2.1 j
      · change (vSnoc prev.1 botRes.1 i'.succ.castSucc j).InterlacedBy
          (vSnoc prev.1 botRes.1 i'.castSucc.castSucc j)
        rw [vSnoc_castSucc, vSnoc_castSucc]
        exact prev.2.2.2.1 i' j
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · dsimp only [g]; rw [vSnoc_last]; exact botRes.2.2.1 j
      · dsimp only [g]; rw [vSnoc_castSucc]; exact prev.2.2.2.2.1 i' j
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · dsimp only [g]; rw [vSnoc_last]
        have hnw := sum_nwCount_row A i0 j
        have heqi :
            (⟨(Fin.last (r + 1)).1,
              Nat.lt_of_lt_of_le (Fin.last (r + 1)).isLt (Nat.add_le_add_right hr 1)⟩ :
              Fin (m + 1)) = i0.succ := Fin.ext rfl
        rw [heqi, hnw]
        exact botRes.2.2.2.2.1 j
      · dsimp only [g]; rw [vSnoc_castSucc]
        exact prev.2.2.2.2.2.1 i' j
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · change ∃ hk, vSnoc prev.1 botRes.1 (Fin.last (r + 1)) j.succ =
          (F.rule (vSnoc prev.1 botRes.1 (Fin.last (r + 1)) j.castSucc)
            (vSnoc prev.1 botRes.1 (Fin.last r).castSucc j.succ)
            ((vSnoc prev.1 botRes.1 (Fin.last (r + 1)) j.succ).cells \
              (vSnoc prev.1 botRes.1 (Fin.last (r + 1)) j.castSucc ⊔
                vSnoc prev.1 botRes.1 (Fin.last r).castSucc j.succ).cells).card
            ⟨vSnoc prev.1 botRes.1 (Fin.last r).castSucc j.castSucc, hk⟩).1
        rw [vSnoc_last, vSnoc_castSucc]
        exact botRes.2.2.2.2.2 j
      · change ∃ hk, vSnoc prev.1 botRes.1 i'.succ.castSucc j.succ =
          (F.rule (vSnoc prev.1 botRes.1 i'.succ.castSucc j.castSucc)
            (vSnoc prev.1 botRes.1 i'.castSucc.castSucc j.succ)
            ((vSnoc prev.1 botRes.1 i'.succ.castSucc j.succ).cells \
              (vSnoc prev.1 botRes.1 i'.succ.castSucc j.castSucc ⊔
                vSnoc prev.1 botRes.1 i'.castSucc.castSucc j.succ).cells).card
            ⟨vSnoc prev.1 botRes.1 i'.castSucc.castSucc j.castSucc, hk⟩).1
        rw [vSnoc_castSucc, vSnoc_castSucc]
        exact prev.2.2.2.2.2.2 i' j

/-- **Existence**: For any local dual growth rule `F` and `{0, 1}`-matrix `A`, there is an
`F`-dual growth diagram `ruleGrowthOfMatrix F A`. -/
def ruleGrowthOfMatrix (F : LocalDualGrowthRule) {m n : ℕ} (A : BoolMatrix m n) :
    {Λ : DualGrowth A // IsRuleGrowthDiagram F Λ} :=
  let res := buildPrefixGrid F A m le_rfl
  let Λ : DualGrowth A :=
    { grid := res.1
      interlaced_row := res.2.2.2.1
      vertical_col := res.2.2.2.2.1
      card_eq := fun i j ↦ res.2.2.2.2.2.1 i j }
  ⟨Λ, fun i j ↦ by
    obtain ⟨hk, hnu⟩ := res.2.2.2.2.2.2 i j
    exact hnu.trans (rule_congr_val F rfl rfl (DualGrowth.squareK_def Λ i j).symm rfl)⟩

/-- **Uniqueness**: Any two `F`-dual growth diagrams for the same matrix `A` coincide. -/
theorem ruleGrowth_unique_of_matrix (F : LocalDualGrowthRule) {m n : ℕ} {A : BoolMatrix m n}
    {Λ₁ Λ₂ : DualGrowth A} (h1 : IsRuleGrowthDiagram F Λ₁) (h2 : IsRuleGrowthDiagram F Λ₂) :
    Λ₁ = Λ₂ := by
  ext i j c
  have hgrid : ∀ (a : ℕ) (ha : a < m + 1) (b : ℕ) (hb : b < n + 1),
      Λ₁.grid ⟨a, ha⟩ ⟨b, hb⟩ = Λ₂.grid ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a ha
    induction a with
    | zero =>
      intro b hb
      change Λ₁.grid 0 ⟨b, hb⟩ = Λ₂.grid 0 ⟨b, hb⟩
      rw [Λ₁.grid_zero_left, Λ₂.grid_zero_left]
    | succ a' iha =>
      intro b hb
      induction b with
      | zero =>
        change Λ₁.grid ⟨a' + 1, ha⟩ 0 = Λ₂.grid ⟨a' + 1, ha⟩ 0
        rw [Λ₁.grid_zero_right, Λ₂.grid_zero_right]
      | succ b' ihb =>
        let ia : Fin m := ⟨a', Nat.lt_of_succ_lt_succ ha⟩
        let jb : Fin n := ⟨b', Nat.lt_of_succ_lt_succ hb⟩
        have hia : ia.succ = ⟨a' + 1, ha⟩ := Fin.ext rfl
        have hjb : jb.succ = ⟨b' + 1, hb⟩ := Fin.ext rfl
        have hlam : Λ₁.grid ia.succ jb.castSucc = Λ₂.grid ia.succ jb.castSucc :=
          ihb (Nat.lt_of_succ_lt hb)
        have hrho : Λ₁.grid ia.castSucc jb.succ = Λ₂.grid ia.castSucc jb.succ :=
          iha (Nat.lt_of_succ_lt ha) (b' + 1) hb
        have hmu : Λ₁.grid ia.castSucc jb.castSucc = Λ₂.grid ia.castSucc jb.castSucc :=
          iha (Nat.lt_of_succ_lt ha) b' (Nat.lt_of_succ_lt hb)
        have hk : Λ₁.squareK ia jb = Λ₂.squareK ia jb := by
          rw [DualGrowth.squareK_eq_rem_add, DualGrowth.squareK_eq_rem_add, hlam, hrho, hmu]
        rw [← hia, ← hjb, h1 ia jb, h2 ia jb]
        exact rule_congr_val F hlam hrho hk hmu
  have heq := hgrid i.1 i.isLt j.1 j.isLt
  rw [heq]

/-! #### Backward reconstruction from `(P, Q)` (eq. (2.7)) -/

/-- Single-square backward step using `F⁻¹`: given `lam, rho, nu`, recover `mu` and `a : Bool`. -/
private def backwardSquare (F : LocalDualGrowthRule) (lam rho nu : YoungDiagram)
    (h1 : nu.IsVerticalStrip lam) (h2 : nu.InterlacedBy rho) :
    {p : YoungDiagram × Bool //
      lam.InterlacedBy p.1 ∧ rho.IsVerticalStrip p.1 ∧
        nu.card + p.1.card = lam.card + rho.card + (if p.2 then 1 else 0) ∧
        ∃ (k : ℕ) (hk : nu ∈ USet lam rho k),
          p.1 = ((F.rule lam rho k).symm ⟨nu, hk⟩).1 ∧
            k = (nu.cells \ (lam ⊔ rho).cells).card} := by
  set k := (nu.cells \ (lam ⊔ rho).cells).card
  have hnu_U : nu ∈ USet lam rho k := mem_USet.mpr ⟨h1, h2, rfl⟩
  set mu := ((F.rule lam rho k).symm ⟨nu, hnu_U⟩).1
  have hmu_D := mem_DSetUnion.mp ((F.rule lam rho k).symm ⟨nu, hnu_U⟩).2
  have hsup : lam ⊔ rho ≤ nu := sup_le h1.le h2.le
  have hsup_inf : (lam ⊔ rho).card + (lam ⊓ rho).card = lam.card + rho.card := by
    change (lam.cells ∪ rho.cells).card + (lam.cells ∩ rho.cells).card =
      lam.cells.card + rho.cells.card
    exact Finset.card_union_add_card_inter lam.cells rho.cells
  have hk_nu : k = nu.card - (lam ⊔ rho).card :=
    Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hsup)
  have hle_sup : (lam ⊔ rho).card ≤ nu.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hsup)
  by_cases hD0 : mu ∈ DSet lam rho k
  · have hm := mem_DSet.mp hD0
    have hinf : mu ≤ lam ⊓ rho := le_inf hm.1.le hm.2.1.le
    have hk_mu : ((lam ⊓ rho).cells \ mu.cells).card = (lam ⊓ rho).card - mu.card :=
      Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinf)
    have hle_inf : mu.card ≤ (lam ⊓ rho).card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinf)
    exact ⟨(mu, false), hm.1, hm.2.1, by simp; omega, k, hnu_U, rfl, rfl⟩
  · have hD1_pair : k ≠ 0 ∧ mu ∈ DSet lam rho (k - 1) := hmu_D.resolve_left hD0
    have hm := mem_DSet.mp hD1_pair.2
    have hinf : mu ≤ lam ⊓ rho := le_inf hm.1.le hm.2.1.le
    have hk_mu : ((lam ⊓ rho).cells \ mu.cells).card = (lam ⊓ rho).card - mu.card :=
      Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinf)
    have hle_inf : mu.card ≤ (lam ⊓ rho).card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinf)
    exact ⟨(mu, true), hm.1, hm.2.1, by simp; omega, k, hnu_U, rfl, rfl⟩

/-- Invariant for `backwardRowSuffix`, abstracted to keep recursion elaboration fast. -/
private def BackwardRowSuffixInv (F : LocalDualGrowthRule) {n : ℕ}
    (bot : Fin (n + 1) → YoungDiagram) (rhoLast : YoungDiagram) (k : ℕ) (hkn : k ≤ n)
    (p : (Fin (k + 1) → YoungDiagram) × (Fin k → Bool)) : Prop :=
  p.1 (Fin.last k) = rhoLast ∧
  (∀ j : Fin k, (p.1 j.succ).IsVerticalStrip (p.1 j.castSucc)) ∧
  (∀ j : Fin (k + 1),
    (bot ⟨n - k + j.1, by have := j.isLt; omega⟩).InterlacedBy (p.1 j)) ∧
  (∀ j : Fin k,
    let j' : Fin n := ⟨n - k + j.1, by have := j.isLt; omega⟩
    let lam := bot j'.castSucc
    let rho := p.1 j.succ
    let mu := p.1 j.castSucc
    let nu := bot j'.succ
    (nu.card + mu.card = lam.card + rho.card + (if p.2 j then 1 else 0)) ∧
    ∃ (sqk : ℕ) (hnuU : nu ∈ USet lam rho sqk),
      mu = ((F.rule lam rho sqk).symm ⟨nu, hnuU⟩).1 ∧
        sqk = (nu.cells \ (lam ⊔ rho).cells).card)

/-- Single-row backward step built via `vCons`. -/
private def backwardRowSuffix (F : LocalDualGrowthRule) {n : ℕ} (bot : Fin (n + 1) → YoungDiagram)
    (hbvert : ∀ j : Fin n, (bot j.succ).IsVerticalStrip (bot j.castSucc))
    (rhoLast : YoungDiagram) (hrho : (bot (Fin.last n)).InterlacedBy rhoLast) :
    ∀ (k : ℕ) (hkn : k ≤ n),
      {p : (Fin (k + 1) → YoungDiagram) × (Fin k → Bool) //
        BackwardRowSuffixInv F bot rhoLast k hkn p} := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨(fun _ ↦ rhoLast, fun j ↦ j.elim0), rfl, fun j ↦ j.elim0,
      fun j ↦ by
        have heq : (⟨n - 0 + j.1, by have := j.isLt; omega⟩ : Fin (n + 1)) = Fin.last n :=
          Fin.ext (by simp)
        rw [heq]; exact hrho,
      fun j ↦ j.elim0⟩
  | succ k ih =>
    intro hk
    let prev := ih (Nat.le_of_succ_le hk)
    let j0 : Fin n := ⟨n - (k + 1), by omega⟩
    let lam := bot j0.castSucc
    let rho := prev.1.1 0
    let nu := bot j0.succ
    have h1 : nu.IsVerticalStrip lam := hbvert j0
    have h2 : nu.InterlacedBy rho := by
      have hpr := prev.2.2.2.1 0
      have heq : (⟨n - k + (0 : Fin (k + 1)).1, by omega⟩ : Fin (n + 1)) = j0.succ :=
        Fin.ext (by simp [j0]; omega)
      dsimp only [nu, rho]
      rw [← heq]
      exact hpr
    let step := backwardSquare F lam rho nu h1 h2
    let top : Fin (k + 2) → YoungDiagram := vCons step.1.1 prev.1.1
    let rowA : Fin (k + 1) → Bool := vCons step.1.2 prev.1.2
    refine ⟨(top, rowA), ?_, ?_, ?_, ?_⟩
    · change vCons step.1.1 prev.1.1 (Fin.last k).succ = rhoLast
      rw [vCons_succ]; exact prev.2.1
    · intro j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · change (vCons step.1.1 prev.1.1 (0 : Fin (k + 1)).succ).IsVerticalStrip
          (vCons step.1.1 prev.1.1 0)
        rw [vCons_succ, vCons_zero]
        exact step.2.2.1
      · change (vCons step.1.1 prev.1.1 j'.succ.succ).IsVerticalStrip
          (vCons step.1.1 prev.1.1 j'.castSucc.succ)
        rw [vCons_succ, vCons_succ]
        exact prev.2.2.1 j'
    · intro j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · dsimp only [top]; rw [vCons_zero]
        have heq : (⟨n - (k + 1) + (0 : Fin (k + 2)).1, by omega⟩ : Fin (n + 1)) = j0.castSucc :=
          Fin.ext (by simp [j0])
        rw [heq]; exact step.2.1
      · dsimp only [top]; rw [vCons_succ]
        have heq : (⟨n - (k + 1) + j'.succ.1, by have := j'.isLt; omega⟩ : Fin (n + 1)) =
            ⟨n - k + j'.1, by have := j'.isLt; omega⟩ := Fin.ext (by simp; omega)
        rw [heq]; exact prev.2.2.2.1 j'
    · intro j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · change (bot (⟨n - (k + 1) + 0, by omega⟩ : Fin n).succ).card +
            (vCons step.1.1 prev.1.1 0).card =
          (bot (⟨n - (k + 1) + 0, by omega⟩ : Fin n).castSucc).card +
            (vCons step.1.1 prev.1.1 (0 : Fin (k + 1)).succ).card +
            (if vCons step.1.2 prev.1.2 0 then 1 else 0) ∧
          ∃ (sqk : ℕ) (hnuU : bot (⟨n - (k + 1) + 0, by omega⟩ : Fin n).succ ∈
            USet (bot (⟨n - (k + 1) + 0, by omega⟩ : Fin n).castSucc)
              (vCons step.1.1 prev.1.1 (0 : Fin (k + 1)).succ) sqk),
            vCons step.1.1 prev.1.1 0 = ((F.rule _ _ sqk).symm ⟨_, hnuU⟩).1 ∧
              sqk = ((bot (⟨n - (k + 1) + 0, by omega⟩ : Fin n).succ).cells \
                (bot (⟨n - (k + 1) + 0, by omega⟩ : Fin n).castSucc ⊔
                  vCons step.1.1 prev.1.1 (0 : Fin (k + 1)).succ).cells).card
        rw [vCons_zero, vCons_succ, vCons_zero]
        have hj0 : (⟨n - (k + 1) + 0, by omega⟩ : Fin n) = j0 := Fin.ext (by simp [j0])
        rw [hj0]
        exact ⟨step.2.2.2.1, step.2.2.2.2⟩
      · change (bot (⟨n - (k + 1) + j'.succ.1, by have := j'.isLt; omega⟩ : Fin n).succ).card +
            (vCons step.1.1 prev.1.1 j'.castSucc.succ).card =
          (bot (⟨n - (k + 1) + j'.succ.1, by have := j'.isLt; omega⟩ : Fin n).castSucc).card +
            (vCons step.1.1 prev.1.1 j'.succ.succ).card +
            (if vCons step.1.2 prev.1.2 j'.succ then 1 else 0) ∧
          ∃ (sqk : ℕ)
            (hnuU : bot (⟨n - (k + 1) + j'.succ.1, by have := j'.isLt; omega⟩ : Fin n).succ ∈
              USet (bot (⟨n - (k + 1) + j'.succ.1,
                    by have := j'.isLt; omega⟩ : Fin n).castSucc)
                (vCons step.1.1 prev.1.1 j'.succ.succ) sqk),
            vCons step.1.1 prev.1.1 j'.castSucc.succ = ((F.rule _ _ sqk).symm ⟨_, hnuU⟩).1 ∧
              sqk = ((bot (⟨n - (k + 1) + j'.succ.1,
                  by have := j'.isLt; omega⟩ : Fin n).succ).cells \
                (bot (⟨n - (k + 1) + j'.succ.1, by have := j'.isLt; omega⟩ : Fin n).castSucc ⊔
                  vCons step.1.1 prev.1.1 j'.succ.succ).cells).card
        rw [vCons_succ, vCons_succ, vCons_succ]
        have hj' : (⟨n - (k + 1) + j'.succ.1, by have := j'.isLt; omega⟩ : Fin n) =
            ⟨n - k + j'.1, by have := j'.isLt; omega⟩ := Fin.ext (by simp; omega)
        rw [hj']
        exact prev.2.2.2.2 j'

/-- Full-row backward step recovering top row (with `top 0 = ⊥`) and row vector `Fin n → Bool`. -/
private def backwardRow (F : LocalDualGrowthRule) {n : ℕ} (bot : Fin (n + 1) → YoungDiagram)
    (hb0 : bot 0 = ⊥) (hbvert : ∀ j : Fin n, (bot j.succ).IsVerticalStrip (bot j.castSucc))
    (rhoLast : YoungDiagram) (hrho : (bot (Fin.last n)).InterlacedBy rhoLast) :
    {p : (Fin (n + 1) → YoungDiagram) × (Fin n → Bool) //
      p.1 0 = ⊥ ∧
      p.1 (Fin.last n) = rhoLast ∧
      (∀ j : Fin n, (p.1 j.succ).IsVerticalStrip (p.1 j.castSucc)) ∧
      (∀ j : Fin (n + 1), (bot j).InterlacedBy (p.1 j)) ∧
      (∀ j : Fin n,
        let lam := bot j.castSucc
        let rho := p.1 j.succ
        let mu := p.1 j.castSucc
        let nu := bot j.succ
        (nu.card + mu.card = lam.card + rho.card + (if p.2 j then 1 else 0)) ∧
        ∃ (sqk : ℕ) (hnuU : nu ∈ USet lam rho sqk),
          mu = ((F.rule lam rho sqk).symm ⟨nu, hnuU⟩).1 ∧
            sqk = (nu.cells \ (lam ⊔ rho).cells).card)} := by
  let res := backwardRowSuffix F bot hbvert rhoLast hrho n le_rfl
  have h0_bot : res.1.1 0 = ⊥ := by
    have h0 := res.2.2.2.1 0
    have heq : (⟨n - n + (0 : Fin (n + 1)).1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
    rw [heq, hb0] at h0
    exact le_bot_iff.mp h0.le
  refine ⟨res.1, h0_bot, res.2.1, res.2.2.1, ?_, ?_⟩
  · intro j
    have h := res.2.2.2.1 j
    have heq : (⟨n - n + j.1, by have := j.isLt; omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp)
    rwa [heq] at h
  · intro j
    have h := res.2.2.2.2 j
    have heq : (⟨n - n + j.1, by have := j.isLt; omega⟩ : Fin n) = j := Fin.ext (by simp)
    rwa [heq] at h

/-- Invariant for `buildSuffixGrid`, abstracted to keep recursion elaboration fast. -/
private def BuildSuffixGridInv (F : LocalDualGrowthRule) {m n : ℕ}
    (col : Fin (m + 1) → YoungDiagram) (row : Fin (n + 1) → YoungDiagram) (k : ℕ) (hkm : k ≤ m)
    (p : (Fin (k + 1) → Fin (n + 1) → YoungDiagram) × Matrix (Fin k) (Fin n) Bool) : Prop :=
  (∀ j, p.1 (Fin.last k) j = row j) ∧
  (∀ i : Fin (k + 1), p.1 i 0 = ⊥) ∧
  (∀ i : Fin (k + 1), p.1 i (Fin.last n) = col ⟨m - k + i.1, by have := i.isLt; omega⟩) ∧
  (∀ (i : Fin k) (j : Fin (n + 1)), (p.1 i.succ j).InterlacedBy (p.1 i.castSucc j)) ∧
  (∀ (i : Fin (k + 1)) (j : Fin n), (p.1 i j.succ).IsVerticalStrip (p.1 i j.castSucc)) ∧
  (∀ (i : Fin k) (j : Fin n),
    let lam := p.1 i.succ j.castSucc
    let rho := p.1 i.castSucc j.succ
    let mu := p.1 i.castSucc j.castSucc
    let nu := p.1 i.succ j.succ
    (nu.card + mu.card = lam.card + rho.card + (if p.2 i j then 1 else 0)) ∧
    ∃ (sqk : ℕ) (hnuU : nu ∈ USet lam rho sqk),
      mu = ((F.rule lam rho sqk).symm ⟨nu, hnuU⟩).1 ∧
        sqk = (nu.cells \ (lam ⊔ rho).cells).card)

/-- Full backward grid reconstruction built via `vCons`. -/
private def buildSuffixGrid (F : LocalDualGrowthRule) {m n : ℕ}
    (col : Fin (m + 1) → YoungDiagram)
    (hcint : ∀ i : Fin m, (col i.succ).InterlacedBy (col i.castSucc))
    (row : Fin (n + 1) → YoungDiagram) (hr0 : row 0 = ⊥)
    (hrvert : ∀ j : Fin n, (row j.succ).IsVerticalStrip (row j.castSucc))
    (hmatch : col (Fin.last m) = row (Fin.last n)) :
    ∀ (k : ℕ) (hkm : k ≤ m),
      {p : (Fin (k + 1) → Fin (n + 1) → YoungDiagram) × Matrix (Fin k) (Fin n) Bool //
        BuildSuffixGridInv F col row k hkm p}
  | 0 => fun _ =>
    ⟨(fun _ ↦ row, fun i ↦ i.elim0), fun _ ↦ rfl, fun _ ↦ hr0,
      fun i ↦ by
        have heq : (⟨m - 0 + i.1, by have := i.isLt; omega⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by simp)
        rw [heq, hmatch],
      fun i ↦ i.elim0, fun _ j ↦ hrvert j, fun i ↦ i.elim0⟩
  | k + 1 => fun hk =>
    let prev := buildSuffixGrid F col hcint row hr0 hrvert hmatch k (Nat.le_of_succ_le hk)
    let i0 : Fin m := ⟨m - (k + 1), by omega⟩
    let bot := prev.1.1 0
    have hb0 : bot 0 = ⊥ := prev.2.2.1 0
    have hbvert : ∀ j : Fin n, (bot j.succ).IsVerticalStrip (bot j.castSucc) :=
      prev.2.2.2.2.2.1 0
    let rhoLast := col i0.castSucc
    have hrho : (bot (Fin.last n)).InterlacedBy rhoLast := by
      have h0 := prev.2.2.2.1 0
      have heq : (⟨m - k + (0 : Fin (k + 1)).1, by omega⟩ : Fin (m + 1)) = i0.succ :=
        Fin.ext (by simp [i0]; omega)
      dsimp only [bot, rhoLast]
      rw [h0, heq]
      exact hcint i0
    let rowStep := backwardRow F bot hb0 hbvert rhoLast hrho
    let g : Fin (k + 2) → Fin (n + 1) → YoungDiagram := vCons rowStep.1.1 prev.1.1
    let A : Matrix (Fin (k + 1)) (Fin n) Bool := vCons rowStep.1.2 prev.1.2
    ⟨(g, A), by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        change vCons rowStep.1.1 prev.1.1 (Fin.last k).succ j = row j
        rw [vCons_succ]; exact prev.2.1 j
      · intro i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · dsimp only [g]; rw [vCons_zero]; exact rowStep.2.1
        · dsimp only [g]; rw [vCons_succ]; exact prev.2.2.1 i'
      · intro i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · dsimp only [g]; rw [vCons_zero, rowStep.2.2.1]
          exact congrArg col (Fin.ext (by simp [i0]))
        · dsimp only [g]; rw [vCons_succ, prev.2.2.2.1 i']
          congr 1; exact Fin.ext (by simp; omega)
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · change (vCons rowStep.1.1 prev.1.1 (0 : Fin (k + 1)).succ j).InterlacedBy
            (vCons rowStep.1.1 prev.1.1 0 j)
          rw [vCons_succ, vCons_zero]
          exact rowStep.2.2.2.2.1 j
        · change (vCons rowStep.1.1 prev.1.1 i'.succ.succ j).InterlacedBy
            (vCons rowStep.1.1 prev.1.1 i'.castSucc.succ j)
          rw [vCons_succ, vCons_succ]
          exact prev.2.2.2.2.1 i' j
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · dsimp only [g]; rw [vCons_zero]; exact rowStep.2.2.2.1 j
        · dsimp only [g]; rw [vCons_succ]; exact prev.2.2.2.2.2.1 i' j
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · have hA0 : A 0 j = rowStep.1.2 j := congrFun (vCons_zero rowStep.1.2 prev.1.2) j
          have h1 : g (0 : Fin (k + 1)).succ = prev.1.1 0 := vCons_succ rowStep.1.1 prev.1.1 0
          have h0 : g 0 = rowStep.1.1 := vCons_zero rowStep.1.1 prev.1.1
          change (g (0 : Fin (k + 1)).succ j.succ).card + (g 0 j.castSucc).card =
            (g (0 : Fin (k + 1)).succ j.castSucc).card + (g 0 j.succ).card +
              (if A 0 j then 1 else 0) ∧
            ∃ (sqk : ℕ) (hnuU : g (0 : Fin (k + 1)).succ j.succ ∈
              USet (g (0 : Fin (k + 1)).succ j.castSucc) (g 0 j.succ) sqk),
              g 0 j.castSucc = ((F.rule _ _ sqk).symm ⟨_, hnuU⟩).1 ∧
                sqk = ((g (0 : Fin (k + 1)).succ j.succ).cells \
                  (g (0 : Fin (k + 1)).succ j.castSucc ⊔ g 0 j.succ).cells).card
          rw [hA0, h1, h0]
          exact rowStep.2.2.2.2.2 j
        · have hAs : A i'.succ j = prev.1.2 i' j := congrFun (vCons_succ rowStep.1.2 prev.1.2 i') j
          have h1 : g i'.succ.succ = prev.1.1 i'.succ := vCons_succ rowStep.1.1 prev.1.1 i'.succ
          have h0 : g i'.castSucc.succ = prev.1.1 i'.castSucc :=
            vCons_succ rowStep.1.1 prev.1.1 i'.castSucc
          change (g i'.succ.succ j.succ).card + (g i'.castSucc.succ j.castSucc).card =
            (g i'.succ.succ j.castSucc).card + (g i'.castSucc.succ j.succ).card +
              (if A i'.succ j then 1 else 0) ∧
            ∃ (sqk : ℕ) (hnuU : g i'.succ.succ j.succ ∈
              USet (g i'.succ.succ j.castSucc) (g i'.castSucc.succ j.succ) sqk),
              g i'.castSucc.succ j.castSucc = ((F.rule _ _ sqk).symm ⟨_, hnuU⟩).1 ∧
                sqk = ((g i'.succ.succ j.succ).cells \
                  (g i'.succ.succ j.castSucc ⊔ g i'.castSucc.succ j.succ).cells).card
          rw [hAs, h1, h0]
          exact prev.2.2.2.2.2.2 i' j⟩

private theorem grid_card_eq_nwCount_of_squares {m n : ℕ}
    (grid : Fin (m + 1) → Fin (n + 1) → YoungDiagram) (A : BoolMatrix m n)
    (htop : ∀ j, grid 0 j = ⊥) (hleft : ∀ i, grid i 0 = ⊥)
    (hsq : ∀ (i : Fin m) (j : Fin n),
      (grid i.succ j.succ).card + (grid i.castSucc j.castSucc).card =
        (grid i.succ j.castSucc).card + (grid i.castSucc j.succ).card +
          if A i j then 1 else 0) :
    ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (grid i j).card = nwCount A i j := by
  have aux : ∀ a : ℕ, (ha0 : a < m + 1) → ∀ b : ℕ, (hb0 : b < n + 1) →
      (grid ⟨a, ha0⟩ ⟨b, hb0⟩).card = nwCount A ⟨a, ha0⟩ ⟨b, hb0⟩ := by
    intro a ha0
    induction a with
    | zero =>
      intro b hb0
      change (grid 0 ⟨b, hb0⟩).card = nwCount A 0 ⟨b, hb0⟩
      rw [htop, nwCount_zero_left, card_bot_yd]
    | succ a' iha =>
      intro b hb0
      induction b with
      | zero =>
        change (grid ⟨a' + 1, ha0⟩ 0).card = nwCount A ⟨a' + 1, ha0⟩ 0
        rw [hleft, nwCount_zero_right, card_bot_yd]
      | succ b' ihb =>
        let ia : Fin m := ⟨a', Nat.lt_of_succ_lt_succ ha0⟩
        let jb : Fin n := ⟨b', Nat.lt_of_succ_lt_succ hb0⟩
        have h1 := hsq ia jb
        have h2 := nwCount_square A ia jb
        have hc00 := iha (Nat.lt_of_succ_lt ha0) b' (Nat.lt_of_succ_lt hb0)
        have hc01 := iha (Nat.lt_of_succ_lt ha0) (b' + 1) hb0
        have hc10 := ihb (Nat.lt_of_succ_lt hb0)
        change (grid ia.succ jb.succ).card + (grid ia.castSucc jb.castSucc).card =
          (grid ia.succ jb.castSucc).card + (grid ia.castSucc jb.succ).card +
            (if A ia jb then 1 else 0) at h1
        change (grid ia.castSucc jb.castSucc).card = nwCount A ia.castSucc jb.castSucc at hc00
        change (grid ia.castSucc jb.succ).card = nwCount A ia.castSucc jb.succ at hc01
        change (grid ia.succ jb.castSucc).card = nwCount A ia.succ jb.castSucc at hc10
        have hres : (grid ia.succ jb.succ).card = nwCount A ia.succ jb.succ := by omega
        exact hres
  exact fun i j ↦ aux i.1 i.isLt j.1 j.isLt

/-- **Backward reconstruction (eq. (2.7))**: Given a pair `(P, Q) ∈ BoundedSSYTPair m n`,
reconstruct the unique matrix `A` and `F`-dual growth diagram `Λ` with `Λ.toPair = (P, Q)`. -/
def ruleGrowthFromPair (F : LocalDualGrowthRule) {m n : ℕ} (PQ : BoundedSSYTPair m n) :
    Σ A : BoolMatrix m n, {Λ : DualGrowth A // IsRuleGrowthDiagram F Λ ∧ Λ.toPair = PQ} := by
  rcases PQ with ⟨⟨lam, hlam⟩, P, Q⟩
  let col := fun i : Fin (m + 1) ↦ subShape P i.1
  have hc0 : col 0 = ⊥ := subShape_zero P
  have hcint : ∀ i : Fin m, (col i.succ).InterlacedBy (col i.castSucc) :=
    fun i ↦ interlacedBy_subShape_succ P i.1
  let row := fun j : Fin (n + 1) ↦ (subShape Q j.1).transpose
  have hr0 : row 0 = ⊥ := by simp [row, transpose_bot_yd]
  have hrvert : ∀ j : Fin n, (row j.succ).IsVerticalStrip (row j.castSucc) := fun j ↦
    YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr (by
      simp only [row, YoungDiagram.transpose_transpose]
      exact interlacedBy_subShape_succ Q j.1)
  have hmatch : col (Fin.last m) = row (Fin.last n) := by
    simp [col, row]
  let res := buildSuffixGrid F col hcint row hr0 hrvert hmatch m le_rfl
  let grid := res.1.1
  let A := res.1.2
  have hvert_mono : ∀ (j₁ j₂ : Fin (n + 1)), j₁ ≤ j₂ → grid 0 j₁ ≤ grid 0 j₂ := by
    intro j₁ j₂ hj
    have aux : ∀ d : ℕ, (hd : j₁.1 + d < n + 1) →
        grid 0 j₁ ≤ grid 0 ⟨j₁.1 + d, hd⟩ := by
      intro d hd
      induction d with
      | zero =>
        have heq : (⟨j₁.1 + 0, hd⟩ : Fin (n + 1)) = j₁ := Fin.ext (by simp)
        rw [heq]
      | succ d' ih =>
        let jj : Fin n := ⟨j₁.1 + d', by omega⟩
        have hstep := (res.2.2.2.2.2.1 0 jj).le
        exact (ih (by omega)).trans hstep
    have heq : (⟨j₁.1 + (j₂.1 - j₁.1), by omega⟩ : Fin (n + 1)) = j₂ :=
      Fin.ext (by simp; omega)
    rw [← heq]
    exact aux (j₂.1 - j₁.1) (by omega)
  have htop0 : ∀ j : Fin (n + 1), grid 0 j = ⊥ := fun j ↦ by
    have hm : grid 0 (Fin.last n) = ⊥ := by
      have h := res.2.2.2.1 0
      have heq : (⟨m - m + (0 : Fin (m + 1)).1, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
      change res.1.1 0 (Fin.last n) = ⊥
      rw [h, heq]; exact hc0
    exact le_bot_iff.mp ((hvert_mono j (Fin.last n) (Fin.le_last j)).trans (le_of_eq hm))
  let Λ : DualGrowth A :=
    { grid := grid
      interlaced_row := res.2.2.2.2.1
      vertical_col := res.2.2.2.2.2.1
      card_eq := grid_card_eq_nwCount_of_squares grid A htop0 res.2.2.1
        (fun i j ↦ (res.2.2.2.2.2.2 i j).1) }
  have hrule : IsRuleGrowthDiagram F Λ := fun i j ↦ by
    obtain ⟨_, sqk, hnuU, hmu_eq, hk_eq⟩ := res.2.2.2.2.2.2 i j
    set lamS := Λ.grid i.succ j.castSucc
    set rhoS := Λ.grid i.castSucc j.succ
    set muS := Λ.grid i.castSucc j.castSucc
    set nuS := Λ.grid i.succ j.succ
    have hk_match : Λ.squareK i j = sqk := (DualGrowth.squareK_def Λ i j).trans hk_eq.symm
    have hcongr := rule_congr_val F rfl rfl hk_match
      (mu₁ := ⟨muS, Λ.mem_DSetUnion_square i j⟩)
      (mu₂ := (F.rule lamS rhoS sqk).symm ⟨nuS, hnuU⟩) hmu_eq
    have hinv : (F.rule lamS rhoS sqk ((F.rule lamS rhoS sqk).symm ⟨nuS, hnuU⟩)).1 = nuS :=
      congrArg Subtype.val ((F.rule lamS rhoS sqk).apply_symm_apply ⟨nuS, hnuU⟩)
    exact (hcongr.trans hinv).symm
  have hpair : Λ.toPair = ⟨⟨lam, hlam⟩, P, Q⟩ := by
    have hsh : Λ.toShape = lam := by
      rw [DualGrowth.toShape_def]
      change res.1.1 (Fin.last m) (Fin.last n) = lam
      rw [res.2.1 (Fin.last n)]
      simp [row]
    refine BoundedSSYTPair.sigma_pair_ext hsh (fun r c ↦ ?_) (fun r c ↦ ?_)
    · change Λ.toP.1 r c = P.1 r c
      rw [DualGrowth.toP_def, boundedSSYT_cast_val (DualGrowth.toShape_def Λ).symm]
      have hcol_eq : (fun i : Fin (m + 1) ↦ Λ.grid i (Fin.last n)) =
          fun i ↦ subShape P i.1 := by
        funext i
        change res.1.1 i (Fin.last n) = col i
        rw [res.2.2.2.1 i]
        congr 1; exact Fin.ext (by simp)
      have hcongr : ∀ (c₁ c₂ : Fin (m + 1) → YoungDiagram) (hc : c₁ = c₂)
          (h10 : c₁ 0 = ⊥) (h20 : c₂ 0 = ⊥)
          (hs1 : ∀ i : Fin m, (c₁ i.succ).InterlacedBy (c₁ i.castSucc))
          (hs2 : ∀ i : Fin m, (c₂ i.succ).InterlacedBy (c₂ i.castSucc)),
          (chainToBoundedSSYT m c₁ h10 hs1).1 r c =
            (chainToBoundedSSYT m c₂ h20 hs2).1 r c := by
        rintro d _ rfl _ _ _ _; rfl
      rw [hcongr _ _ hcol_eq _ (subShape_zero P) _ (fun i ↦ interlacedBy_subShape_succ P i.1),
        chainToBoundedSSYT_subShape P, boundedSSYT_cast_val (subShape_self P).symm]
    · change Λ.toQ.1 r c = Q.1 r c
      rw [DualGrowth.toQ_def,
        boundedSSYT_cast_val (congrArg YoungDiagram.transpose (DualGrowth.toShape_def Λ).symm),
        vertChainToDualSSYT_def]
      have hrow_eq : (fun j : Fin (n + 1) ↦ (Λ.grid (Fin.last m) j).transpose) =
          fun j ↦ subShape Q j.1 := by
        funext j
        change (res.1.1 (Fin.last m) j).transpose = subShape Q j.1
        rw [res.2.1 j]
        exact YoungDiagram.transpose_transpose _
      have hcongr : ∀ (c₁ c₂ : Fin (n + 1) → YoungDiagram) (hc : c₁ = c₂)
          (h10 : c₁ 0 = ⊥) (h20 : c₂ 0 = ⊥)
          (hs1 : ∀ j : Fin n, (c₁ j.succ).InterlacedBy (c₁ j.castSucc))
          (hs2 : ∀ j : Fin n, (c₂ j.succ).InterlacedBy (c₂ j.castSucc)),
          (chainToBoundedSSYT n c₁ h10 hs1).1 r c =
            (chainToBoundedSSYT n c₂ h20 hs2).1 r c := by
        rintro d _ rfl _ _ _ _; rfl
      rw [hcongr _ _ hrow_eq _ (subShape_zero Q) _ (fun j ↦ interlacedBy_subShape_succ Q j.1),
        chainToBoundedSSYT_subShape Q, boundedSSYT_cast_val (subShape_self Q).symm]
  exact ⟨A, Λ, hrule, hpair⟩

/-- Uniqueness of `(A, Λ)` from `(P, Q)`: if two `F`-dual growth diagrams have the same boundary
pair `(P, Q)`, then their matrices and grids coincide. -/
theorem ruleGrowth_unique_of_pair (F : LocalDualGrowthRule) {m n : ℕ}
    {A₁ A₂ : BoolMatrix m n} {Λ₁ : DualGrowth A₁} {Λ₂ : DualGrowth A₂}
    (h1 : IsRuleGrowthDiagram F Λ₁) (h2 : IsRuleGrowthDiagram F Λ₂)
    (hp : Λ₁.toPair = Λ₂.toPair) :
    A₁ = A₂ ∧ ∀ i j, Λ₁.grid i j = Λ₂.grid i j := by
  have hsh : Λ₁.toShape = Λ₂.toShape := congrArg (fun x ↦ x.1.1) hp
  have hP_eq : ∀ r c, Λ₁.toP.1 r c = Λ₂.toP.1 r c := fun r c ↦
    congrArg (fun x : BoundedSSYTPair m n ↦ x.2.1.1 r c) hp
  have hQ_eq : ∀ r c, Λ₁.toQ.1 r c = Λ₂.toQ.1 r c := fun r c ↦
    congrArg (fun x : BoundedSSYTPair m n ↦ x.2.2.1 r c) hp
  have hcol : ∀ i : Fin (m + 1), Λ₁.grid i (Fin.last n) = Λ₂.grid i (Fin.last n) := by
    intro i
    rw [← Λ₁.subShape_toP i, ← Λ₂.subShape_toP i]
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, mem_subShape, hP_eq r c]
    constructor <;> rintro ⟨hm, hlt⟩ <;> refine ⟨?_, hlt⟩
    · have := congrArg (fun d ↦ (r, c) ∈ d) hsh; exact this.mp hm
    · have := congrArg (fun d ↦ (r, c) ∈ d) hsh.symm; exact this.mp hm
  have hrow : ∀ j : Fin (n + 1), Λ₁.grid (Fin.last m) j = Λ₂.grid (Fin.last m) j := by
    intro j
    rw [← Λ₁.subShape_toQ_transpose j, ← Λ₂.subShape_toQ_transpose j]
    congr 1
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, mem_subShape, hQ_eq r c]
    constructor <;> rintro ⟨hm, hlt⟩ <;> refine ⟨?_, hlt⟩
    · have := congrArg (fun d ↦ (r, c) ∈ d.transpose) hsh; exact this.mp hm
    · have := congrArg (fun d ↦ (r, c) ∈ d.transpose) hsh.symm; exact this.mp hm
  have hback : ∀ a : ℕ, (ha0 : a ≤ m) → ∀ b : ℕ, (hb0 : b ≤ n) →
      Λ₁.grid ⟨m - a, by omega⟩ ⟨n - b, by omega⟩ =
        Λ₂.grid ⟨m - a, by omega⟩ ⟨n - b, by omega⟩ ∧
      (∀ (ha' : m - a < m) (hb' : n - b < n),
        A₁ ⟨m - a, ha'⟩ ⟨n - b, hb'⟩ = A₂ ⟨m - a, ha'⟩ ⟨n - b, hb'⟩) := by
    intro a ha0
    induction a with
    | zero =>
      intro b hb0
      refine ⟨?_, fun ha' _ ↦ absurd ha' (by omega)⟩
      have heq : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
      rw [heq]
      exact hrow ⟨n - b, by omega⟩
    | succ a' iha =>
      intro b hb0
      induction b with
      | zero =>
        refine ⟨?_, fun _ hb' ↦ absurd hb' (by omega)⟩
        have heq : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
        rw [heq]
        exact hcol ⟨m - (a' + 1), by omega⟩
      | succ b' ihb =>
        let ia : Fin m := ⟨m - (a' + 1), by omega⟩
        let jb : Fin n := ⟨n - (b' + 1), by omega⟩
        have hia0 : ia.castSucc = ⟨m - (a' + 1), by omega⟩ := Fin.ext rfl
        have hia1 : ia.succ = ⟨m - a', by omega⟩ := Fin.ext (by simp [ia]; omega)
        have hjb0 : jb.castSucc = ⟨n - (b' + 1), by omega⟩ := Fin.ext rfl
        have hjb1 : jb.succ = ⟨n - b', by omega⟩ := Fin.ext (by simp [jb]; omega)
        have hlam : Λ₁.grid ia.succ jb.castSucc = Λ₂.grid ia.succ jb.castSucc := by
          rw [hia1, hjb0]
          exact (iha (Nat.le_of_succ_le ha0) (b' + 1) hb0).1
        have hrho : Λ₁.grid ia.castSucc jb.succ = Λ₂.grid ia.castSucc jb.succ := by
          rw [hia0, hjb1]
          exact (ihb (Nat.le_of_succ_le hb0)).1
        have hnu : Λ₁.grid ia.succ jb.succ = Λ₂.grid ia.succ jb.succ := by
          rw [hia1, hjb1]
          exact (iha (Nat.le_of_succ_le ha0) b' (Nat.le_of_succ_le hb0)).1
        have hk : Λ₁.squareK ia jb = Λ₂.squareK ia jb := by
          rw [DualGrowth.squareK_def, DualGrowth.squareK_def, hnu, hlam, hrho]
        have hmu1 : Λ₁.grid ia.castSucc jb.castSucc =
            ((F.rule (Λ₁.grid ia.succ jb.castSucc) (Λ₁.grid ia.castSucc jb.succ)
              (Λ₁.squareK ia jb)).symm ⟨Λ₁.grid ia.succ jb.succ, Λ₁.mem_USet_square ia jb⟩).1 := by
          have hsub : (F.rule (Λ₁.grid ia.succ jb.castSucc) (Λ₁.grid ia.castSucc jb.succ)
              (Λ₁.squareK ia jb)
              ⟨Λ₁.grid ia.castSucc jb.castSucc, Λ₁.mem_DSetUnion_square ia jb⟩) =
              ⟨Λ₁.grid ia.succ jb.succ, Λ₁.mem_USet_square ia jb⟩ := Subtype.ext (h1 ia jb).symm
          have hinv := congrArg (fun x ↦
            ((F.rule (Λ₁.grid ia.succ jb.castSucc) (Λ₁.grid ia.castSucc jb.succ)
              (Λ₁.squareK ia jb)).symm x).1) hsub
          rw [Equiv.symm_apply_apply] at hinv
          exact hinv
        have hmu2 : Λ₂.grid ia.castSucc jb.castSucc =
            ((F.rule (Λ₂.grid ia.succ jb.castSucc) (Λ₂.grid ia.castSucc jb.succ)
              (Λ₂.squareK ia jb)).symm ⟨Λ₂.grid ia.succ jb.succ, Λ₂.mem_USet_square ia jb⟩).1 := by
          have hsub : (F.rule (Λ₂.grid ia.succ jb.castSucc) (Λ₂.grid ia.castSucc jb.succ)
              (Λ₂.squareK ia jb)
              ⟨Λ₂.grid ia.castSucc jb.castSucc, Λ₂.mem_DSetUnion_square ia jb⟩) =
              ⟨Λ₂.grid ia.succ jb.succ, Λ₂.mem_USet_square ia jb⟩ := Subtype.ext (h2 ia jb).symm
          have hinv := congrArg (fun x ↦
            ((F.rule (Λ₂.grid ia.succ jb.castSucc) (Λ₂.grid ia.castSucc jb.succ)
              (Λ₂.squareK ia jb)).symm x).1) hsub
          rw [Equiv.symm_apply_apply] at hinv
          exact hinv
        have hmu : Λ₁.grid ia.castSucc jb.castSucc = Λ₂.grid ia.castSucc jb.castSucc := by
          rw [hmu1, hmu2]
          exact rule_symm_congr_val F hlam hrho hk hnu
        have hsq1 := Λ₁.squareK_eq_rem_add ia jb
        have hsq2 := Λ₂.squareK_eq_rem_add ia jb
        have hA : A₁ ia jb = A₂ ia jb := by
          rw [hlam, hrho, hmu, hk] at hsq1
          by_cases hA1 : A₁ ia jb = true <;> by_cases hA2 : A₂ ia jb = true
          · simp [hA1, hA2]
          · simp [hA1, hA2] at hsq1 hsq2; omega
          · simp [hA1, hA2] at hsq1 hsq2; omega
          · have hf1 : A₁ ia jb = false := Bool.eq_false_iff.mpr hA1
            have hf2 : A₂ ia jb = false := Bool.eq_false_iff.mpr hA2
            rw [hf1, hf2]
        exact ⟨by simpa [hia0, hjb0] using hmu, fun _ _ ↦ hA⟩
  refine ⟨Matrix.ext fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have h := (hback (m - i.1) (Nat.sub_le m i.1) (n - j.1) (Nat.sub_le n j.1)).2
      (by omega) (by omega)
    have hi' : (⟨m - (m - i.1), by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
    have hj' : (⟨n - (n - j.1), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
    convert h using 2 <;> simp [hi', hj']
  · have h := (hback (m - i.1) (Nat.sub_le m i.1) (n - j.1) (Nat.sub_le n j.1)).1
    have hi' : (⟨m - (m - i.1), by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp; omega)
    have hj' : (⟨n - (n - j.1), by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp; omega)
    convert h using 2 <;> simp [hi', hj']

/-- The deterministic `RSK^*_F` bijection `BoolMatrix m n ≃ BoundedSSYTPair m n` induced by a
local dual growth rule `F`. -/
def rskStarEquiv (F : LocalDualGrowthRule) (m n : ℕ) :
    BoolMatrix m n ≃ BoundedSSYTPair m n where
  toFun A := (ruleGrowthOfMatrix F A).1.toPair
  invFun PQ := (ruleGrowthFromPair F PQ).1
  left_inv A := by
    dsimp only
    let g := ruleGrowthFromPair F ((ruleGrowthOfMatrix F A).1.toPair)
    exact (ruleGrowth_unique_of_pair F g.2.2.1 (ruleGrowthOfMatrix F A).2 g.2.2.2).1
  right_inv PQ := by
    dsimp only
    let g := ruleGrowthFromPair F PQ
    have heq := ruleGrowth_unique_of_matrix F (ruleGrowthOfMatrix F g.1).2 g.2.2.1
    calc (ruleGrowthOfMatrix F g.1).1.toPair
        = g.2.1.toPair := congrArg DualGrowth.toPair heq
      _ = PQ := g.2.2.2

theorem rskStarEquiv_apply (F : LocalDualGrowthRule) {m n : ℕ} (A : BoolMatrix m n) :
    rskStarEquiv F m n A = (ruleGrowthOfMatrix F A).1.toPair :=
  (rfl)

/-- Transposing an `F`-dual growth diagram yields an `F'`-dual growth diagram for `A^T`. -/
theorem isRuleGrowthDiagram_transpose (F : LocalDualGrowthRule) {m n : ℕ} {A : BoolMatrix m n}
    {Λ : DualGrowth A} (hΛ : IsRuleGrowthDiagram F Λ) :
    IsRuleGrowthDiagram F.transpose Λ.transpose := by
  intro j i
  have hsq : Λ.transpose.squareK j i = Λ.squareK i j := by
    rw [DualGrowth.squareK_def, DualGrowth.squareK_def, DualGrowth.transpose_grid,
      DualGrowth.transpose_grid, DualGrowth.transpose_grid, ← transpose_sup, sup_comm]
    have hcard : ∀ (D₁ D₂ : YoungDiagram),
        (D₁.transpose.cells \ D₂.transpose.cells).card = (D₁.cells \ D₂.cells).card := by
      intro D₁ D₂
      have heq : D₁.transpose.cells \ D₂.transpose.cells =
          (D₁.cells \ D₂.cells).image Prod.swap := by
        ext c
        simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
          Finset.mem_image]
        exact ⟨fun h ↦ ⟨c.swap, h, Prod.swap_swap c⟩, fun ⟨d, hd, hdeq⟩ ↦ hdeq ▸ by simpa using hd⟩
      rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
    exact hcard _ _
  rw [DualGrowth.transpose_grid, hΛ i j, LocalDualGrowthRule.transpose_rule_apply]
  have hmu_eq : (Λ.transpose.grid j.castSucc i.castSucc).transpose = Λ.grid i.castSucc j.castSucc :=
    by rw [DualGrowth.transpose_grid, YoungDiagram.transpose_transpose]
  have heq_rule := rule_congr_val F
    (by rw [DualGrowth.transpose_grid, YoungDiagram.transpose_transpose])
    (by rw [DualGrowth.transpose_grid, YoungDiagram.transpose_transpose])
    hsq
    (mu₁ := ⟨(Λ.transpose.grid j.castSucc i.castSucc).transpose,
      mem_DSetUnion_transpose.mpr (Λ.transpose.mem_DSetUnion_square j i)⟩)
    (mu₂ := ⟨Λ.grid i.castSucc j.castSucc, Λ.mem_DSetUnion_square i j⟩)
    hmu_eq
  exact (congrArg YoungDiagram.transpose heq_rule).symm

/-- **Symmetry of `RSK*_F` (eq. (2.9))**:
`RSK*_{F'}(A^T) = swapPair (RSK*_F(A))`. -/
theorem rskStarEquiv_transpose_symm (F : LocalDualGrowthRule) {m n : ℕ} (A : BoolMatrix m n) :
    rskStarEquiv F.transpose n m A.transpose =
      BoundedSSYTPair.swapPair (rskStarEquiv F m n A) := by
  have htr : IsRuleGrowthDiagram F.transpose (ruleGrowthOfMatrix F A).1.transpose :=
    isRuleGrowthDiagram_transpose F (ruleGrowthOfMatrix F A).2
  have heq := ruleGrowth_unique_of_matrix F.transpose
    (ruleGrowthOfMatrix F.transpose A.transpose).2 htr
  rw [rskStarEquiv_apply, rskStarEquiv_apply, heq, DualGrowth.toPair_transpose]

/-- Characterization of eq. (2.9) in bidirectional form. -/
theorem rskStarEquiv_transpose_iff (F : LocalDualGrowthRule) {m n : ℕ} (A : BoolMatrix m n)
    (PQ : BoundedSSYTPair m n) :
    rskStarEquiv F m n A = PQ ↔
      rskStarEquiv F.transpose n m A.transpose = BoundedSSYTPair.swapPair PQ := by
  rw [rskStarEquiv_transpose_symm]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    have := congrArg BoundedSSYTPair.swapPair h
    simpa using this⟩

end Papers.arxiv_2403_16243
