module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.Percolation.BernoulliProduct

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Comparison Inequality for Monotone Boolean Functions

Formalizes Section 2.1 of Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660`):

1. **One-sets, zero-sets, minimal witnesses, and 2-coordinate slices**:
   `oneSets` ($\mathcal{A}^\uparrow(L)$), `minOneSets` ($\mathcal{A}(L)$), `zeroSets`
   ($\mathcal{Z}^\uparrow(L)$), `minZeroSets` ($\mathcal{Z}(L)$), and `boolSliceTwo`
   ($L^x_{i_1, i_2}$).
2. **Contraction of two points** (`contraction_two_points`, Lemma `L:contract`): when
   $\psi : S \to T$ identifies exactly two points $i_1 \ne i_2 \in S$ onto $j_0 \in T$ and is a
   bijection elsewhere,
   $$\mathbb{P}_p[L(X) = 1] - \mathbb{P}_p[L(Y \circ \psi) = 1] =
     p(1 - p)\bigl(\mathbb{P}_p[L^X_{i_1, i_2} = f_\vee] -
       \mathbb{P}_p[L^X_{i_1, i_2} = f_\wedge]\bigr).$$
3. **General comparison inequality** (`prob_comp_le_of_card_image_minOneSets` and
   `prob_le_comp_of_card_image_minZeroSets`, Proposition `P:compar`): if $\psi : S \to T$
   preserves the cardinality of every minimal one-set $A \in \mathcal{A}(L)$, then
   $\mathbb{P}_p[L(Y \circ \psi) = 1] \le \mathbb{P}_p[L(X) = 1]$; symmetrically, if $\psi$
   preserves the cardinality of every minimal zero-set $Z \in \mathcal{Z}(L)$, then the reverse
   inequality holds.

## Main declarations

- `Papers.arxiv_2409_02660.oneSets`, `Papers.arxiv_2409_02660.minOneSets`,
  `Papers.arxiv_2409_02660.zeroSets`, `Papers.arxiv_2409_02660.minZeroSets`
- `Papers.arxiv_2409_02660.boolSliceTwo`, `Papers.arxiv_2409_02660.boolOrTwo`,
  `Papers.arxiv_2409_02660.boolAndTwo`
- `Papers.arxiv_2409_02660.contraction_two_points` (Lemma `L:contract`)
- `Papers.arxiv_2409_02660.prob_comp_le_of_card_image_minOneSets`
  (Proposition `P:compar`, one-sets)
- `Papers.arxiv_2409_02660.prob_le_comp_of_card_image_minZeroSets` (Proposition `P:compar`,
  zero-sets)

## Source correspondence

- `minmax.tex` §2.1: `\label{L:contract}`,
  `\eqref{minint}`, `\eqref{compar}`, `\eqref{contract}`, `\eqref{AinA}`, `\eqref{Apres}`.

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

open ProbabilityTheory

/-! ### One-Sets, Zero-Sets, and Two-Coordinate Slices -/

section Families

variable {S : Type*}

/-- The family $\mathcal{A}^\uparrow(L) = \{A \subseteq S \mid L(\mathbf{1}_A) = 1\}$ of
one-sets of a Boolean function $L : (S \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
def oneSets (L : (S → Bool) → Bool) : Set (Finset S) :=
  {A : Finset S | L (fun i ↦ @decide (i ∈ A) (Classical.propDecidable _)) = true}

lemma oneSets_def (L : (S → Bool) → Bool) :
    oneSets L = {A : Finset S | L (fun i ↦ @decide (i ∈ A) (Classical.propDecidable _)) = true} :=
  rfl

@[simp, grind =] lemma mem_oneSets_iff {L : (S → Bool) → Bool} {A : Finset S} :
    A ∈ oneSets L ↔ L (fun i ↦ @decide (i ∈ A) (Classical.propDecidable _)) = true := Iff.rfl

/-- Minimal one-sets $\mathcal{A}(L)$ of $L$. -/
def minOneSets (L : (S → Bool) → Bool) : Set (Finset S) :=
  {A : Finset S | A ∈ oneSets L ∧ ∀ A' ∈ oneSets L, A' ⊆ A → A' = A}

lemma minOneSets_def (L : (S → Bool) → Bool) :
    minOneSets L = {A : Finset S | A ∈ oneSets L ∧ ∀ A' ∈ oneSets L, A' ⊆ A → A' = A} := rfl

@[simp, grind =] lemma mem_minOneSets_iff {L : (S → Bool) → Bool} {A : Finset S} :
    A ∈ minOneSets L ↔ A ∈ oneSets L ∧ ∀ A' ∈ oneSets L, A' ⊆ A → A' = A := Iff.rfl

/-- The family $\mathcal{Z}^\uparrow(L) = \{Z \subseteq S \mid L(1 - \mathbf{1}_Z) = 0\}$ of
zero-sets of a Boolean function $L : (S \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
def zeroSets (L : (S → Bool) → Bool) : Set (Finset S) :=
  {Z : Finset S | L (fun i ↦ ! @decide (i ∈ Z) (Classical.propDecidable _)) = false}

lemma zeroSets_def (L : (S → Bool) → Bool) :
    zeroSets L =
      {Z : Finset S | L (fun i ↦ ! @decide (i ∈ Z) (Classical.propDecidable _)) = false} := rfl

@[simp, grind =] lemma mem_zeroSets_iff {L : (S → Bool) → Bool} {Z : Finset S} :
    Z ∈ zeroSets L ↔ L (fun i ↦ ! @decide (i ∈ Z) (Classical.propDecidable _)) = false := Iff.rfl

/-- Minimal zero-sets $\mathcal{Z}(L)$ of $L$. -/
def minZeroSets (L : (S → Bool) → Bool) : Set (Finset S) :=
  {Z : Finset S | Z ∈ zeroSets L ∧ ∀ Z' ∈ zeroSets L, Z' ⊆ Z → Z' = Z}

lemma minZeroSets_def (L : (S → Bool) → Bool) :
    minZeroSets L = {Z : Finset S | Z ∈ zeroSets L ∧ ∀ Z' ∈ zeroSets L, Z' ⊆ Z → Z' = Z} := rfl

@[simp, grind =] lemma mem_minZeroSets_iff {L : (S → Bool) → Bool} {Z : Finset S} :
    Z ∈ minZeroSets L ↔ Z ∈ zeroSets L ∧ ∀ Z' ∈ zeroSets L, Z' ⊆ Z → Z' = Z := Iff.rfl

/-- Two-coordinate slice $L^x_{i_1, i_2}(z_1, z_2)$ (`minmax.tex` L715). -/
def boolSliceTwo (L : (S → Bool) → Bool) (x : S → Bool) (i₁ i₂ : S) (z₁ z₂ : Bool) : Bool := by
  classical exact L (Function.update (Function.update x i₁ z₁) i₂ z₂)

lemma boolSliceTwo_def (L : (S → Bool) → Bool) (x : S → Bool) (i₁ i₂ : S) (z₁ z₂ : Bool) :
    boolSliceTwo L x i₁ i₂ z₁ z₂ =
      @L (@Function.update S (fun _ ↦ Bool) (Classical.decEq S)
        (@Function.update S (fun _ ↦ Bool) (Classical.decEq S) x i₁ z₁) i₂ z₂) := rfl

/-- Two-variable disjunction $f_\vee(z_1, z_2) = z_1 \vee z_2$. -/
def boolOrTwo (z₁ z₂ : Bool) : Bool := z₁ || z₂

/-- Two-variable conjunction $f_\wedge(z_1, z_2) = z_1 \wedge z_2$. -/
def boolAndTwo (z₁ z₂ : Bool) : Bool := z₁ && z₂

@[simp] lemma boolOrTwo_apply (z₁ z₂ : Bool) : boolOrTwo z₁ z₂ = (z₁ || z₂) := rfl
@[simp] lemma boolAndTwo_apply (z₁ z₂ : Bool) : boolAndTwo z₁ z₂ = (z₁ && z₂) := rfl

lemma boolSliceTwo_monotone {L : (S → Bool) → Bool} (hL : Monotone L) (x : S → Bool)
    (i₁ i₂ : S) :
    ∀ ⦃a b c d : Bool⦄, a ≤ c → b ≤ d →
      boolSliceTwo L x i₁ i₂ a b ≤ boolSliceTwo L x i₁ i₂ c d := by
  classical
  intro a b c d hac hbd
  refine hL fun s ↦ ?_
  by_cases hs2 : s = i₂
  · subst hs2; simp [hbd]
  · by_cases hs1 : s = i₁
    · subst hs1; simp [hs2, hac]
    · simp [hs1, hs2]

/-- Every one-set contains a minimal one-set. -/
lemma exists_mem_minOneSets_subset_of_mem_oneSets {L : (S → Bool) → Bool}
    {A : Finset S} (hA : A ∈ oneSets L) : ∃ A' ∈ minOneSets L, A' ⊆ A := by
  classical
  let subs : Finset (Finset S) := A.powerset.filter fun B ↦ B ∈ oneSets L
  have hNe : subs.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, hA⟩⟩
  obtain ⟨A', hA'mem, hMin⟩ := Finset.exists_min_image subs Finset.card hNe
  have hA'P := Finset.mem_filter.mp hA'mem
  refine ⟨A', ⟨hA'P.2, fun B hB hBA' ↦ ?_⟩, Finset.mem_powerset.mp hA'P.1⟩
  have hBmem : B ∈ subs := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hBA'.trans (Finset.mem_powerset.mp hA'P.1)), hB⟩
  have hCardLe := hMin B hBmem
  exact Finset.eq_of_subset_of_card_le hBA' hCardLe

/-- For monotone $L$ on a finite set $S$, $L(x) = 1$ iff $x \equiv 1$ on some minimal one-set. -/
lemma eval_eq_true_iff_exists_mem_minOneSets [Finite S] {L : (S → Bool) → Bool}
    (hL : Monotone L) (x : S → Bool) :
    L x = true ↔ ∃ A ∈ minOneSets L, ∀ i ∈ A, x i = true := by
  classical
  cases nonempty_fintype S
  constructor
  · intro hx
    let A : Finset S := Finset.univ.filter fun i ↦ x i = true
    have hAx : (fun i ↦ @decide (i ∈ A) (Classical.propDecidable _)) = x := by
      ext i; cases hxi : x i <;> simp [A, hxi]
    have hA : A ∈ oneSets L := by rwa [mem_oneSets_iff, hAx]
    obtain ⟨A', hA'min, hA'sub⟩ := exists_mem_minOneSets_subset_of_mem_oneSets hA
    refine ⟨A', hA'min, fun i hi ↦ ?_⟩
    have hiA := hA'sub hi
    simpa [A] using hiA
  · rintro ⟨A, hAmin, hxA⟩
    have hLe : (fun i ↦ @decide (i ∈ A) (Classical.propDecidable _)) ≤ x := fun i ↦ by
      by_cases hi : i ∈ A
      · simp [hi, hxA i hi]
      · simp [hi, Bool.false_le]
    exact Bool.eq_true_of_true_le (hAmin.1 ▸ hL hLe)

end Families

/-! ### Lemma `L:contract`: Contraction of Two Points -/

section Contract

private lemma two_coord_slice_identity (f : Bool → Bool → Bool)
    (hf : ∀ a b c d : Bool, a ≤ c → b ≤ d → f a b ≤ f c d) (p : ℝ) :
    (∑ a : Bool, ∑ b : Bool,
        (if a then p else 1 - p) * (if b then p else 1 - p) * (if f a b then (1 : ℝ) else 0)) -
      (∑ z : Bool, (if z then p else 1 - p) * (if f z z then (1 : ℝ) else 0)) =
      p * (1 - p) * ((if f = boolOrTwo then (1 : ℝ) else 0) -
        if f = boolAndTwo then (1 : ℝ) else 0) := by
  have h00 : f false false ≤ f false true := hf false false false true le_rfl (Bool.false_le _)
  have h01 : f false false ≤ f true false := hf false false true false (Bool.false_le _) le_rfl
  have h10 : f false true ≤ f true true := hf false true true true (Bool.false_le _) le_rfl
  have h11 : f true false ≤ f true true := hf true false true true le_rfl (Bool.false_le _)
  have hEqOr : f = boolOrTwo ↔
      f false false = false ∧ f false true = true ∧ f true false = true ∧ f true true = true := by
    constructor
    · rintro rfl; decide
    · rintro ⟨h1, h2, h3, h4⟩
      funext a b; cases a <;> cases b <;> simp [h1, h2, h3, h4, boolOrTwo]
  have hEqAnd : f = boolAndTwo ↔
      f false false = false ∧ f false true = false ∧ f true false = false ∧ f true true = true := by
    constructor
    · rintro rfl; decide
    · rintro ⟨h1, h2, h3, h4⟩
      funext a b; cases a <;> cases b <;> simp [h1, h2, h3, h4, boolAndTwo]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  cases hf00 : f false false <;> cases hf01 : f false true <;>
    cases hf10 : f true false <;> cases hf11 : f true true
  all_goals
    simp only [hf00, hf01, hf10, hf11, Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11 ⊢
    try (exfalso; revert h00 h01 h10 h11; decide)
  all_goals
    simp only [hEqOr, hEqAnd, hf00, hf01, hf10, hf11, Bool.false_eq_true, Bool.true_eq_false,
      and_true, and_false, ↓reduceIte]
    ring

/-- **Contraction of two points** (`minmax.tex`, Lemma `L:contract`): if $\psi : S \to T$ sends
exactly two distinct points $i_1, i_2 \in S$ to $j_0 \in T$ and maps $S \setminus \{i_1, i_2\}$
bijectively onto $T \setminus \{j_0\}$, then for every monotone $L : (S \to \{0, 1\}) \to \{0, 1\}$
and $p \in [0, 1]$,
$$\mathbb{P}_p[L(X) = 1] - \mathbb{P}_p[L(Y \circ \psi) = 1] =
  p(1 - p)\bigl(\mathbb{P}_p[L^X_{i_1, i_2} = f_\vee] -
    \mathbb{P}_p[L^X_{i_1, i_2} = f_\wedge]\bigr).$$ -/
theorem contraction_two_points {S T : Type*} [Finite S] [Finite T]
    {L : (S → Bool) → Bool} (hL : Monotone L) (ψ : S → T)
    {i₁ i₂ : S} (hi : i₁ ≠ i₂) {j₀ : T}
    (hFiber0 : ∀ i : S, ψ i = j₀ ↔ i = i₁ ∨ i = i₂)
    (hFiber1 : ∀ j : T, j ≠ j₀ → ∃! i : S, ψ i = j)
    (p : unitInterval) :
    (bernoulliHomMeasure S p).real {x | L x = true} -
        (bernoulliHomMeasure T p).real {y | L (y ∘ ψ) = true} =
      (p : ℝ) * (1 - (p : ℝ)) *
        ((bernoulliHomMeasure S p).real {x | boolSliceTwo L x i₁ i₂ = boolOrTwo} -
          (bernoulliHomMeasure S p).real {x | boolSliceTwo L x i₁ i₂ = boolAndTwo}) := by
  classical
  cases nonempty_fintype S
  cases nonempty_fintype T
  let R : Type _ := {s : S // s ≠ i₁ ∧ s ≠ i₂}
  let eS : (S → Bool) ≃ (R → Bool) × Bool × Bool :=
    { toFun := fun x ↦ (fun s ↦ x s.1, x i₁, x i₂)
      invFun := fun ⟨xr, a, b⟩ s ↦
        if hs1 : s = i₁ then a else if hs2 : s = i₂ then b else xr ⟨s, hs1, hs2⟩
      left_inv := fun x ↦ by
        ext s; by_cases hs1 : s = i₁ <;> by_cases hs2 : s = i₂ <;> simp [hs1, hs2, hi.symm]
      right_inv := fun ⟨xr, a, b⟩ ↦ by
        apply Prod.ext
        · funext ⟨s, hs1, hs2⟩; simp [hs1, hs2]
        · apply Prod.ext <;> simp [hi.symm] }
  let eT : T ≃ R ⊕ Unit :=
    { toFun := fun j ↦
        if hj : j = j₀ then Sum.inr ()
        else
          let i := Classical.choose (hFiber1 j hj).exists
          have hiP : ψ i = j := Classical.choose_spec (hFiber1 j hj).exists
          have hne1 : i ≠ i₁ := fun h ↦ hj (hiP ▸ h ▸ (hFiber0 i₁).mpr (Or.inl rfl))
          have hne2 : i ≠ i₂ := fun h ↦ hj (hiP ▸ h ▸ (hFiber0 i₂).mpr (Or.inr rfl))
          Sum.inl ⟨i, hne1, hne2⟩
      invFun := Sum.elim (fun s ↦ ψ s.1) (fun _ ↦ j₀)
      left_inv := fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; simp
        · simp only [hj, ↓reduceDIte, Sum.elim_inl]
          exact Classical.choose_spec (hFiber1 j hj).exists
      right_inv := by
        rintro (⟨s, hs1, hs2⟩ | ⟨⟩)
        · have hne : ψ s ≠ j₀ := fun h ↦ by
            rcases (hFiber0 s).mp h with rfl | rfl <;> contradiction
          simp only [Sum.elim_inl, hne, ↓reduceDIte, Sum.inl.injEq]
          apply Subtype.ext
          exact (hFiber1 (ψ s) hne).unique
            (Classical.choose_spec (hFiber1 (ψ s) hne).exists) rfl
        · simp }
  let eTBool : (T → Bool) ≃ (R → Bool) × Bool :=
    { toFun := fun y ↦ (fun s ↦ y (eT.symm (Sum.inl s)), y (eT.symm (Sum.inr ())))
      invFun := fun ⟨xr, z⟩ j ↦ match eT j with | Sum.inl s => xr s | Sum.inr _ => z
      left_inv := fun y ↦ by
        ext j
        cases hj : eT j with
        | inl s => simpa [hj] using congrArg y (congrArg eT.symm hj.symm |>.trans (eT.left_inv j))
        | inr u => simpa [hj] using congrArg y (congrArg eT.symm hj.symm |>.trans (eT.left_inv j))
      right_inv := fun ⟨xr, z⟩ ↦ by
        apply Prod.ext
        · funext s; simp
        · simp }
  have hSwapT : ∀ (xr : R → Bool) (z : Bool),
      ((eTBool.symm (xr, z)) ∘ ψ) = eS.symm (xr, z, z) := by
    intro xr z
    ext s
    change (match eT (ψ s) with | Sum.inl s' => xr s' | Sum.inr _ => z) =
      if hs1 : s = i₁ then z else if hs2 : s = i₂ then z else xr ⟨s, hs1, hs2⟩
    by_cases hs1 : s = i₁
    · have hψ : ψ s = j₀ := hs1 ▸ (hFiber0 i₁).mpr (Or.inl rfl)
      have heT : eT (ψ s) = Sum.inr () := by rw [hψ]; simp [eT]
      rw [heT]; simp [hs1]
    · by_cases hs2 : s = i₂
      · have hψ : ψ s = j₀ := hs2 ▸ (hFiber0 i₂).mpr (Or.inr rfl)
        have heT : eT (ψ s) = Sum.inr () := by rw [hψ]; simp [eT]
        rw [heT]; simp [hs2]
      · have heT : eT (ψ s) = Sum.inl ⟨s, hs1, hs2⟩ := by
          apply eT.symm.injective
          rw [Equiv.symm_apply_apply]
          rfl
        rw [heT]; simp [hs1, hs2]
  let wR : (R → Bool) → ℝ := fun xr ↦ ∏ s : R, if xr s then (p : ℝ) else 1 - (p : ℝ)
  have hWS : ∀ (xr : R → Bool) (a b : Bool),
      (∏ s : S, if eS.symm (xr, a, b) s then (p : ℝ) else 1 - (p : ℝ)) =
        wR xr * (if a then (p : ℝ) else 1 - (p : ℝ)) * (if b then (p : ℝ) else 1 - (p : ℝ)) := by
    intro xr a b
    have hProd : (∏ s : S, if eS.symm (xr, a, b) s then (p : ℝ) else 1 - (p : ℝ)) =
        (∏ s : R, if eS.symm (xr, a, b) s.1 then (p : ℝ) else 1 - (p : ℝ)) *
          (if eS.symm (xr, a, b) i₁ then (p : ℝ) else 1 - (p : ℝ)) *
          (if eS.symm (xr, a, b) i₂ then (p : ℝ) else 1 - (p : ℝ)) := by
      let eSub : S ≃ R ⊕ Bool :=
        { toFun := fun s ↦ if hs1 : s = i₁ then Sum.inr true
            else if hs2 : s = i₂ then Sum.inr false else Sum.inl ⟨s, hs1, hs2⟩
          invFun := Sum.elim Subtype.val (fun b ↦ if b then i₁ else i₂)
          left_inv := fun s ↦ by
            by_cases h1 : s = i₁ <;> by_cases h2 : s = i₂ <;> simp [h1, h2, hi.symm]
          right_inv := by
            rintro (⟨s, h1, h2⟩ | b)
            · simp [h1, h2]
            · cases b <;> simp [hi.symm] }
      rw [Fintype.prod_equiv eSub
        (fun s ↦ if eS.symm (xr, a, b) s then (p : ℝ) else 1 - (p : ℝ))
        (fun q ↦ if eS.symm (xr, a, b) (eSub.symm q) then (p : ℝ) else 1 - (p : ℝ))
        (fun s ↦ by rw [eSub.symm_apply_apply])]
      rw [Fintype.prod_sum_type, Fintype.prod_bool]
      simp [eSub, mul_assoc]
    rw [hProd]
    have hR : (∏ s : R, if eS.symm (xr, a, b) s.1 then (p : ℝ) else 1 - (p : ℝ)) = wR xr :=
      Finset.prod_congr rfl fun ⟨s, hs1, hs2⟩ _ ↦ by simp [eS, hs1, hs2]
    rw [hR]
    simp [eS, hi.symm]
  have hWT : ∀ (xr : R → Bool) (z : Bool),
      (∏ j : T, if eTBool.symm (xr, z) j then (p : ℝ) else 1 - (p : ℝ)) =
        wR xr * (if z then (p : ℝ) else 1 - (p : ℝ)) := by
    intro xr z
    rw [Fintype.prod_equiv eT
      (fun j ↦ if eTBool.symm (xr, z) j then (p : ℝ) else 1 - (p : ℝ))
      (fun q ↦ if (match q with | Sum.inl s => xr s | Sum.inr _ => z) then (p : ℝ)
        else 1 - (p : ℝ))
      (fun j ↦ rfl)]
    rw [Fintype.prod_sum_type]
    simp [wR]
  have hProbS : (bernoulliHomMeasure S p).real {x | L x = true} =
      ∑ xr : R → Bool, wR xr * ∑ a : Bool, ∑ b : Bool,
        (if a then (p : ℝ) else 1 - (p : ℝ)) * (if b then (p : ℝ) else 1 - (p : ℝ)) *
          (if boolSliceTwo L (eS.symm (xr, false, false)) i₁ i₂ a b then (1 : ℝ) else 0) := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply, tsum_fintype]
    rw [Fintype.sum_equiv eS _ (fun q ↦
      wR q.1 * ((if q.2.1 then (p : ℝ) else 1 - (p : ℝ)) *
        (if q.2.2 then (p : ℝ) else 1 - (p : ℝ)) *
        (if boolSliceTwo L (eS.symm (q.1, false, false)) i₁ i₂ q.2.1 q.2.2
          then (1 : ℝ) else 0))) ?_]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xr _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
    · intro x
      have hxEq : eS.symm (eS x) = x := eS.symm_apply_apply x
      have hSliceEq : boolSliceTwo L (eS.symm (x ∘ Subtype.val, false, false)) i₁ i₂ (x i₁) (x i₂) =
          L x := by
        simp only [boolSliceTwo]
        congr 1
        ext s
        by_cases hs2 : s = i₂
        · subst hs2; simp
        · by_cases hs1 : s = i₁
          · subst hs1; simp [hs2]
          · simp [eS, hs1, hs2]
      have hW : (∏ i : S, if x i then (p : ℝ) else 1 - (p : ℝ)) =
          wR (fun s ↦ x s.1) * (if x i₁ then (p : ℝ) else 1 - (p : ℝ)) *
            (if x i₂ then (p : ℝ) else 1 - (p : ℝ)) := by
        conv_lhs => rw [← hxEq]
        exact hWS (fun s ↦ x s.1) (x i₁) (x i₂)
      change {x : S → Bool | L x = true}.indicator (fun ω ↦ ∏ i, if ω i then (p : ℝ)
          else 1 - (p : ℝ)) x =
        wR (fun s ↦ x s.1) * ((if x i₁ then (p : ℝ) else 1 - (p : ℝ)) *
          (if x i₂ then (p : ℝ) else 1 - (p : ℝ)) *
          (if boolSliceTwo L (eS.symm (x ∘ Subtype.val, false, false)) i₁ i₂ (x i₁) (x i₂) = true
            then (1 : ℝ) else 0))
      rw [hSliceEq]
      by_cases hx : L x = true
      · rw [Set.indicator_of_mem hx, hW, hx]
        simp only [↓reduceIte, mul_one]
        ring
      · rw [Set.indicator_of_notMem hx]
        simp only [hx, Bool.false_eq_true, ↓reduceIte, mul_zero]
  have hProbT : (bernoulliHomMeasure T p).real {y | L (y ∘ ψ) = true} =
      ∑ xr : R → Bool, wR xr * ∑ z : Bool,
        (if z then (p : ℝ) else 1 - (p : ℝ)) *
          (if boolSliceTwo L (eS.symm (xr, false, false)) i₁ i₂ z z then (1 : ℝ) else 0) := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply, tsum_fintype]
    rw [Fintype.sum_equiv eTBool _ (fun q ↦
      wR q.1 * ((if q.2 then (p : ℝ) else 1 - (p : ℝ)) *
        (if boolSliceTwo L (eS.symm (q.1, false, false)) i₁ i₂ q.2 q.2 then (1 : ℝ) else 0))) ?_]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xr _ ↦ by rw [Finset.mul_sum]
    · intro y
      let q := eTBool y
      have hy : y = eTBool.symm q := (eTBool.symm_apply_apply y).symm
      have hComp : (y ∘ ψ) = eS.symm (q.1, q.2, q.2) := by
        rw [hy]; exact hSwapT q.1 q.2
      have hSliceEq : boolSliceTwo L (eS.symm (q.1, false, false)) i₁ i₂ q.2 q.2 = L (y ∘ ψ) := by
        rw [hComp]; simp only [boolSliceTwo]; congr 1
        ext s; by_cases hs2 : s = i₂ <;> by_cases hs1 : s = i₁ <;> simp [eS, hs1, hs2, hi, hi.symm]
      have hW : (∏ j : T, if y j then (p : ℝ) else 1 - (p : ℝ)) =
          wR q.1 * (if q.2 then (p : ℝ) else 1 - (p : ℝ)) := by
        conv_lhs => rw [hy]
        exact hWT q.1 q.2
      by_cases hyMem : L (y ∘ ψ) = true
      · rw [Set.indicator_of_mem hyMem, hW]
        simp only [hSliceEq, hyMem, ↓reduceIte, mul_one, q]
      · rw [Set.indicator_of_notMem hyMem]
        simp only [hSliceEq, hyMem, Bool.false_eq_true, ↓reduceIte, mul_zero, q]
  have hProbSlice : ∀ (g : Bool → Bool → Bool),
      (bernoulliHomMeasure S p).real {x | boolSliceTwo L x i₁ i₂ = g} =
        ∑ xr : R → Bool, wR xr *
          (if boolSliceTwo L (eS.symm (xr, false, false)) i₁ i₂ = g then (1 : ℝ) else 0) := by
    intro g
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply, tsum_fintype]
    rw [Fintype.sum_equiv eS _ (fun q ↦
      wR q.1 * (if q.2.1 then (p : ℝ) else 1 - (p : ℝ)) *
        (if q.2.2 then (p : ℝ) else 1 - (p : ℝ)) *
        (if boolSliceTwo L (eS.symm (q.1, false, false)) i₁ i₂ = g then (1 : ℝ) else 0)) ?_]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xr _ ↦ ?_
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
      ring
    · intro x
      have hSliceIndep : boolSliceTwo L x i₁ i₂ =
          boolSliceTwo L (eS.symm (fun s ↦ x s.1, false, false)) i₁ i₂ := by
        funext a b
        simp only [boolSliceTwo]
        congr 1
        ext s
        by_cases hs2 : s = i₂ <;> by_cases hs1 : s = i₁ <;> simp [eS, hs1, hs2, hi]
      have hW : (∏ i : S, if x i then (p : ℝ) else 1 - (p : ℝ)) =
          wR (fun s ↦ x s.1) * (if x i₁ then (p : ℝ) else 1 - (p : ℝ)) *
            (if x i₂ then (p : ℝ) else 1 - (p : ℝ)) := by
        conv_lhs => rw [← eS.symm_apply_apply x]
        exact hWS (fun s ↦ x s.1) (x i₁) (x i₂)
      change {x : S → Bool | boolSliceTwo L x i₁ i₂ = g}.indicator
          (fun ω ↦ ∏ i, if ω i then (p : ℝ) else 1 - (p : ℝ)) x =
        wR (fun s ↦ x s.1) * (if x i₁ then (p : ℝ) else 1 - (p : ℝ)) *
          (if x i₂ then (p : ℝ) else 1 - (p : ℝ)) *
          (if boolSliceTwo L (eS.symm (fun s ↦ x s.1, false, false)) i₁ i₂ = g then (1 : ℝ) else 0)
      rw [← hSliceIndep]
      by_cases hxMem : boolSliceTwo L x i₁ i₂ = g
      · rw [Set.indicator_of_mem hxMem, hW, hxMem]
        simp
      · rw [Set.indicator_of_notMem hxMem]
        simp [hxMem]
  rw [hProbS, hProbT, hProbSlice boolOrTwo, hProbSlice boolAndTwo, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xr _ ↦ ?_
  rw [← mul_sub, ← mul_sub, mul_left_comm ((p : ℝ) * (1 - (p : ℝ))) (wR xr)]
  congr 1
  exact two_coord_slice_identity (boolSliceTwo L (eS.symm (xr, false, false)) i₁ i₂)
    (boolSliceTwo_monotone hL _ i₁ i₂) (p : ℝ)

end Contract

/-! ### Proposition `P:compar`: General Monotone Boolean Comparison Inequality -/

section Comparison

private lemma prob_comp_eq_of_bijective {S T : Type*} [Finite S] [Finite T]
    (L : (S → Bool) → Bool) {ψ : S → T} (hψ : Function.Bijective ψ) (p : unitInterval) :
    (bernoulliHomMeasure T p).real {y | L (y ∘ ψ) = true} =
      (bernoulliHomMeasure S p).real {x | L x = true} := by
  classical
  cases nonempty_fintype S
  cases nonempty_fintype T
  let e : S ≃ T := Equiv.ofBijective ψ hψ
  let eB : (T → Bool) ≃ (S → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_apply, bernoulliProdMeasure_real_apply, tsum_fintype, tsum_fintype]
  refine Fintype.sum_equiv eB _ _ fun y ↦ ?_
  have hComp : eB y = y ∘ ψ := by
    ext i
    simp [eB, e]
  have hProd : (∏ j : T, if y j then (p : ℝ) else 1 - (p : ℝ)) =
      ∏ i : S, if y (ψ i) then (p : ℝ) else 1 - (p : ℝ) :=
    (Fintype.prod_equiv e (fun i ↦ if y (ψ i) then (p : ℝ) else 1 - (p : ℝ))
      (fun j ↦ if y j then (p : ℝ) else 1 - (p : ℝ)) fun i ↦ rfl).symm
  by_cases hy : L (y ∘ ψ) = true
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (by simpa [hComp] using hy), hProd]
    rfl
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (by simpa [hComp] using hy)]

private lemma minOneSets_comp_subset_image {S T : Type*} [Finite S] [DecidableEq T]
    {L : (S → Bool) → Bool} (hL : Monotone L) (ψ : S → T)
    {A' : Finset T} (hA' : A' ∈ minOneSets (fun y ↦ L (y ∘ ψ))) :
    ∃ A ∈ minOneSets L, A' ⊆ A.image ψ := by
  classical
  cases nonempty_fintype S
  let y : T → Bool := fun j ↦ @decide (j ∈ A') (Classical.propDecidable _)
  have hyTrue : L (y ∘ ψ) = true := hA'.1
  obtain ⟨A, hAmin, hAy⟩ := (eval_eq_true_iff_exists_mem_minOneSets hL (y ∘ ψ)).mp hyTrue
  have hImgSub : A.image ψ ⊆ A' := by
    intro j hj
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hj
    have h1 : y (ψ i) = true := hAy i hiA
    simpa [y] using h1
  have hMemOne : A.image ψ ∈ oneSets (fun z ↦ L (z ∘ ψ)) := by
    rw [mem_oneSets_iff]
    have hLe : (fun i ↦ @decide (i ∈ A) (Classical.propDecidable _)) ≤
        (fun i ↦ @decide (ψ i ∈ A.image ψ) (Classical.propDecidable _)) := fun i ↦ by
      by_cases hi : i ∈ A
      · simp [hi, Finset.mem_image_of_mem ψ hi]
      · simp [hi, Bool.false_le]
    exact Bool.eq_true_of_true_le (hAmin.1 ▸ hL hLe)
  have hEq : A.image ψ = A' := hA'.2 (A.image ψ) hMemOne hImgSub
  exact ⟨A, hAmin, hEq.symm.subset⟩

private lemma prob_comp_le_of_pairContraction {S T : Type*} [Finite S] [Finite T] [DecidableEq T]
    {L : (S → Bool) → Bool} (hL : Monotone L) (ψ : S → T)
    {i₁ i₂ : S} (hi : i₁ ≠ i₂) {j₀ : T}
    (hFiber0 : ∀ i : S, ψ i = j₀ ↔ i = i₁ ∨ i = i₂)
    (hFiber1 : ∀ j : T, j ≠ j₀ → ∃! i : S, ψ i = j)
    (hCard : ∀ A ∈ minOneSets L, (A.image ψ).card = A.card)
    (p : unitInterval) :
    (bernoulliHomMeasure T p).real {y | L (y ∘ ψ) = true} ≤
      (bernoulliHomMeasure S p).real {x | L x = true} := by
  classical
  cases nonempty_fintype S
  cases nonempty_fintype T
  have hNoAnd : ∀ x : S → Bool, boolSliceTwo L x i₁ i₂ ≠ boolAndTwo := by
    intro x hEq
    let x11 : S → Bool := Function.update (Function.update x i₁ true) i₂ true
    have hx11 : L x11 = true := by
      have h1 := congrFun (congrFun hEq true) true
      simpa [boolSliceTwo, boolAndTwo, x11] using h1
    obtain ⟨A, hAmin, hAx11⟩ := (eval_eq_true_iff_exists_mem_minOneSets hL x11).mp hx11
    have hIn1 : i₁ ∈ A := by
      by_contra hNot1
      have h01 : boolSliceTwo L x i₁ i₂ false true = false := by
        have h1 := congrFun (congrFun hEq false) true
        simpa [boolAndTwo] using h1
      have hLe : (fun i ↦ @decide (i ∈ A) (Classical.propDecidable _)) ≤
          Function.update (Function.update x i₁ false) i₂ true := fun i ↦ by
        by_cases hiA : i ∈ A
        · have hiNe1 : i ≠ i₁ := fun h ↦ hNot1 (h ▸ hiA)
          have hxi : x11 i = true := hAx11 i hiA
          by_cases hi2 : i = i₂
          · subst hi2; simp [hiA]
          · simp only [hiA, decide_true, Function.update_of_ne hi2, Function.update_of_ne hiNe1]
            have hxi' : x i = true := by simpa [x11, hi2, hiNe1] using hxi
            simp [hxi']
        · simp [hiA, Bool.false_le]
      have hTrue := Bool.eq_true_of_true_le (hAmin.1 ▸ hL hLe)
      simp only [boolSliceTwo] at h01
      rw [hTrue] at h01
      exact Bool.noConfusion h01
    have hIn2 : i₂ ∈ A := by
      by_contra hNot2
      have h10 : boolSliceTwo L x i₁ i₂ true false = false := by
        have h1 := congrFun (congrFun hEq true) false
        simpa [boolAndTwo] using h1
      have hLe : (fun i ↦ @decide (i ∈ A) (Classical.propDecidable _)) ≤
          Function.update (Function.update x i₁ true) i₂ false := fun i ↦ by
        by_cases hiA : i ∈ A
        · have hiNe2 : i ≠ i₂ := fun h ↦ hNot2 (h ▸ hiA)
          have hxi : x11 i = true := hAx11 i hiA
          by_cases hi1 : i = i₁
          · subst hi1; simp [hi, hiA]
          · simp only [hiA, decide_true, Function.update_of_ne hiNe2, Function.update_of_ne hi1]
            have hxi' : x i = true := by simpa [x11, hiNe2, hi1] using hxi
            simp [hxi']
        · simp [hiA, Bool.false_le]
      have hTrue := Bool.eq_true_of_true_le (hAmin.1 ▸ hL hLe)
      simp only [boolSliceTwo] at h10
      rw [hTrue] at h10
      exact Bool.noConfusion h10
    have hψ1 : ψ i₁ = ψ i₂ := by
      rw [(hFiber0 i₁).mpr (Or.inl rfl), (hFiber0 i₂).mpr (Or.inr rfl)]
    have hImgEq : (A.erase i₁).image ψ = A.image ψ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨i, ⟨_, hiA⟩, rfl⟩; exact ⟨i, hiA, rfl⟩
      · rintro ⟨i, hiA, rfl⟩
        by_cases hii : i = i₁
        · subst hii; exact ⟨i₂, ⟨hi.symm, hIn2⟩, hψ1.symm⟩
        · exact ⟨i, ⟨hii, hiA⟩, rfl⟩
    have hCardLt : (A.image ψ).card < A.card := by
      rw [← hImgEq]
      exact (Finset.card_image_le).trans_lt (Finset.card_erase_lt_of_mem hIn1)
    exact hCardLt.ne (hCard A hAmin)
  have hEmpty : {x : S → Bool | boolSliceTwo L x i₁ i₂ = boolAndTwo} = ∅ := by
    ext x; simp [hNoAnd x]
  have hC := contraction_two_points hL ψ hi hFiber0 hFiber1 p
  rw [hEmpty, MeasureTheory.measureReal_empty, sub_zero] at hC
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hNonneg : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) *
      (bernoulliHomMeasure S p).real {x | boolSliceTwo L x i₁ i₂ = boolOrTwo} :=
    mul_nonneg (mul_nonneg hp0 hp1) MeasureTheory.measureReal_nonneg
  linarith

private lemma prob_comp_le_of_surjective_card_sub.{u, v} {T : Type v} [Fintype T] [DecidableEq T] :
    ∀ (k : ℕ) {S : Type u} [Fintype S] (L : (S → Bool) → Bool),
      Monotone L → ∀ (ψ : S → T), Function.Surjective ψ →
      Fintype.card S - Fintype.card T = k →
      (∀ A ∈ minOneSets L, (A.image ψ).card = A.card) →
      ∀ (p : unitInterval),
        (bernoulliHomMeasure T p).real {y | L (y ∘ ψ) = true} ≤
          (bernoulliHomMeasure S p).real {x | L x = true} := by
  classical
  intro k
  induction k with
  | zero =>
    intro S _ L _ ψ hSurj hDiff _ p
    have hCardLe : Fintype.card T ≤ Fintype.card S := Fintype.card_le_of_surjective ψ hSurj
    have hCardEq : Fintype.card S = Fintype.card T := by omega
    have hBij : Function.Bijective ψ :=
      (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hSurj, hCardEq⟩
    exact (prob_comp_eq_of_bijective L hBij p).le
  | succ m ih =>
    intro S _ L hL ψ hSurj hDiff hCard p
    have hCardLe : Fintype.card T ≤ Fintype.card S := Fintype.card_le_of_surjective ψ hSurj
    have hNotInj : ¬ Function.Injective ψ := by
      intro hInj
      have hLe : Fintype.card S ≤ Fintype.card T := Fintype.card_le_of_injective ψ hInj
      omega
    rw [Function.Injective] at hNotInj
    push Not at hNotInj
    obtain ⟨i₁, i₂, hψEq, hi⟩ := hNotInj
    let S' : Type u := {i : S // i ≠ i₂}
    let j₀ : S' := ⟨i₁, hi⟩
    let φ : S → S' := fun i ↦ if h : i = i₂ then j₀ else ⟨i, h⟩
    let ψ' : S' → T := fun s ↦ ψ s.1
    have hComp : ∀ i : S, ψ' (φ i) = ψ i := fun i ↦ by
      by_cases h : i = i₂
      · subst h; simp [φ, ψ', j₀, hψEq]
      · simp [φ, ψ', h]
    have hFiber0 : ∀ i : S, φ i = j₀ ↔ i = i₁ ∨ i = i₂ := fun i ↦ by
      dsimp only [φ, j₀]
      split_ifs with h
      · subst h; simp
      · constructor
        · intro hEq; exact Or.inl (congrArg Subtype.val hEq)
        · rintro (rfl | rfl)
          · exact rfl
          · exact absurd rfl h
    have hFiber1 : ∀ j : S', j ≠ j₀ → ∃! i : S, φ i = j := fun j hj ↦ by
      refine ⟨j.1, ?_, fun i hiEq ↦ ?_⟩
      · simp [φ, j.2]
      · by_cases h : i = i₂
        · subst h
          have : j₀ = j := by simpa [φ] using hiEq
          exact absurd this.symm hj
        · have hVal := congrArg Subtype.val hiEq
          simpa [φ, h] using hVal
    have hCardφ : ∀ A ∈ minOneSets L, (A.image φ).card = A.card := fun A hAmin ↦ by
      have hEqImg : (A.image φ).image ψ' = A.image ψ := by
        rw [Finset.image_image]
        exact Finset.image_congr fun i _ ↦ hComp i
      have hA : (A.image ψ).card = A.card := hCard A hAmin
      have hLe1 : A.card ≤ (A.image φ).card := by
        rw [← hA, ← hEqImg]
        exact Finset.card_image_le
      exact le_antisymm Finset.card_image_le hLe1
    have hStep1 := prob_comp_le_of_pairContraction hL φ hi hFiber0 hFiber1 hCardφ p
    let L' : (S' → Bool) → Bool := fun z ↦ L (z ∘ φ)
    have hL' : Monotone L' := fun z₁ z₂ hz ↦ hL fun i ↦ hz (φ i)
    have hCardψ' : ∀ A' ∈ minOneSets L', (A'.image ψ').card = A'.card := fun A' hA' ↦ by
      obtain ⟨A, hAmin, hSub⟩ := minOneSets_comp_subset_image hL φ hA'
      have hEqImg : (A.image φ).image ψ' = A.image ψ := by
        rw [Finset.image_image]
        exact Finset.image_congr fun i _ ↦ hComp i
      have hEqCard : ((A.image φ).image ψ').card = (A.image φ).card := by
        rw [hEqImg, hCard A hAmin, hCardφ A hAmin]
      have hInjOn : Set.InjOn ψ' (A.image φ : Set S') :=
        Finset.injOn_of_card_image_eq hEqCard
      exact Finset.card_image_of_injOn (hInjOn.mono hSub)
    have hSurj' : Function.Surjective ψ' := fun t ↦ by
      obtain ⟨i, rfl⟩ := hSurj t
      exact ⟨φ i, hComp i⟩
    have hCardS' : Fintype.card S' = Fintype.card S - 1 := by
      have hEq : Fintype.card S = Fintype.card S' + 1 := by
        let e : S ≃ S' ⊕ Unit :=
          { toFun := fun i ↦ if h : i = i₂ then Sum.inr () else Sum.inl ⟨i, h⟩
            invFun := Sum.elim Subtype.val (fun _ ↦ i₂)
            left_inv := fun i ↦ by by_cases h : i = i₂ <;> simp [h]
            right_inv := by
              rintro (⟨i, h⟩ | ⟨⟩)
              · simp [h]
              · simp }
        rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_punit]
      omega
    have hDiff' : Fintype.card S' - Fintype.card T = m := by omega
    have hStep2 := ih L' hL' ψ' hSurj' hDiff' hCardψ' p
    have hEqComp : {y : T → Bool | L (y ∘ ψ) = true} = {y : T → Bool | L' (y ∘ ψ') = true} := by
      ext y
      have : y ∘ ψ = (y ∘ ψ') ∘ φ := by ext i; exact congrArg y (hComp i).symm
      simp [L', this]
    rw [hEqComp]
    exact hStep2.trans hStep1

/-- **Monotone Boolean comparison inequality (minimal one-sets)** (`minmax.tex`,
Proposition `P:compar`): if $L : (S \to \{0, 1\}) \to \{0, 1\}$ is monotone and $\psi : S \to T$
satisfies $|\psi(A)| = |A|$ for every minimal one-set $A \in \mathcal{A}(L)$, then for any
$p \in [0, 1]$,
$$\mathbb{P}_p[L(Y \circ \psi) = 1] \le \mathbb{P}_p[L(X) = 1].$$ -/
theorem prob_comp_le_of_card_image_minOneSets {S T : Type*} [Finite S] [Finite T] [DecidableEq T]
    {L : (S → Bool) → Bool} (hL : Monotone L) (ψ : S → T)
    (hCard : ∀ A ∈ minOneSets L, (A.image ψ).card = A.card) (p : unitInterval) :
    (bernoulliHomMeasure T p).real {y | L (y ∘ ψ) = true} ≤
      (bernoulliHomMeasure S p).real {x | L x = true} := by
  classical
  cases nonempty_fintype S
  cases nonempty_fintype T
  let R : Type _ := Set.range ψ
  let ψ' : S → R := Set.rangeFactorization ψ
  have hSurj : Function.Surjective ψ' := Set.rangeFactorization_surjective
  have hCard' : ∀ A ∈ minOneSets L, (A.image ψ').card = A.card := fun A hAmin ↦ by
    have hEq : (A.image ψ').image Subtype.val = A.image ψ := by
      rw [Finset.image_image]
      exact Finset.image_congr fun i _ ↦ rfl
    have hLe : A.card ≤ (A.image ψ').card := by
      rw [← hCard A hAmin, ← hEq]
      exact Finset.card_image_le
    exact le_antisymm Finset.card_image_le hLe
  have hMain := prob_comp_le_of_surjective_card_sub (Fintype.card S - Fintype.card R)
    L hL ψ' hSurj rfl hCard' p
  have hMap : (bernoulliHomMeasure T p).map (Set.range ψ).domRestrict =
      bernoulliHomMeasure R p := by
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_domRestrict_bernoulliProdMeasure (fun _ ↦ p) (Set.range ψ)
  have hMeas : Measurable (Set.range ψ).domRestrict :=
    Measurable.of_eval fun r ↦ measurable_pi_apply (X := fun _ : T ↦ Bool) r.1
  have hPre : {y : T → Bool | L (y ∘ ψ) = true} =
      (Set.range ψ).domRestrict ⁻¹' {z : R → Bool | L (z ∘ ψ') = true} := by
    ext y; rfl
  have hMeasSet : MeasurableSet {z : R → Bool | L (z ∘ ψ') = true} :=
    Set.Countable.measurableSet (Set.to_countable _)
  rw [hPre, MeasureTheory.measureReal_def, ← MeasureTheory.Measure.map_apply hMeas hMeasSet,
    hMap, ← MeasureTheory.measureReal_def]
  exact hMain

/-- **Monotone Boolean comparison inequality (minimal zero-sets)** (`minmax.tex`,
Proposition `P:compar`): if $L : (S \to \{0, 1\}) \to \{0, 1\}$ is monotone and $\psi : S \to T$
satisfies $|\psi(Z)| = |Z|$ for every minimal zero-set $Z \in \mathcal{Z}(L)$, then for any
$p \in [0, 1]$,
$$\mathbb{P}_p[L(X) = 1] \le \mathbb{P}_p[L(Y \circ \psi) = 1].$$ -/
theorem prob_le_comp_of_card_image_minZeroSets {S T : Type*} [Finite S] [Finite T]
    [DecidableEq T] {L : (S → Bool) → Bool} (hL : Monotone L) (ψ : S → T)
    (hCard : ∀ Z ∈ minZeroSets L, (Z.image ψ).card = Z.card) (p : unitInterval) :
    (bernoulliHomMeasure S p).real {x | L x = true} ≤
      (bernoulliHomMeasure T p).real {y | L (y ∘ ψ) = true} := by
  classical
  cases nonempty_fintype S
  cases nonempty_fintype T
  let Ldual : (S → Bool) → Bool := fun x ↦ !L (flipConfig x)
  have hLdual : Monotone Ldual := fun x₁ x₂ hx ↦ by
    have hFlip : flipConfig x₂ ≤ flipConfig x₁ := flipConfig_antitone hx
    have hLFlip : L (flipConfig x₂) ≤ L (flipConfig x₁) := hL hFlip
    cases h1 : L (flipConfig x₁) <;> cases h2 : L (flipConfig x₂) <;> simp_all [Ldual]
  have hOneDual : oneSets Ldual = zeroSets L := by
    ext Z
    simp only [mem_oneSets_iff, mem_zeroSets_iff, Ldual, Bool.not_eq_true']
    rfl
  have hMinDual : minOneSets Ldual = minZeroSets L := by
    ext Z
    simp only [mem_minOneSets_iff, mem_minZeroSets_iff, hOneDual]
  have hCardDual : ∀ A ∈ minOneSets Ldual, (A.image ψ).card = A.card := fun A hA ↦
    hCard A (hMinDual ▸ hA)
  have hIneq := prob_comp_le_of_card_image_minOneSets hLdual ψ hCardDual (unitInterval.symm p)
  have hMeasS : MeasurableSet {x : S → Bool | Ldual x = true} :=
    Set.Countable.measurableSet (Set.to_countable _)
  have hMeasT : MeasurableSet {y : T → Bool | Ldual (y ∘ ψ) = true} :=
    Set.Countable.measurableSet (Set.to_countable _)
  have hEqS : (bernoulliHomMeasure S (unitInterval.symm p)).real {x | Ldual x = true} =
      1 - (bernoulliHomMeasure S p).real {x | L x = true} := by
    rw [← map_flipConfig_bernoulliHomMeasure S p, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply measurable_flipConfig hMeasS, ← MeasureTheory.measureReal_def]
    have hSet : flipConfig ⁻¹' {x : S → Bool | Ldual x = true} = {x : S → Bool | L x = true}ᶜ := by
      ext x
      simp [Ldual]
    rw [hSet, MeasureTheory.probReal_compl_eq_one_sub
      (Set.Countable.measurableSet (Set.to_countable _))]
  have hEqT : (bernoulliHomMeasure T (unitInterval.symm p)).real {y | Ldual (y ∘ ψ) = true} =
      1 - (bernoulliHomMeasure T p).real {y | L (y ∘ ψ) = true} := by
    rw [← map_flipConfig_bernoulliHomMeasure T p, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply measurable_flipConfig hMeasT, ← MeasureTheory.measureReal_def]
    have hSet : flipConfig ⁻¹' {y : T → Bool | Ldual (y ∘ ψ) = true} =
        {y : T → Bool | L (y ∘ ψ) = true}ᶜ := by
      ext y
      have hCompFlip : flipConfig ((flipConfig y) ∘ ψ) = y ∘ ψ := by
        ext i; simp
      simp [Ldual, hCompFlip]
    rw [hSet, MeasureTheory.probReal_compl_eq_one_sub
      (Set.Countable.measurableSet (Set.to_countable _))]
  rw [hEqS, hEqT] at hIneq
  linarith

end Comparison

end Papers.arxiv_2409_02660
