module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarif Ahsan, Xiran Liu, Noah A. Rosenberg,
   "Combinatorics of a dissimilarity measure for pairs of draws from discrete probability
   vectors on finite sets of objects", arXiv:2410.00221, https://arxiv.org/abs/2410.00221.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Cast.Prod
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2410_00221.Draws

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Enumeration of Identity States

This module formalizes Section 2 ("Enumeration of identity states") and the nonzero column count
$N(\hat{\mathbf{g}})$ from Section 3.2 of Zarif Ahsan, Xiran Liu, and Noah A. Rosenberg,
*Combinatorics of a dissimilarity measure for pairs of draws from discrete probability vectors on
finite sets of objects* (`arXiv:2410.00221`).

## Main declarations

* `Papers.arxiv_2410_00221.swapPair`, `Papers.arxiv_2410_00221.instMulActionCountVector`,
  `Papers.arxiv_2410_00221.instMulActionUnorderedDraw`,
  `Papers.arxiv_2410_00221.IdentityStateActions.instMulActionProdPermCountVector`,
  `Papers.arxiv_2410_00221.IdentityStateActions.instMulActionProdPermUnorderedDraw`: left group
  actions of $S_2$, $S_I$, and $S_2 \times S_I$ on draws, count vectors, and ordered pairs thereof.
* `Papers.arxiv_2410_00221.unorderedDrawEquivCountVector_smul`,
  `Papers.arxiv_2410_00221.prodMap_unorderedDrawEquivCountVector_smul`,
  `Papers.arxiv_2410_00221.unorderedDrawMulActionHom`,
  `Papers.arxiv_2410_00221.unorderedDrawPairMulActionHom`: equivariance of
  `unorderedDrawEquivCountVector` under $S_I$ and $S_2 \times S_I$.
* `Papers.arxiv_2410_00221.IdentityState`, `Papers.arxiv_2410_00221.CountPairQuot`,
  `Papers.arxiv_2410_00221.identityStateEquivCountPairQuot`: the orbit quotient
  $\mathcal{C}_I^K = (\mathcal{G}_I^K \times \mathcal{G}_I^K) / (S_2 \times S_I)$ and its
  canonical bijection with the count-vector pair quotient.
* `Papers.arxiv_2410_00221.nonzeroColCount`, `Papers.arxiv_2410_00221.nonzeroColCount_le`,
  `Papers.arxiv_2410_00221.nonzeroColCount_le_two_mul`,
  `Papers.arxiv_2410_00221.nonzeroColCount_smul`,
  `Papers.arxiv_2410_00221.exists_perm_nonzeroCols_lt`: nonzero column count
  $N(\hat{\mathbf{g}})$, its $(S_2 \times S_I)$-invariance, and compression of nonzero columns to
  initial coordinates.
* `Papers.arxiv_2410_00221.MultiplicityMatrix`,
  `Papers.arxiv_2410_00221.MultiplicityMatrix.transpose`,
  `Papers.arxiv_2410_00221.toMultiplicityMatrix`,
  `Papers.arxiv_2410_00221.sIOrbitEquivMultiplicityMatrix`,
  `Papers.arxiv_2410_00221.identityStateEquivMultiplicityMatrixQuot`: the $(K+1) \times (K+1)$
  multiplicity matrix space $\mathcal{M}_{I,K}$ and the canonical bijections
  $(\mathrm{CountVector}\,I\,K)^2 / S_I \simeq \mathcal{M}_{I,K}$ and
  $\mathcal{C}_I^K \simeq \mathcal{M}_{I,K} / {}^T$.
* `Papers.arxiv_2410_00221.identityStateEquivOfTwoMulLe`,
  `Papers.arxiv_2410_00221.card_identityState_eq_of_two_mul_le`,
  `Papers.arxiv_2410_00221.card_identityState_eq_of_le`: stabilization
  $|\mathcal{C}_I^K| = |\mathcal{C}_{2K}^K|$ for $I \ge 2K$.
* `Papers.arxiv_2410_00221.two_mul_card_identityState_eq_add_symm`,
  `Papers.arxiv_2410_00221.even_card_asymm_multiplicityMatrix`,
  `Papers.arxiv_2410_00221.card_identityState_eq_symm_add_asymm_div_two`: the involution
  orbit-counting formulas expressing $|\mathcal{C}_I^K|$ in terms of symmetric and asymmetric
  matrices in $\mathcal{M}_{I,K}$.

## Source correspondence

* `main-arxivVersion.tex`:
  * Section `\label{sec:enumeration}` ($S_2 \times S_I$ action, $\mathcal{C}_I^K$, Lemma 2.1,
    Step 4 involution counting, $(K+1)\times(K+1)$ matrix space $\mathcal{M}$, and
    $\mathcal{C}_I^K \simeq \mathcal{M}/^T$, lines 157–262)
  * Section 3.2 (nonzero column count $N(\hat{\mathbf{g}})$, line 371)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_00221

/-! ### 1. Group Actions and Equivariance -/

section GroupActions

lemma perm_fin2_cases (τ : Equiv.Perm (Fin 2)) :
    τ = 1 ∨ τ = Equiv.swap 0 1 := by
  by_cases h0 : τ 0 = 0
  · left; ext x; fin_cases x
    · simp [h0]
    · have h1 : τ 1 = 1 := by
        have hne : τ 1 ≠ 0 := fun h => absurd (τ.injective (h.trans h0.symm)) (by decide)
        omega
      simp [h1]
  · right; have h01 : τ 0 = 1 := by omega
    ext x; fin_cases x
    · simp [h01]
    · have h10 : τ 1 = 0 := by
        have hne : τ 1 ≠ 1 := fun h => absurd (τ.injective (h.trans h01.symm)) (by decide)
        omega
      simp [h10]

/-- Action of $S_2$ on ordered pairs $\alpha \times \alpha$, swapping the two coordinates when
$\tau(0) = 1$ and acting as the identity when $\tau(0) = 0$. -/
def swapPair {α : Type*} (τ : Equiv.Perm (Fin 2)) (p : α × α) : α × α :=
  if τ 0 = 0 then p else (p.2, p.1)

theorem swapPair_def {α : Type*} (τ : Equiv.Perm (Fin 2)) (p : α × α) :
    swapPair τ p = if τ 0 = 0 then p else (p.2, p.1) :=
  rfl

@[simp]
theorem swapPair_one {α : Type*} (p : α × α) : swapPair 1 p = p := by
  simp [swapPair]

@[simp]
theorem swapPair_swap {α : Type*} (p : α × α) :
    swapPair (Equiv.swap 0 1) p = (p.2, p.1) := by
  simp [swapPair]

@[simp]
theorem swapPair_mul {α : Type*} (τ₁ τ₂ : Equiv.Perm (Fin 2)) (p : α × α) :
    swapPair (τ₁ * τ₂) p = swapPair τ₁ (swapPair τ₂ p) := by
  rcases perm_fin2_cases τ₁ with rfl | rfl <;>
    rcases perm_fin2_cases τ₂ with rfl | rfl <;>
    simp

@[simp]
theorem swapPair_involutive {α : Type*} (τ : Equiv.Perm (Fin 2)) (p : α × α) :
    swapPair τ (swapPair τ p) = p := by
  rcases perm_fin2_cases τ with rfl | rfl <;> simp

@[simp]
theorem prodMap_swapPair {α β : Type*} (f : α → β) (τ : Equiv.Perm (Fin 2)) (p : α × α) :
    Prod.map f f (swapPair τ p) = swapPair τ (Prod.map f f p) := by
  rcases perm_fin2_cases τ with rfl | rfl <;> simp

/-- Bundled left `MulAction` of $S_2$ on $\alpha \times \alpha$ via `swapPair`. -/
@[instance_reducible]
def swapPairMulAction (α : Type*) : MulAction (Equiv.Perm (Fin 2)) (α × α) where
  smul := swapPair
  one_smul := swapPair_one
  mul_smul := swapPair_mul

/-- Left action of $S_I$ on `CountVector I K` permuting object coordinates:
$(\sigma \cdot \mathbf{g})^{(i)} = \mathbf{g}^{(\sigma^{-1}(i))}$. -/
instance instMulActionCountVector (I K : ℕ) :
    MulAction (Equiv.Perm (Fin I)) (CountVector I K) where
  smul σ g :=
    { count := fun i => g.count (σ⁻¹ i)
      sum_eq := (Fintype.sum_equiv σ⁻¹ _ _ fun _ => rfl).trans g.sum_eq }
  one_smul _ := by ext i; rfl
  mul_smul _ _ _ := by ext i; rfl

@[simp]
theorem perm_smul_countVector_apply {I K : ℕ} (σ : Equiv.Perm (Fin I))
    (g : CountVector I K) (i : Fin I) : (σ • g).count i = g.count (σ⁻¹ i) :=
  rfl

/-- Coordinatewise relabeling of an ordered draw $X \in \mathcal{A}_I^K$ by $\sigma \in S_I$:
$(\sigma \cdot X)_k = \sigma(X_k)$. -/
def permOrderedDraw {I K : ℕ} (σ : Equiv.Perm (Fin I)) (X : OrderedDraw I K) :
    OrderedDraw I K :=
  ⟨fun k => σ (X k)⟩

@[simp]
theorem permOrderedDraw_apply {I K : ℕ} (σ : Equiv.Perm (Fin I))
    (X : OrderedDraw I K) (k : Fin K) : permOrderedDraw σ X k = σ (X k) :=
  rfl

@[simp]
theorem permOrderedDraw_one {I K : ℕ} (X : OrderedDraw I K) :
    permOrderedDraw (1 : Equiv.Perm (Fin I)) X = X :=
  rfl

@[simp]
theorem permOrderedDraw_mul {I K : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin I)) (X : OrderedDraw I K) :
    permOrderedDraw (σ₁ * σ₂) X = permOrderedDraw σ₁ (permOrderedDraw σ₂ X) :=
  rfl

/-- Left action of $S_I$ on `UnorderedDraw I K` induced by relabeling object coordinates. -/
instance instMulActionUnorderedDraw (I K : ℕ) :
    MulAction (Equiv.Perm (Fin I)) (UnorderedDraw I K) where
  smul σ := Quotient.map' (permOrderedDraw σ) fun X₁ X₂ ⟨τ, hτ⟩ =>
    ⟨τ, OrderedDraw.ext (funext fun k => by
      have hk : (τ • X₂) k = X₁ k := DFunLike.congr_fun hτ k
      rw [perm_smul_orderedDraw_apply] at hk
      exact congrArg σ hk)⟩
  one_smul G := by
    induction G using unorderedDraw_ind with
    | h X => rfl
  mul_smul σ₁ σ₂ G := by
    induction G using unorderedDraw_ind with
    | h X => rfl

@[simp]
theorem perm_smul_toUnorderedDraw {I K : ℕ} (σ : Equiv.Perm (Fin I)) (X : OrderedDraw I K) :
    σ • toUnorderedDraw X = toUnorderedDraw (permOrderedDraw σ X) :=
  rfl

@[simp]
theorem countVec_smul {I K : ℕ} (σ : Equiv.Perm (Fin I)) (G : UnorderedDraw I K) :
    countVec (σ • G) = σ • countVec G := by
  induction G using unorderedDraw_ind with
  | h X =>
    ext i
    change (Finset.univ.filter fun k : Fin K => σ (X k) = i).card =
      (Finset.univ.filter fun k : Fin K => X k = σ⁻¹ i).card
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun k => ?_)
    exact ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩

/-- Equivariance of `unorderedDrawEquivCountVector` under the $S_I$-action. -/
theorem unorderedDrawEquivCountVector_smul {I K : ℕ} (σ : Equiv.Perm (Fin I))
    (G : UnorderedDraw I K) :
    unorderedDrawEquivCountVector I K (σ • G) = σ • unorderedDrawEquivCountVector I K G :=
  countVec_smul σ G

@[simp]
theorem unorderedDrawEquivCountVector_symm_smul {I K : ℕ} (σ : Equiv.Perm (Fin I))
    (g : CountVector I K) :
    (unorderedDrawEquivCountVector I K).symm (σ • g) =
      σ • (unorderedDrawEquivCountVector I K).symm g := by
  apply (unorderedDrawEquivCountVector I K).injective
  simp

/-- Bundled $S_I$-equivariant map from `UnorderedDraw I K` to `CountVector I K`. -/
noncomputable def unorderedDrawMulActionHom (I K : ℕ) :
    UnorderedDraw I K →[Equiv.Perm (Fin I)] CountVector I K where
  toFun := unorderedDrawEquivCountVector I K
  map_smul' := unorderedDrawEquivCountVector_smul

/-- Action of $S_2 \times S_I$ on pairs $\alpha \times \alpha$ where $S_I$ acts diagonally
and $S_2$ swaps the two coordinates when $\tau(0) = 1$. -/
def prodSwapAct {I : ℕ} {α : Type*} [MulAction (Equiv.Perm (Fin I)) α]
    (γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) (p : α × α) : α × α :=
  swapPair γ.1 (γ.2 • p.1, γ.2 • p.2)

@[simp]
theorem prodSwapAct_one {I : ℕ} {α : Type*} [MulAction (Equiv.Perm (Fin I)) α] (p : α × α) :
    prodSwapAct (I := I) (1 : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) p = p := by
  simp [prodSwapAct]

@[simp]
theorem prodSwapAct_mul {I : ℕ} {α : Type*} [MulAction (Equiv.Perm (Fin I)) α]
    (γ₁ γ₂ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) (p : α × α) :
    prodSwapAct (I := I) (γ₁ * γ₂) p =
      prodSwapAct (I := I) γ₁ (prodSwapAct (I := I) γ₂ p) := by
  rcases γ₁ with ⟨τ₁, σ₁⟩
  rcases γ₂ with ⟨τ₂, σ₂⟩
  rcases perm_fin2_cases τ₁ with rfl | rfl <;>
    rcases perm_fin2_cases τ₂ with rfl | rfl <;>
    simp [prodSwapAct, mul_smul]

namespace IdentityStateActions

/-- Left action of $S_2 \times S_I$ on pairs of count vectors `CountVector I K × CountVector I K`.
-/
scoped instance instMulActionProdPermCountVector (I K : ℕ) :
    MulAction (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) (CountVector I K × CountVector I K) where
  smul := prodSwapAct
  one_smul := prodSwapAct_one
  mul_smul := prodSwapAct_mul

theorem prodPerm_smul_countVector_def {I K : ℕ}
    (γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) (p : CountVector I K × CountVector I K) :
    γ • p = swapPair γ.1 (γ.2 • p.1, γ.2 • p.2) :=
  rfl

@[scoped simp]
theorem one_perm_smul_countVector {I K : ℕ} (σ : Equiv.Perm (Fin I))
    (p : CountVector I K × CountVector I K) :
    ((1 : Equiv.Perm (Fin 2)), σ) • p = σ • p :=
  rfl

@[scoped simp]
theorem swap_one_smul_countVector {I K : ℕ} (p : CountVector I K × CountVector I K) :
    (Equiv.swap (0 : Fin 2) 1, (1 : Equiv.Perm (Fin I))) • p = (p.2, p.1) := by
  simp [prodPerm_smul_countVector_def]

/-- Left action of $S_2 \times S_I$ on pairs of unordered draws
`UnorderedDraw I K × UnorderedDraw I K`. -/
scoped instance instMulActionProdPermUnorderedDraw (I K : ℕ) :
    MulAction (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
      (UnorderedDraw I K × UnorderedDraw I K) where
  smul := prodSwapAct
  one_smul := prodSwapAct_one
  mul_smul := prodSwapAct_mul

theorem prodPerm_smul_unorderedDraw_def {I K : ℕ}
    (γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) (p : UnorderedDraw I K × UnorderedDraw I K) :
    γ • p = swapPair γ.1 (γ.2 • p.1, γ.2 • p.2) :=
  rfl

@[scoped simp]
theorem one_perm_smul_unorderedDraw {I K : ℕ} (σ : Equiv.Perm (Fin I))
    (p : UnorderedDraw I K × UnorderedDraw I K) :
    ((1 : Equiv.Perm (Fin 2)), σ) • p = σ • p :=
  rfl

@[scoped simp]
theorem swap_one_smul_unorderedDraw {I K : ℕ} (p : UnorderedDraw I K × UnorderedDraw I K) :
    (Equiv.swap (0 : Fin 2) 1, (1 : Equiv.Perm (Fin I))) • p = (p.2, p.1) := by
  simp [prodPerm_smul_unorderedDraw_def]

@[scoped simp]
theorem prodMap_unorderedDrawEquivCountVector_smul {I K : ℕ}
    (γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (p : UnorderedDraw I K × UnorderedDraw I K) :
    Prod.map (unorderedDrawEquivCountVector I K) (unorderedDrawEquivCountVector I K) (γ • p) =
      γ • Prod.map (unorderedDrawEquivCountVector I K) (unorderedDrawEquivCountVector I K) p := by
  rcases γ with ⟨τ, σ⟩
  rcases perm_fin2_cases τ with rfl | rfl <;>
    simp [prodPerm_smul_unorderedDraw_def, prodPerm_smul_countVector_def]

@[scoped simp]
theorem prodMap_unorderedDrawEquivCountVector_symm_smul {I K : ℕ}
    (γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (p : CountVector I K × CountVector I K) :
    Prod.map (unorderedDrawEquivCountVector I K).symm (unorderedDrawEquivCountVector I K).symm
        (γ • p) =
      γ • Prod.map (unorderedDrawEquivCountVector I K).symm
        (unorderedDrawEquivCountVector I K).symm p := by
  rcases γ with ⟨τ, σ⟩
  rcases perm_fin2_cases τ with rfl | rfl <;>
    simp [prodPerm_smul_unorderedDraw_def, prodPerm_smul_countVector_def]

end IdentityStateActions

section UseIdentityStateActions

open scoped IdentityStateActions

/-- Bundled $(S_2 \times S_I)$-equivariant map from pairs of unordered draws to pairs of count
vectors. -/
noncomputable def unorderedDrawPairMulActionHom (I K : ℕ) :
    UnorderedDraw I K × UnorderedDraw I K →[Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)]
      CountVector I K × CountVector I K where
  toFun := Prod.map (unorderedDrawEquivCountVector I K) (unorderedDrawEquivCountVector I K)
  map_smul' := IdentityStateActions.prodMap_unorderedDrawEquivCountVector_smul

end UseIdentityStateActions

end GroupActions

/-! ### 2. Identity States $\mathcal{C}_I^K$ and Count-Vector Quotients -/

section IdentityStates

open scoped IdentityStateActions

/-- Decidable orbit relation for a finite group action on a type with decidable equality. -/
@[instance_reducible]
def orbitRelDecidable {G X : Type*} [Group G] [Fintype G] [DecidableEq X]
    [MulAction G X] : DecidableRel (MulAction.orbitRel G X).r :=
  fun x y => decidable_of_iff (∃ g : G, g • y = x) Iff.rfl

/-- The set of identity states $\mathcal{C}_I^K = (\mathcal{G}_I^K \times \mathcal{G}_I^K) /
(S_2 \times S_I)$, representing unordered pairs of unordered draws of size $K$ from $I$ objects up
to relabeling of the $I$ objects. -/
def IdentityState (I K : ℕ) : Type :=
  Quotient (@MulAction.orbitRel (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (UnorderedDraw I K × UnorderedDraw I K) _
    (IdentityStateActions.instMulActionProdPermUnorderedDraw I K))

/-- Canonical quotient map sending an ordered pair of unordered draws $(G_1, G_2)$ to its
identity state $[(G_1, G_2)] \in \mathcal{C}_I^K$. -/
def toIdentityState {I K : ℕ} (p : UnorderedDraw I K × UnorderedDraw I K) : IdentityState I K :=
  @Quotient.mk' (UnorderedDraw I K × UnorderedDraw I K)
    (@MulAction.orbitRel (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
      (UnorderedDraw I K × UnorderedDraw I K) _
      (IdentityStateActions.instMulActionProdPermUnorderedDraw I K)) p

@[scoped simp]
theorem toIdentityState_smul {I K : ℕ} (γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (p : UnorderedDraw I K × UnorderedDraw I K) :
    toIdentityState (γ • p) = toIdentityState p :=
  Quotient.sound ⟨γ, rfl⟩

theorem toIdentityState_eq_iff {I K : ℕ} {p q : UnorderedDraw I K × UnorderedDraw I K} :
    toIdentityState p = toIdentityState q ↔
      ∃ γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I), γ • p = q := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨γ, hγ⟩
    exact ⟨γ⁻¹, by rw [← hγ, inv_smul_smul]⟩
  · rintro ⟨γ, rfl⟩
    exact (toIdentityState_smul γ p).symm

/-- Induction principle for `IdentityState I K` along `toIdentityState`. -/
theorem identityState_ind {I K : ℕ} {motive : IdentityState I K → Prop}
    (h : ∀ p : UnorderedDraw I K × UnorderedDraw I K, motive (toIdentityState p))
    (c : IdentityState I K) : motive c :=
  Quotient.ind h c

instance instDecidableEqIdentityState (I K : ℕ) : DecidableEq (IdentityState I K) :=
  let _ := @orbitRelDecidable (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (UnorderedDraw I K × UnorderedDraw I K) _ _ _
    (IdentityStateActions.instMulActionProdPermUnorderedDraw I K)
  Quotient.decidableEq

instance instFintypeIdentityState (I K : ℕ) : Fintype (IdentityState I K) :=
  let _ := @orbitRelDecidable (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (UnorderedDraw I K × UnorderedDraw I K) _ _ _
    (IdentityStateActions.instMulActionProdPermUnorderedDraw I K)
  Quotient.fintype _

/-- Orbit quotient of pairs of count vectors $(\mathrm{CountVector}\,I\,K \times
\mathrm{CountVector}\,I\,K) / (S_2 \times S_I)$. -/
def CountPairQuot (I K : ℕ) : Type :=
  Quotient (@MulAction.orbitRel (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (CountVector I K × CountVector I K) _
    (IdentityStateActions.instMulActionProdPermCountVector I K))

/-- Canonical quotient map sending a pair of count vectors $(\mathbf{g}_1, \mathbf{g}_2)$ to its
equivalence class in `CountPairQuot I K`. -/
def toCountPairQuot {I K : ℕ} (p : CountVector I K × CountVector I K) : CountPairQuot I K :=
  @Quotient.mk' (CountVector I K × CountVector I K)
    (@MulAction.orbitRel (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
      (CountVector I K × CountVector I K) _
      (IdentityStateActions.instMulActionProdPermCountVector I K)) p

@[scoped simp]
theorem toCountPairQuot_smul {I K : ℕ} (γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (p : CountVector I K × CountVector I K) :
    toCountPairQuot (γ • p) = toCountPairQuot p :=
  Quotient.sound ⟨γ, rfl⟩

theorem toCountPairQuot_eq_iff {I K : ℕ} {p q : CountVector I K × CountVector I K} :
    toCountPairQuot p = toCountPairQuot q ↔
      ∃ γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I), γ • p = q := by
  constructor
  · intro h
    rcases Quotient.exact h with ⟨γ, hγ⟩
    exact ⟨γ⁻¹, by rw [← hγ, inv_smul_smul]⟩
  · rintro ⟨γ, rfl⟩
    exact (toCountPairQuot_smul γ p).symm

/-- Induction principle for `CountPairQuot I K` along `toCountPairQuot`. -/
theorem countPairQuot_ind {I K : ℕ} {motive : CountPairQuot I K → Prop}
    (h : ∀ p : CountVector I K × CountVector I K, motive (toCountPairQuot p))
    (c : CountPairQuot I K) : motive c :=
  Quotient.ind h c

instance instDecidableEqCountPairQuot (I K : ℕ) : DecidableEq (CountPairQuot I K) :=
  let _ := @orbitRelDecidable (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (CountVector I K × CountVector I K) _ _ _
    (IdentityStateActions.instMulActionProdPermCountVector I K)
  Quotient.decidableEq

instance instFintypeCountPairQuot (I K : ℕ) : Fintype (CountPairQuot I K) :=
  let _ := @orbitRelDecidable (Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (CountVector I K × CountVector I K) _ _ _
    (IdentityStateActions.instMulActionProdPermCountVector I K)
  Quotient.fintype _

/-- Canonical equivalence $\mathcal{C}_I^K \simeq (\mathrm{CountVector}\,I\,K \times
\mathrm{CountVector}\,I\,K) / (S_2 \times S_I)$ induced by `unorderedDrawEquivCountVector`. -/
noncomputable def identityStateEquivCountPairQuot (I K : ℕ) :
    IdentityState I K ≃ CountPairQuot I K where
  toFun := Quotient.lift
    (fun p => toCountPairQuot
      (Prod.map (unorderedDrawEquivCountVector I K) (unorderedDrawEquivCountVector I K) p))
    fun _ _ ⟨γ, hγ⟩ => by
      rw [← hγ, IdentityStateActions.prodMap_unorderedDrawEquivCountVector_smul,
        toCountPairQuot_smul]
  invFun := Quotient.lift
    (fun p => toIdentityState
      (Prod.map (unorderedDrawEquivCountVector I K).symm
        (unorderedDrawEquivCountVector I K).symm p))
    fun _ _ ⟨γ, hγ⟩ => by
      rw [← hγ, IdentityStateActions.prodMap_unorderedDrawEquivCountVector_symm_smul,
        toIdentityState_smul]
  left_inv c := by
    induction c using identityState_ind with
    | h p =>
      rcases p with ⟨G₁, G₂⟩
      change toIdentityState
        ((unorderedDrawEquivCountVector I K).symm (unorderedDrawEquivCountVector I K G₁),
         (unorderedDrawEquivCountVector I K).symm (unorderedDrawEquivCountVector I K G₂)) =
        toIdentityState (G₁, G₂)
      simp
  right_inv c := by
    induction c using countPairQuot_ind with
    | h p =>
      rcases p with ⟨g₁, g₂⟩
      change toCountPairQuot
        (unorderedDrawEquivCountVector I K ((unorderedDrawEquivCountVector I K).symm g₁),
         unorderedDrawEquivCountVector I K ((unorderedDrawEquivCountVector I K).symm g₂)) =
        toCountPairQuot (g₁, g₂)
      simp

@[simp]
theorem identityStateEquivCountPairQuot_toIdentityState {I K : ℕ}
    (p : UnorderedDraw I K × UnorderedDraw I K) :
    identityStateEquivCountPairQuot I K (toIdentityState p) =
      toCountPairQuot (countVec p.1, countVec p.2) :=
  rfl

@[simp]
theorem identityStateEquivCountPairQuot_symm_toCountPairQuot {I K : ℕ}
    (p : CountVector I K × CountVector I K) :
    (identityStateEquivCountPairQuot I K).symm (toCountPairQuot p) =
      toIdentityState ((unorderedDrawEquivCountVector I K).symm p.1,
        (unorderedDrawEquivCountVector I K).symm p.2) :=
  rfl

end IdentityStates

/-! ### 3. Nonzero Column Count $N(\hat{\mathbf{g}})$ and Column Compression -/

section NonzeroColumns

open scoped IdentityStateActions

/-- Number $N(\hat{\mathbf{g}})$ of nonzero columns in the $2 \times I$ count matrix
$\hat{\mathbf{g}} = \binom{\mathbf{g}_1}{\mathbf{g}_2}$. -/
def nonzeroColCount {I K : ℕ} (p : CountVector I K × CountVector I K) : ℕ :=
  (Finset.univ.filter fun i : Fin I => p.1.count i ≠ 0 ∨ p.2.count i ≠ 0).card

/-- Unfolding lemma for `nonzeroColCount`. -/
theorem nonzeroColCount_def {I K : ℕ} (p : CountVector I K × CountVector I K) :
    nonzeroColCount p =
      (Finset.univ.filter fun i : Fin I => p.1.count i ≠ 0 ∨ p.2.count i ≠ 0).card :=
  rfl

theorem nonzeroColCount_le {I K : ℕ} (p : CountVector I K × CountVector I K) :
    nonzeroColCount p ≤ I := by
  simpa only [nonzeroColCount, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin I))
      (fun i : Fin I => p.1.count i ≠ 0 ∨ p.2.count i ≠ 0)

private lemma card_support_countVector_le {I K : ℕ} (g : CountVector I K) :
    (Finset.univ.filter fun i : Fin I => g.count i ≠ 0).card ≤ K := by
  calc
    (Finset.univ.filter fun i : Fin I => g.count i ≠ 0).card
      = ∑ _i ∈ Finset.univ.filter (fun i : Fin I => g.count i ≠ 0), 1 :=
          Finset.card_eq_sum_ones _
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin I => g.count i ≠ 0), g.count i := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_filter] at hi
          omega
    _ ≤ ∑ i : Fin I, g.count i :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = K := g.sum_eq

theorem nonzeroColCount_le_two_mul {I K : ℕ} (p : CountVector I K × CountVector I K) :
    nonzeroColCount p ≤ 2 * K := by
  rw [nonzeroColCount, Finset.filter_or]
  calc
    ((Finset.univ.filter fun i : Fin I => p.1.count i ≠ 0) ∪
        (Finset.univ.filter fun i : Fin I => p.2.count i ≠ 0)).card
      ≤ (Finset.univ.filter fun i : Fin I => p.1.count i ≠ 0).card +
          (Finset.univ.filter fun i : Fin I => p.2.count i ≠ 0).card :=
          Finset.card_union_le _ _
    _ ≤ K + K := add_le_add (card_support_countVector_le p.1) (card_support_countVector_le p.2)
    _ = 2 * K := (two_mul K).symm

@[scoped simp]
theorem nonzeroColCount_smul {I K : ℕ} (γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I))
    (p : CountVector I K × CountVector I K) :
    nonzeroColCount (γ • p) = nonzeroColCount p := by
  rcases γ with ⟨τ, σ⟩
  rw [nonzeroColCount, nonzeroColCount, ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ => ⟨σ⁻¹ i, by
        rcases perm_fin2_cases τ with rfl | rfl <;>
        · simp only [IdentityStateActions.prodPerm_smul_countVector_def, swapPair_one,
            swapPair_swap, perm_smul_countVector_apply] at hi
          tauto⟩
      invFun := fun ⟨j, hj⟩ => ⟨σ j, by
        rcases perm_fin2_cases τ with rfl | rfl <;>
        · simp [IdentityStateActions.prodPerm_smul_countVector_def]
          tauto⟩
      left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.apply_symm_apply i)
      right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j) }

/-- Column-compression lemma: for any pair of count vectors $\hat{\mathbf{g}}$, there exists a
column permutation $\sigma \in S_I$ moving all $N(\hat{\mathbf{g}})$ nonzero columns into the
initial $N(\hat{\mathbf{g}})$ coordinates. -/
theorem exists_perm_nonzeroCols_lt {I K : ℕ} (p : CountVector I K × CountVector I K) :
    ∃ σ : Equiv.Perm (Fin I), ∀ i : Fin I,
      (σ • p).1.count i ≠ 0 ∨ (σ • p).2.count i ≠ 0 ↔ i.val < nonzeroColCount p := by
  let S : Finset (Fin I) := Finset.univ.filter fun i : Fin I => p.1.count i ≠ 0 ∨ p.2.count i ≠ 0
  let n : ℕ := S.card
  have hn : n ≤ I := (Finset.card_le_univ S).trans_eq (Fintype.card_fin I)
  have hcard1 : Fintype.card {i : Fin I // i ∈ S} = n := Fintype.card_coe S
  have hcard2 : Fintype.card {i : Fin I // i ∉ S} = I - n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe S]
  let e₁ : Fin n ≃ {i : Fin I // i ∈ S} := (Fintype.equivFinOfCardEq hcard1).symm
  let e₂ : Fin (I - n) ≃ {i : Fin I // i ∉ S} := (Fintype.equivFinOfCardEq hcard2).symm
  let eSum : Fin I ≃ Fin n ⊕ Fin (I - n) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))).symm
  let eCompl : {i : Fin I // i ∈ S} ⊕ {i : Fin I // i ∉ S} ≃ Fin I :=
    Equiv.Set.sumCompl (S : Set (Fin I))
  let τ : Equiv.Perm (Fin I) := eSum.trans ((Equiv.sumCongr e₁ e₂).trans eCompl)
  refine ⟨τ⁻¹, fun i => ?_⟩
  have hmem_iff : (τ⁻¹ • p).1.count i ≠ 0 ∨ (τ⁻¹ • p).2.count i ≠ 0 ↔ τ i ∈ S := by
    simp [S]
  rw [hmem_iff]
  change τ i ∈ S ↔ i.val < n
  by_cases hi : i.val < n
  · have heSum : eSum i = Sum.inl ⟨i.val, hi⟩ := by
      apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))).injective
      rw [Equiv.apply_symm_apply]
      ext
      simp
    have hτ : τ i = (e₁ ⟨i.val, hi⟩).1 := by
      dsimp [τ]
      rw [heSum]
      rfl
    rw [hτ]
    exact ⟨fun _ => hi, fun _ => (e₁ ⟨i.val, hi⟩).2⟩
  · let j : Fin (I - n) := ⟨i.val - n, by omega⟩
    have heSum : eSum i = Sum.inr j := by
      apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))).injective
      rw [Equiv.apply_symm_apply]
      ext
      simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd, j]
      omega
    have hτ : τ i = (e₂ j).1 := by
      dsimp [τ]
      rw [heSum]
      rfl
    rw [hτ]
    exact ⟨fun h => absurd h (e₂ j).2, fun h => absurd h hi⟩

end NonzeroColumns

/-! ### 4. Multiplicity Matrices $\mathcal{M}_{I,K}$ and the Quotient Bijection -/

section MultiplicityMatrices

open scoped IdentityStateActions

/-- Space $\mathcal{M}_{I,K}$ of $(K+1) \times (K+1)$ nonnegative integer matrices whose entries
sum to $I$ and whose row- and column-weighted sums both equal $K$. -/
@[ext]
structure MultiplicityMatrix (K I : ℕ) where
  /-- Entry $M_{a,b}$ indexed by $a, b \in \{0, \dots, K\}$. -/
  entry : Fin (K + 1) → Fin (K + 1) → ℕ
  /-- Total entry sum equals the number of objects $I$. -/
  sum_eq : ∑ a : Fin (K + 1), ∑ b : Fin (K + 1), entry a b = I
  /-- Row-weighted sum equals the draw size $K$. -/
  row_weighted_sum : ∑ a : Fin (K + 1), ∑ b : Fin (K + 1), (a : ℕ) * entry a b = K
  /-- Column-weighted sum equals the draw size $K$. -/
  col_weighted_sum : ∑ a : Fin (K + 1), ∑ b : Fin (K + 1), (b : ℕ) * entry a b = K

theorem multiplicityMatrix_entry_le {K I : ℕ} (M : MultiplicityMatrix K I)
    (a b : Fin (K + 1)) : M.entry a b ≤ I := by
  calc
    M.entry a b ≤ ∑ b' : Fin (K + 1), M.entry a b' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    _ ≤ ∑ a' : Fin (K + 1), ∑ b' : Fin (K + 1), M.entry a' b' :=
      Finset.single_le_sum (f := fun a' => ∑ b' : Fin (K + 1), M.entry a' b')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    _ = I := M.sum_eq

instance instDecidableEqMultiplicityMatrix (K I : ℕ) :
    DecidableEq (MultiplicityMatrix K I)
  | ⟨e₁, _, _, _⟩, ⟨e₂, _, _, _⟩ =>
    decidable_of_iff (∀ a b : Fin (K + 1), e₁ a b = e₂ a b)
      ⟨fun h => by
         have hf : e₁ = e₂ := funext fun a => funext fun b => h a b
         cases hf
         rfl,
       fun h a b => by cases h; rfl⟩

instance instFintypeMultiplicityMatrix (K I : ℕ) : Fintype (MultiplicityMatrix K I) :=
  let e : MultiplicityMatrix K I ≃
      { f : Fin (K + 1) → Fin (K + 1) → Fin (I + 1) //
        (∑ a : Fin (K + 1), ∑ b : Fin (K + 1), (f a b : ℕ) = I) ∧
        (∑ a : Fin (K + 1), ∑ b : Fin (K + 1), (a : ℕ) * (f a b : ℕ) = K) ∧
        (∑ a : Fin (K + 1), ∑ b : Fin (K + 1), (b : ℕ) * (f a b : ℕ) = K) } :=
    { toFun := fun M =>
        ⟨fun a b => ⟨M.entry a b, Nat.lt_succ_of_le (multiplicityMatrix_entry_le M a b)⟩,
          M.sum_eq, M.row_weighted_sum, M.col_weighted_sum⟩
      invFun := fun f =>
        { entry := fun a b => (f.1 a b).val
          sum_eq := f.2.1
          row_weighted_sum := f.2.2.1
          col_weighted_sum := f.2.2.2 }
      left_inv := fun M => by ext a b; rfl
      right_inv := fun f => by ext a b; rfl }
  Fintype.ofEquiv _ e.symm

/-- Matrix transpose $M^T$ on $\mathcal{M}_{I,K}$. -/
def MultiplicityMatrix.transpose {K I : ℕ} (M : MultiplicityMatrix K I) :
    MultiplicityMatrix K I where
  entry a b := M.entry b a
  sum_eq := by
    rw [Finset.sum_comm]
    exact M.sum_eq
  row_weighted_sum := by
    rw [Finset.sum_comm]
    exact M.col_weighted_sum
  col_weighted_sum := by
    rw [Finset.sum_comm]
    exact M.row_weighted_sum

@[simp]
theorem MultiplicityMatrix.transpose_entry {K I : ℕ} (M : MultiplicityMatrix K I)
    (a b : Fin (K + 1)) : M.transpose.entry a b = M.entry b a :=
  rfl

@[simp]
theorem MultiplicityMatrix.transpose_transpose {K I : ℕ} (M : MultiplicityMatrix K I) :
    M.transpose.transpose = M := by
  ext a b
  rfl

theorem MultiplicityMatrix.transpose_injective {K I : ℕ} :
    Function.Injective (@MultiplicityMatrix.transpose K I) :=
  fun M₁ M₂ h => by simpa using congrArg MultiplicityMatrix.transpose h

/-- Action of $S_2$ on $\mathcal{M}_{I,K}$ by transposition when $\tau(0) = 1$ and identity when
$\tau(0) = 0$. -/
def matrixSwapAct {K I : ℕ} (τ : Equiv.Perm (Fin 2)) (M : MultiplicityMatrix K I) :
    MultiplicityMatrix K I :=
  if τ 0 = 0 then M else M.transpose

@[simp]
theorem matrixSwapAct_one {K I : ℕ} (M : MultiplicityMatrix K I) :
    matrixSwapAct (1 : Equiv.Perm (Fin 2)) M = M := by
  simp [matrixSwapAct]

@[simp]
theorem matrixSwapAct_swap {K I : ℕ} (M : MultiplicityMatrix K I) :
    matrixSwapAct (Equiv.swap (0 : Fin 2) 1) M = M.transpose := by
  simp [matrixSwapAct]

@[simp]
theorem matrixSwapAct_mul {K I : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin 2)) (M : MultiplicityMatrix K I) :
    matrixSwapAct (τ₁ * τ₂) M = matrixSwapAct τ₁ (matrixSwapAct τ₂ M) := by
  rcases perm_fin2_cases τ₁ with rfl | rfl <;>
    rcases perm_fin2_cases τ₂ with rfl | rfl <;>
    simp

/-- Left group action of $S_2$ on $\mathcal{M}_{I,K}$ acting by matrix transposition when
$\tau(0) = 1$ and as the identity when $\tau(0) = 0$. -/
instance instMulActionMultiplicityMatrix (K I : ℕ) :
    MulAction (Equiv.Perm (Fin 2)) (MultiplicityMatrix K I) where
  smul := matrixSwapAct
  one_smul := matrixSwapAct_one
  mul_smul := matrixSwapAct_mul

theorem perm_smul_multiplicityMatrix_def {K I : ℕ} (τ : Equiv.Perm (Fin 2))
    (M : MultiplicityMatrix K I) :
    τ • M = if τ 0 = 0 then M else M.transpose :=
  rfl

@[simp]
theorem swap_smul_multiplicityMatrix {K I : ℕ} (M : MultiplicityMatrix K I) :
    (Equiv.swap (0 : Fin 2) 1) • M = M.transpose :=
  matrixSwapAct_swap M

private lemma sum_weighted_fiber_countVector {I K : ℕ} (g : CountVector I K) :
    ∑ a : Fin (K + 1), (a : ℕ) * (Finset.univ.filter fun i : Fin I => g.count i = a.val).card =
      K := by
  have h1 :
      (∑ a : Fin (K + 1),
        (a : ℕ) * (Finset.univ.filter fun i : Fin I => g.count i = a.val).card) =
        ∑ a : Fin (K + 1),
          ∑ _i ∈ Finset.univ.filter (fun i : Fin I => g.count i = a.val), (a : ℕ) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 :
      (∑ a : Fin (K + 1),
        ∑ _i ∈ Finset.univ.filter (fun i : Fin I => g.count i = a.val), (a : ℕ)) =
        ∑ a : Fin (K + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin I => g.count i = a.val), g.count i := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_filter] at hi
    exact hi.2.symm
  let φ : Fin I → Fin (K + 1) := fun i => ⟨g.count i, Nat.lt_succ_of_le (countVector_count_le g i)⟩
  have h3 :
      (∑ a : Fin (K + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin I => g.count i = a.val), g.count i) =
        ∑ a ∈ (Finset.univ : Finset (Fin (K + 1))),
          ∑ i ∈ Finset.univ with φ i = a, g.count i := by
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
  rw [h1, h2, h3, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _), g.sum_eq]

/-- Multiplicity matrix $M(\hat{\mathbf{g}}) \in \mathcal{M}_{I,K}$ associated to a pair of count
vectors $\hat{\mathbf{g}} = (\mathbf{g}_1, \mathbf{g}_2)$, whose $(a, b)$ entry counts the number of
objects $i \in \mathrm{Fin}\,I$ with $g_1^{(i)} = a$ and $g_2^{(i)} = b$. -/
def toMultiplicityMatrix {I K : ℕ} (p : CountVector I K × CountVector I K) :
    MultiplicityMatrix K I where
  entry a b :=
    (Finset.univ.filter fun i : Fin I => p.1.count i = a.val ∧ p.2.count i = b.val).card
  sum_eq := by
    let φ : Fin I → Fin (K + 1) × Fin (K + 1) := fun i =>
      (⟨p.1.count i, Nat.lt_succ_of_le (countVector_count_le p.1 i)⟩,
       ⟨p.2.count i, Nat.lt_succ_of_le (countVector_count_le p.2 i)⟩)
    have hfib :
        (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
          (Finset.univ.filter fun i : Fin I => p.1.count i = a.val ∧ p.2.count i = b.val).card) =
          ∑ ab : Fin (K + 1) × Fin (K + 1),
            (Finset.univ.filter fun i : Fin I => φ i = ab).card := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      congr 1
    rw [hfib, ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  row_weighted_sum := by
    have hrow : ∀ a : Fin (K + 1),
        (∑ b : Fin (K + 1), (a : ℕ) *
          (Finset.univ.filter fun i : Fin I => p.1.count i = a.val ∧ p.2.count i = b.val).card) =
          (a : ℕ) * (Finset.univ.filter fun i : Fin I => p.1.count i = a.val).card := by
      intro a
      rw [← Finset.mul_sum]
      congr 1
      let s : Finset (Fin I) := Finset.univ.filter fun i : Fin I => p.1.count i = a.val
      let ψ : Fin I → Fin (K + 1) :=
        fun i => ⟨p.2.count i, Nat.lt_succ_of_le (countVector_count_le p.2 i)⟩
      have hfib :
          (∑ b : Fin (K + 1),
            (Finset.univ.filter fun i : Fin I =>
              p.1.count i = a.val ∧ p.2.count i = b.val).card) =
            ∑ b ∈ (Finset.univ : Finset (Fin (K + 1))),
              (s.filter fun i : Fin I => ψ i = b).card := by
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        ext i
        simp [s, ψ, Fin.ext_iff]
      rw [hfib, ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
    simp_rw [hrow]
    exact sum_weighted_fiber_countVector p.1
  col_weighted_sum := by
    rw [Finset.sum_comm]
    have hcol : ∀ b : Fin (K + 1),
        (∑ a : Fin (K + 1), (b : ℕ) *
          (Finset.univ.filter fun i : Fin I => p.1.count i = a.val ∧ p.2.count i = b.val).card) =
          (b : ℕ) * (Finset.univ.filter fun i : Fin I => p.2.count i = b.val).card := by
      intro b
      rw [← Finset.mul_sum]
      congr 1
      let s : Finset (Fin I) := Finset.univ.filter fun i : Fin I => p.2.count i = b.val
      let ψ : Fin I → Fin (K + 1) :=
        fun i => ⟨p.1.count i, Nat.lt_succ_of_le (countVector_count_le p.1 i)⟩
      have hfib :
          (∑ a : Fin (K + 1),
            (Finset.univ.filter fun i : Fin I =>
              p.1.count i = a.val ∧ p.2.count i = b.val).card) =
            ∑ a ∈ (Finset.univ : Finset (Fin (K + 1))),
              (s.filter fun i : Fin I => ψ i = a).card := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        ext i
        simp [s, ψ, Fin.ext_iff, and_comm]
      rw [hfib, ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
    simp_rw [hcol]
    exact sum_weighted_fiber_countVector p.2

theorem toMultiplicityMatrix_entry {I K : ℕ} (p : CountVector I K × CountVector I K)
    (a b : Fin (K + 1)) :
    (toMultiplicityMatrix p).entry a b =
      (Finset.univ.filter fun i : Fin I => p.1.count i = a.val ∧ p.2.count i = b.val).card :=
  rfl

@[simp]
theorem toMultiplicityMatrix_smul_right {I K : ℕ} (σ : Equiv.Perm (Fin I))
    (p : CountVector I K × CountVector I K) :
    toMultiplicityMatrix (σ • p) = toMultiplicityMatrix p := by
  ext a b
  rw [toMultiplicityMatrix_entry, toMultiplicityMatrix_entry, ← Fintype.card_subtype,
    ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ => ⟨σ⁻¹ i, hi⟩
      invFun := fun ⟨j, hj⟩ => ⟨σ j, by simpa using hj⟩
      left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.apply_symm_apply i)
      right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j) }

theorem toMultiplicityMatrix_eq_iff {I K : ℕ} {p q : CountVector I K × CountVector I K} :
    toMultiplicityMatrix p = toMultiplicityMatrix q ↔ ∃ σ : Equiv.Perm (Fin I), σ • p = q := by
  constructor
  · intro h
    let φ : Fin I → Fin (K + 1) × Fin (K + 1) := fun i =>
      (⟨p.1.count i, Nat.lt_succ_of_le (countVector_count_le p.1 i)⟩,
       ⟨p.2.count i, Nat.lt_succ_of_le (countVector_count_le p.2 i)⟩)
    let ψ : Fin I → Fin (K + 1) × Fin (K + 1) := fun i =>
      (⟨q.1.count i, Nat.lt_succ_of_le (countVector_count_le q.1 i)⟩,
       ⟨q.2.count i, Nat.lt_succ_of_le (countVector_count_le q.2 i)⟩)
    have hcard : ∀ ab : Fin (K + 1) × Fin (K + 1),
        Fintype.card {i : Fin I // φ i = ab} = Fintype.card {i : Fin I // ψ i = ab} := by
      intro ab
      have hab := congrArg (fun M : MultiplicityMatrix K I => M.entry ab.1 ab.2) h
      rw [toMultiplicityMatrix_entry, toMultiplicityMatrix_entry] at hab
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have hp : (Finset.univ.filter fun i : Fin I => φ i = ab) =
          Finset.univ.filter fun i : Fin I =>
            p.1.count i = ab.1.val ∧ p.2.count i = ab.2.val := by
        ext i
        simp [φ, Prod.ext_iff, Fin.ext_iff]
      have hq : (Finset.univ.filter fun i : Fin I => ψ i = ab) =
          Finset.univ.filter fun i : Fin I =>
            q.1.count i = ab.1.val ∧ q.2.count i = ab.2.val := by
        ext i
        simp [ψ, Prod.ext_iff, Fin.ext_iff]
      rw [hp, hq, hab]
    let e : ∀ ab : Fin (K + 1) × Fin (K + 1),
        {i : Fin I // φ i = ab} ≃ {i : Fin I // ψ i = ab} :=
      fun ab => Fintype.equivOfCardEq (hcard ab)
    let σ : Equiv.Perm (Fin I) :=
      (Equiv.sigmaFiberEquiv φ).symm.trans
        ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv ψ))
    refine ⟨σ, Prod.ext ?_ ?_⟩ <;> ext i
    · have hi : ψ (σ (σ⁻¹ i)) = φ (σ⁻¹ i) := (e (φ (σ⁻¹ i)) ⟨σ⁻¹ i, rfl⟩).2
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hi
      exact (congrArg (fun x : Fin (K + 1) × Fin (K + 1) => x.1.val) hi).symm
    · have hi : ψ (σ (σ⁻¹ i)) = φ (σ⁻¹ i) := (e (φ (σ⁻¹ i)) ⟨σ⁻¹ i, rfl⟩).2
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hi
      exact (congrArg (fun x : Fin (K + 1) × Fin (K + 1) => x.2.val) hi).symm
  · rintro ⟨σ, rfl⟩
    exact (toMultiplicityMatrix_smul_right σ p).symm

private lemma sigma_fin_eq {α : Type*} {f : α → ℕ} {x y : Σ a, Fin (f a)}
    (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨a, ⟨m, hm⟩⟩
  rcases y with ⟨b, ⟨n, hn⟩⟩
  cases h1
  cases h2
  rfl

theorem toMultiplicityMatrix_surjective {I K : ℕ} :
    Function.Surjective (toMultiplicityMatrix (I := I) (K := K)) := by
  intro M
  have hcard :
      Fintype.card (Σ ab : Fin (K + 1) × Fin (K + 1), Fin (M.entry ab.1 ab.2)) =
        Fintype.card (Fin I) := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_fin]
    exact M.sum_eq
  let e : Fin I ≃ Σ ab : Fin (K + 1) × Fin (K + 1), Fin (M.entry ab.1 ab.2) :=
    Fintype.equivOfCardEq hcard.symm
  let g₁ : CountVector I K :=
    { count := fun i => (e i).1.1.val
      sum_eq := by
        rw [Fintype.sum_equiv e _ (fun x => x.1.1.val) fun _ => rfl, Fintype.sum_sigma,
          Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hcomm :
            (∑ a : Fin (K + 1), ∑ b : Fin (K + 1), M.entry a b * (a : ℕ)) =
              ∑ a : Fin (K + 1), ∑ b : Fin (K + 1), (a : ℕ) * M.entry a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
        rw [hcomm, M.row_weighted_sum] }
  let g₂ : CountVector I K :=
    { count := fun i => (e i).1.2.val
      sum_eq := by
        rw [Fintype.sum_equiv e _ (fun x => x.1.2.val) fun _ => rfl, Fintype.sum_sigma,
          Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hcomm :
            (∑ a : Fin (K + 1), ∑ b : Fin (K + 1), M.entry a b * (b : ℕ)) =
              ∑ a : Fin (K + 1), ∑ b : Fin (K + 1), (b : ℕ) * M.entry a b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
        rw [hcomm, M.col_weighted_sum] }
  refine ⟨(g₁, g₂), ?_⟩
  ext a b
  rw [toMultiplicityMatrix_entry, ← Fintype.card_subtype]
  have hcard_ab :
      Fintype.card {i : Fin I // (g₁, g₂).1.count i = a.val ∧ (g₁, g₂).2.count i = b.val} =
        Fintype.card (Fin (M.entry a b)) := by
    refine Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ => Fin.cast (by
          have hab : (e i).1 = (a, b) := Prod.ext (Fin.ext hi.1) (Fin.ext hi.2)
          rw [hab]) (e i).2
        invFun := fun k => ⟨e.symm ⟨(a, b), k⟩, by
          have hei : e (e.symm ⟨(a, b), k⟩) = ⟨(a, b), k⟩ := e.apply_symm_apply _
          change (e (e.symm ⟨(a, b), k⟩)).1.1.val = a.val ∧
            (e (e.symm ⟨(a, b), k⟩)).1.2.val = b.val
          rw [hei]
          exact ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨i, hi⟩ => by
          apply Subtype.ext
          apply e.injective
          rw [e.apply_symm_apply]
          have hab : (e i).1 = (a, b) := Prod.ext (Fin.ext hi.1) (Fin.ext hi.2)
          exact sigma_fin_eq hab.symm rfl
        right_inv := fun k => by
          apply Fin.ext
          have hei : e (e.symm ⟨(a, b), k⟩) = ⟨(a, b), k⟩ := e.apply_symm_apply _
          change ((e (e.symm ⟨(a, b), k⟩)).2 : ℕ) = k.val
          rw [hei] }
  simpa only [Fintype.card_fin] using hcard_ab

@[simp]
theorem toMultiplicityMatrix_swap {I K : ℕ} (p : CountVector I K × CountVector I K) :
    toMultiplicityMatrix (p.2, p.1) = (toMultiplicityMatrix p).transpose := by
  ext a b
  rw [toMultiplicityMatrix_entry, MultiplicityMatrix.transpose_entry, toMultiplicityMatrix_entry]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

@[simp]
theorem toMultiplicityMatrix_swapPair {I K : ℕ} (τ : Equiv.Perm (Fin 2))
    (p : CountVector I K × CountVector I K) :
    toMultiplicityMatrix (swapPair τ p) = τ • toMultiplicityMatrix p := by
  rcases perm_fin2_cases τ with rfl | rfl
  · simp
  · rw [swapPair_swap, toMultiplicityMatrix_swap, swap_smul_multiplicityMatrix]

@[scoped simp]
theorem toMultiplicityMatrix_prodPerm_smul {I K : ℕ}
    (γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) (p : CountVector I K × CountVector I K) :
    toMultiplicityMatrix (γ • p) = γ.1 • toMultiplicityMatrix p := by
  rcases γ with ⟨τ, σ⟩
  rcases perm_fin2_cases τ with rfl | rfl
  · rw [IdentityStateActions.one_perm_smul_countVector, toMultiplicityMatrix_smul_right, one_smul]
  · have hact : ((Equiv.swap (0 : Fin 2) 1, σ) • p) = σ • (p.2, p.1) := by ext <;> rfl
    rw [hact, toMultiplicityMatrix_smul_right, toMultiplicityMatrix_swap,
      swap_smul_multiplicityMatrix]

instance instDecidableEqMultiplicityMatrixQuot (K I : ℕ) :
    DecidableEq (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (MultiplicityMatrix K I))) :=
  let _ := orbitRelDecidable (G := Equiv.Perm (Fin 2)) (X := MultiplicityMatrix K I)
  Quotient.decidableEq

instance instFintypeMultiplicityMatrixQuot (K I : ℕ) :
    Fintype (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (MultiplicityMatrix K I))) :=
  let _ := orbitRelDecidable (G := Equiv.Perm (Fin 2)) (X := MultiplicityMatrix K I)
  Quotient.fintype _

/-- Canonical bijection $(\mathrm{CountVector}\,I\,K \times \mathrm{CountVector}\,I\,K) / S_I
\simeq \mathcal{M}_{I,K}$. -/
noncomputable def sIOrbitEquivMultiplicityMatrix (I K : ℕ) :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin I)) (CountVector I K × CountVector I K)) ≃
      MultiplicityMatrix K I := by
  refine Equiv.ofBijective
    (Quotient.lift toMultiplicityMatrix fun _ _ ⟨σ, hσ⟩ => by
      rw [← hσ, toMultiplicityMatrix_smul_right])
    ⟨?_, ?_⟩
  · intro x y h
    rcases Quotient.exists_rep x with ⟨p, rfl⟩
    rcases Quotient.exists_rep y with ⟨q, rfl⟩
    obtain ⟨σ, hσ⟩ := toMultiplicityMatrix_eq_iff.mp h
    exact (Quotient.sound
      (s := MulAction.orbitRel (Equiv.Perm (Fin I)) (CountVector I K × CountVector I K))
      ⟨σ, hσ⟩).symm
  · intro M
    obtain ⟨p, hp⟩ := toMultiplicityMatrix_surjective M
    exact ⟨Quotient.mk'' p, hp⟩

@[simp]
theorem sIOrbitEquivMultiplicityMatrix_mk {I K : ℕ} (p : CountVector I K × CountVector I K) :
    sIOrbitEquivMultiplicityMatrix I K (Quotient.mk'' p) = toMultiplicityMatrix p :=
  rfl

/-- Canonical bijection between `CountPairQuot I K` and transpose orbits of
`MultiplicityMatrix K I`. -/
noncomputable def countPairQuotEquivMultiplicityMatrixQuot (I K : ℕ) :
    CountPairQuot I K ≃
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (MultiplicityMatrix K I)) := by
  refine Equiv.ofBijective
    (Quotient.lift (fun p : CountVector I K × CountVector I K =>
        (Quotient.mk'' (toMultiplicityMatrix p) :
          Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (MultiplicityMatrix K I))))
      fun _ _ ⟨γ, hγ⟩ => by
        rw [← hγ, toMultiplicityMatrix_prodPerm_smul]
        exact Quotient.sound ⟨γ.1, rfl⟩)
    ⟨?_, ?_⟩
  · intro x y h
    induction x using countPairQuot_ind with
    | h p =>
      induction y using countPairQuot_ind with
      | h q =>
        rcases Quotient.exact h with ⟨τ, hτ⟩
        change τ • toMultiplicityMatrix q = toMultiplicityMatrix p at hτ
        rw [← toMultiplicityMatrix_swapPair] at hτ
        obtain ⟨σ, hσ⟩ := toMultiplicityMatrix_eq_iff.mp hτ
        have hγ : ((τ, σ) : Equiv.Perm (Fin 2) × Equiv.Perm (Fin I)) • q = p := by
          rcases perm_fin2_cases τ with rfl | rfl
          · exact hσ
          · exact hσ
        exact (toCountPairQuot_eq_iff.mpr ⟨(τ, σ), hγ⟩).symm
  · intro z
    induction z using Quotient.inductionOn with
    | _ M =>
      obtain ⟨p, hp⟩ := toMultiplicityMatrix_surjective M
      refine ⟨toCountPairQuot p, ?_⟩
      change (Quotient.mk'' (toMultiplicityMatrix p) :
        Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (MultiplicityMatrix K I))) =
        Quotient.mk'' M
      rw [hp]

/-- Canonical bijection $\mathcal{C}_I^K \simeq \mathcal{M}_{I,K} / {}^T$ between identity states
and transpose orbits of $(K+1) \times (K+1)$ multiplicity matrices. -/
noncomputable def identityStateEquivMultiplicityMatrixQuot (I K : ℕ) :
    IdentityState I K ≃
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (MultiplicityMatrix K I)) :=
  (identityStateEquivCountPairQuot I K).trans (countPairQuotEquivMultiplicityMatrixQuot I K)

@[simp]
theorem identityStateEquivMultiplicityMatrixQuot_toIdentityState {I K : ℕ}
    (p : UnorderedDraw I K × UnorderedDraw I K) :
    identityStateEquivMultiplicityMatrixQuot I K (toIdentityState p) =
      Quotient.mk'' (toMultiplicityMatrix (countVec p.1, countVec p.2)) :=
  rfl

theorem card_identityState_eq_card_multiplicityMatrixQuot (I K : ℕ) :
    Fintype.card (IdentityState I K) =
      Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (MultiplicityMatrix K I))) :=
  Fintype.card_congr (identityStateEquivMultiplicityMatrixQuot I K)

end MultiplicityMatrices

/-! ### 5. Stabilization of $|\mathcal{C}_I^K|$ for $I \ge 2K$ -/

section Stabilization

open scoped IdentityStateActions

/-- Pad a count vector in `CountVector (2 * K) K` with trailing zeros to obtain a count vector in
`CountVector I K` when $2K \le I$. -/
def padCountVector {I K : ℕ} (hI : 2 * K ≤ I) (g : CountVector (2 * K) K) :
    CountVector I K where
  count i := if h : i.val < 2 * K then g.count ⟨i.val, h⟩ else 0
  sum_eq := by
    let e : Fin (2 * K) ⊕ Fin (I - 2 * K) ≃ Fin I :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hI))
    rw [Fintype.sum_equiv e.symm _ (fun x =>
      if h : (e x).val < 2 * K then g.count ⟨(e x).val, h⟩ else 0)
      fun i => by simp]
    rw [Fintype.sum_sum_type]
    have hleft :
        (∑ j : Fin (2 * K),
          if h : (e (Sum.inl j)).val < 2 * K then g.count ⟨(e (Sum.inl j)).val, h⟩ else 0) =
          K := by
      have hterm : ∀ j : Fin (2 * K),
          (if h : (e (Sum.inl j)).val < 2 * K then g.count ⟨(e (Sum.inl j)).val, h⟩ else 0) =
            g.count j := by
        intro j
        have hlt : (e (Sum.inl j)).val < 2 * K := by simp [e]
        rw [dite_eq_left hlt]
        congr 1
      simp_rw [hterm, g.sum_eq]
    have hright :
        (∑ j : Fin (I - 2 * K),
          if h : (e (Sum.inr j)).val < 2 * K then g.count ⟨(e (Sum.inr j)).val, h⟩ else 0) =
          0 := by
      have hterm : ∀ j : Fin (I - 2 * K),
          (if h : (e (Sum.inr j)).val < 2 * K then g.count ⟨(e (Sum.inr j)).val, h⟩ else 0) =
            0 := by
        intro j
        have hnot : ¬ (e (Sum.inr j)).val < 2 * K := by
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
            Fin.val_cast, Fin.val_natAdd]
          omega
        rw [dite_eq_right hnot]
      simp_rw [hterm, Finset.sum_const_zero]
    rw [hleft, hright, add_zero]

/-- Pad a pair of count vectors in `CountVector (2 * K) K × CountVector (2 * K) K` with trailing
zeros to `CountVector I K × CountVector I K`. -/
def padPair {I K : ℕ} (hI : 2 * K ≤ I)
    (p : CountVector (2 * K) K × CountVector (2 * K) K) : CountVector I K × CountVector I K :=
  (padCountVector hI p.1, padCountVector hI p.2)

/-- Extend a permutation on `Fin (2 * K)` to `Fin I` by fixing coordinates $\ge 2K$. -/
def extendPerm {I K : ℕ} (hI : 2 * K ≤ I) (σ : Equiv.Perm (Fin (2 * K))) :
    Equiv.Perm (Fin I) :=
  let e : Fin (2 * K) ⊕ Fin (I - 2 * K) ≃ Fin I :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hI))
  e.symm.trans ((Equiv.sumCongr σ (Equiv.refl _)).trans e)

lemma padCountVector_smul {I K : ℕ} (hI : 2 * K ≤ I) (σ : Equiv.Perm (Fin (2 * K)))
    (g : CountVector (2 * K) K) :
    padCountVector hI (σ • g) = extendPerm hI σ • padCountVector hI g := by
  let e : Fin (2 * K) ⊕ Fin (I - 2 * K) ≃ Fin I :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hI))
  ext i
  obtain ⟨x, rfl⟩ := e.surjective i
  rcases x with j | j
  · have hj₁ : (e (Sum.inl j)).val < 2 * K := by simp [e]
    have hj₂ : (e (Sum.inl (σ⁻¹ j))).val < 2 * K := by simp [e]
    have hinv : (extendPerm hI σ)⁻¹ (e (Sum.inl j)) = e (Sum.inl (σ⁻¹ j)) := by
      simp [extendPerm, e]
    simp only [padCountVector, perm_smul_countVector_apply, hinv, dite_eq_left hj₁,
      dite_eq_left hj₂]
    congr 1
  · have hj : ¬ (e (Sum.inr j)).val < 2 * K := by
      simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd]
      omega
    have hinv : (extendPerm hI σ)⁻¹ (e (Sum.inr j)) = e (Sum.inr j) := by
      simp [extendPerm, e]
    simp only [padCountVector, perm_smul_countVector_apply, hinv, dite_eq_right hj]

lemma padPair_smul {I K : ℕ} (hI : 2 * K ≤ I)
    (γ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin (2 * K)))
    (p : CountVector (2 * K) K × CountVector (2 * K) K) :
    padPair hI (γ • p) = (γ.1, extendPerm hI γ.2) • padPair hI p := by
  rcases γ with ⟨τ, σ⟩
  rcases perm_fin2_cases τ with rfl | rfl <;>
    simp [padPair, IdentityStateActions.prodPerm_smul_countVector_def, padCountVector_smul]

/-- Truncate a count vector supported on coordinates $< 2K$ to `CountVector (2 * K) K`. -/
def truncCountVector {I K : ℕ} (hI : 2 * K ≤ I) (g : CountVector I K)
    (hg : ∀ i : Fin I, 2 * K ≤ i.val → g.count i = 0) : CountVector (2 * K) K where
  count j := g.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hI⟩
  sum_eq := by
    let e : Fin (2 * K) ⊕ Fin (I - 2 * K) ≃ Fin I :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hI))
    have hsum :
        (∑ j : Fin (2 * K), g.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hI⟩) =
          ∑ x : Fin (2 * K) ⊕ Fin (I - 2 * K), g.count (e x) := by
      rw [Fintype.sum_sum_type]
      have hleft :
          (∑ j : Fin (2 * K), g.count (e (Sum.inl j))) =
            ∑ j : Fin (2 * K), g.count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hI⟩ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
      have hright : (∑ j : Fin (I - 2 * K), g.count (e (Sum.inr j))) = 0 := by
        have hterm : ∀ j : Fin (I - 2 * K), g.count (e (Sum.inr j)) = 0 := by
          intro j
          apply hg
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
            Fin.val_cast, Fin.val_natAdd]
          omega
        simp_rw [hterm, Finset.sum_const_zero]
      rw [hleft, hright, add_zero]
    rw [hsum, Fintype.sum_equiv e _ (fun i => g.count i) fun _ => rfl, g.sum_eq]

lemma padCountVector_truncCountVector {I K : ℕ} (hI : 2 * K ≤ I) (g : CountVector I K)
    (hg : ∀ i : Fin I, 2 * K ≤ i.val → g.count i = 0) :
    padCountVector hI (truncCountVector hI g hg) = g := by
  ext i
  by_cases hi : i.val < 2 * K
  · simp [padCountVector, truncCountVector, hi]
  · simp only [padCountVector, dite_eq_right hi]
    exact (hg i (by omega)).symm

lemma toMultiplicityMatrix_padPair_entry {I K : ℕ} (hI : 2 * K ≤ I)
    (p : CountVector (2 * K) K × CountVector (2 * K) K) (a b : Fin (K + 1)) :
    (toMultiplicityMatrix (padPair hI p)).entry a b =
      (toMultiplicityMatrix p).entry a b + if a = 0 ∧ b = 0 then I - 2 * K else 0 := by
  let e : Fin (2 * K) ⊕ Fin (I - 2 * K) ≃ Fin I :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hI))
  let P : Fin I → Prop := fun i =>
    (padPair hI p).1.count i = a.val ∧ (padPair hI p).2.count i = b.val
  let eDom : {i : Fin I // P i} ≃ {x : Fin (2 * K) ⊕ Fin (I - 2 * K) // P (e x)} :=
    { toFun := fun ⟨i, hi⟩ => ⟨e.symm i, by simpa [P] using hi⟩
      invFun := fun ⟨x, hx⟩ => ⟨e x, hx⟩
      left_inv := fun ⟨i, _⟩ => Subtype.ext (e.apply_symm_apply i)
      right_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x) }
  let eSub : {x : Fin (2 * K) ⊕ Fin (I - 2 * K) // P (e x)} ≃
      {j : Fin (2 * K) // P (e (Sum.inl j))} ⊕ {j : Fin (I - 2 * K) // P (e (Sum.inr j))} :=
    { toFun := fun x => match x with
        | ⟨Sum.inl j, hj⟩ => Sum.inl ⟨j, hj⟩
        | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j, hj⟩
      invFun := fun y => match y with
        | Sum.inl ⟨j, hj⟩ => ⟨Sum.inl j, hj⟩
        | Sum.inr ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩
      left_inv := fun ⟨x, _⟩ => by cases x <;> rfl
      right_inv := fun y => by rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  have hcard :
      (Finset.univ.filter P).card =
        Fintype.card {j : Fin (2 * K) // P (e (Sum.inl j))} +
          Fintype.card {j : Fin (I - 2 * K) // P (e (Sum.inr j))} := by
    rw [← Fintype.card_subtype, Fintype.card_congr eDom, Fintype.card_congr eSub, Fintype.card_sum]
  rw [toMultiplicityMatrix_entry, hcard]
  congr 1
  · rw [toMultiplicityMatrix_entry, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun j => ?_)
    have hj : (e (Sum.inl j)).val < 2 * K := by simp [e]
    have hjval : (⟨(e (Sum.inl j)).val, hj⟩ : Fin (2 * K)) = j := by ext; simp [e]
    dsimp only [P, padPair, padCountVector]
    rw [dite_eq_left hj, dite_eq_left hj, hjval]
  · have hP_inr : ∀ j : Fin (I - 2 * K), P (e (Sum.inr j)) ↔ a = 0 ∧ b = 0 := by
      intro j
      have hj : ¬ (e (Sum.inr j)).val < 2 * K := by
        simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
          Fin.val_natAdd]
        omega
      dsimp only [P, padPair, padCountVector]
      rw [dite_eq_right hj, dite_eq_right hj]
      simp only [Fin.ext_iff, Fin.val_zero]
      tauto
    split_ifs with hab
    · have hEq : Fintype.card {j : Fin (I - 2 * K) // P (e (Sum.inr j))} =
          Fintype.card (Fin (I - 2 * K)) :=
        Fintype.card_congr
          { toFun := fun x => x.1
            invFun := fun j => ⟨j, (hP_inr j).mpr hab⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hEq, Fintype.card_fin]
    · have : IsEmpty {j : Fin (I - 2 * K) // P (e (Sum.inr j))} :=
        ⟨fun ⟨j, hj⟩ => hab ((hP_inr j).mp hj)⟩
      exact Fintype.card_eq_zero

/-- Stabilization equivalence on count-vector pair quotients for $2K \le I$. -/
noncomputable def countPairQuotEquivOfTwoMulLe {I K : ℕ} (hI : 2 * K ≤ I) :
    CountPairQuot (2 * K) K ≃ CountPairQuot I K := by
  refine Equiv.ofBijective
    (Quotient.lift (fun p => toCountPairQuot (padPair hI p)) fun _ _ ⟨γ, hγ⟩ => by
      rw [← hγ, padPair_smul, toCountPairQuot_smul])
    ⟨?_, ?_⟩
  · intro x y h
    induction x using countPairQuot_ind with
    | h p =>
      induction y using countPairQuot_ind with
      | h q =>
        obtain ⟨⟨τ, σI⟩, hγ⟩ := toCountPairQuot_eq_iff.mp h
        let p' : CountVector (2 * K) K × CountVector (2 * K) K := swapPair τ p
        have hp' : toCountPairQuot p' = toCountPairQuot p := by
          have hact : p' = (τ, (1 : Equiv.Perm (Fin (2 * K)))) • p := by
            rcases perm_fin2_cases τ with rfl | rfl <;> simp [p']
          rw [hact, toCountPairQuot_smul]
        have hSigma : σI • padPair hI p' = padPair hI q := by
          rcases perm_fin2_cases τ with rfl | rfl
          · exact hγ
          · exact hγ
        have hM : toMultiplicityMatrix p' = toMultiplicityMatrix q := by
          ext a b
          have hMpad := congrArg (fun M : MultiplicityMatrix K I => M.entry a b)
            ((toMultiplicityMatrix_smul_right σI (padPair hI p')).symm.trans
              (congrArg toMultiplicityMatrix hSigma))
          rw [toMultiplicityMatrix_padPair_entry, toMultiplicityMatrix_padPair_entry] at hMpad
          omega
        obtain ⟨σ, hσ⟩ := toMultiplicityMatrix_eq_iff.mp hM
        rw [← hp']
        exact toCountPairQuot_eq_iff.mpr ⟨((1 : Equiv.Perm (Fin 2)), σ), hσ⟩
  · intro z
    induction z using countPairQuot_ind with
    | h q =>
      obtain ⟨π, hπ⟩ := exists_perm_nonzeroCols_lt q
      have hzero₁ : ∀ i : Fin I, 2 * K ≤ i.val → (π • q).1.count i = 0 := by
        intro i hi
        have hnot : ¬ ((π • q).1.count i ≠ 0 ∨ (π • q).2.count i ≠ 0) := by
          rw [hπ i]
          have hle := nonzeroColCount_le_two_mul q
          omega
        tauto
      have hzero₂ : ∀ i : Fin I, 2 * K ≤ i.val → (π • q).2.count i = 0 := by
        intro i hi
        have hnot : ¬ ((π • q).1.count i ≠ 0 ∨ (π • q).2.count i ≠ 0) := by
          rw [hπ i]
          have hle := nonzeroColCount_le_two_mul q
          omega
        tauto
      let p : CountVector (2 * K) K × CountVector (2 * K) K :=
        (truncCountVector hI (π • q).1 hzero₁, truncCountVector hI (π • q).2 hzero₂)
      refine ⟨toCountPairQuot p, ?_⟩
      change toCountPairQuot (padPair hI p) = toCountPairQuot q
      have hpad : padPair hI p = π • q :=
        Prod.ext (padCountVector_truncCountVector hI (π • q).1 hzero₁)
          (padCountVector_truncCountVector hI (π • q).2 hzero₂)
      have hact : π • q = ((1 : Equiv.Perm (Fin 2)), π) • q := rfl
      rw [hpad, hact, toCountPairQuot_smul]

/-- Stabilization equivalence $\mathcal{C}_{2K}^K \simeq \mathcal{C}_I^K$ for all $I \ge 2K$. -/
noncomputable def identityStateEquivOfTwoMulLe {I K : ℕ} (hI : 2 * K ≤ I) :
    IdentityState (2 * K) K ≃ IdentityState I K :=
  (identityStateEquivCountPairQuot (2 * K) K).trans
    ((countPairQuotEquivOfTwoMulLe hI).trans (identityStateEquivCountPairQuot I K).symm)

/-- Stabilization of the number of identity states: $|\mathcal{C}_I^K| = |\mathcal{C}_{2K}^K|$ for
all $I \ge 2K$. -/
theorem card_identityState_eq_of_two_mul_le {I K : ℕ} (hI : 2 * K ≤ I) :
    Fintype.card (IdentityState I K) = Fintype.card (IdentityState (2 * K) K) :=
  (Fintype.card_congr (identityStateEquivOfTwoMulLe hI)).symm

/-- Stabilization across arbitrary $I_1, I_2 \ge 2K$:
$|\mathcal{C}_{I_1}^K| = |\mathcal{C}_{I_2}^K|$. -/
theorem card_identityState_eq_of_le {I₁ I₂ K : ℕ} (h₁ : 2 * K ≤ I₁) (h₂ : 2 * K ≤ I₂) :
    Fintype.card (IdentityState I₁ K) = Fintype.card (IdentityState I₂ K) :=
  (card_identityState_eq_of_two_mul_le h₁).trans (card_identityState_eq_of_two_mul_le h₂).symm

end Stabilization

/-! ### 6. Involution Orbit-Counting Formula -/

section InvolutionCounting

private def boolEquivPermFin2 : Bool ≃ Equiv.Perm (Fin 2) where
  toFun b := if b then 1 else Equiv.swap 0 1
  invFun τ := decide (τ 0 = 0)
  left_inv b := by cases b <;> simp
  right_inv τ := by
    rcases perm_fin2_cases τ with rfl | rfl
    · rfl
    · simp

/-- Orbit-counting identity for the transpose involution on $\mathcal{M}_{I,K}$:
$2 |\mathcal{C}_I^K| = |\mathcal{M}_{I,K}| + |\{M \in \mathcal{M}_{I,K} \mid M^T = M\}|$. -/
theorem two_mul_card_identityState_eq_add_symm (I K : ℕ) :
    2 * Fintype.card (IdentityState I K) =
      Fintype.card (MultiplicityMatrix K I) +
        Fintype.card { M : MultiplicityMatrix K I // M.transpose = M } := by
  classical
  rw [card_identityState_eq_card_multiplicityMatrixQuot I K]
  have hburn :
      (∑ τ : Equiv.Perm (Fin 2), Fintype.card (MulAction.fixedBy (MultiplicityMatrix K I) τ)) =
        Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (MultiplicityMatrix K I))) *
          Fintype.card (Equiv.Perm (Fin 2)) :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (Equiv.Perm (Fin 2)) (MultiplicityMatrix K I)
  have hperm2 : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  rw [hperm2] at hburn
  have hsum :
      (∑ τ : Equiv.Perm (Fin 2), Fintype.card (MulAction.fixedBy (MultiplicityMatrix K I) τ)) =
        Fintype.card (MulAction.fixedBy (MultiplicityMatrix K I) (1 : Equiv.Perm (Fin 2))) +
          Fintype.card
            (MulAction.fixedBy (MultiplicityMatrix K I) (Equiv.swap (0 : Fin 2) 1)) := by
    rw [Fintype.sum_equiv boolEquivPermFin2.symm _ (fun b =>
      Fintype.card (MulAction.fixedBy (MultiplicityMatrix K I) (boolEquivPermFin2 b)))
      fun τ => by simp]
    rw [Fintype.sum_bool]
    simp [boolEquivPermFin2]
  have hfix1 :
      Fintype.card (MulAction.fixedBy (MultiplicityMatrix K I) (1 : Equiv.Perm (Fin 2))) =
        Fintype.card (MultiplicityMatrix K I) :=
    Fintype.card_congr
      { toFun := fun x => x.1
        invFun := fun M => ⟨M, one_smul (Equiv.Perm (Fin 2)) M⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hfixSwap :
      Fintype.card (MulAction.fixedBy (MultiplicityMatrix K I) (Equiv.swap (0 : Fin 2) 1)) =
        Fintype.card { M : MultiplicityMatrix K I // M.transpose = M } :=
    Fintype.card_congr
      { toFun := fun x => ⟨x.1, by
          have hx := x.2; rw [MulAction.mem_fixedBy, swap_smul_multiplicityMatrix] at hx; exact hx⟩
        invFun := fun M => ⟨M.1, by
          rw [MulAction.mem_fixedBy, swap_smul_multiplicityMatrix]; exact M.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  omega

/-- The number of asymmetric matrices in $\mathcal{M}_{I,K}$ is even. -/
theorem even_card_asymm_multiplicityMatrix (I K : ℕ) :
    Even (Fintype.card { M : MultiplicityMatrix K I // M.transpose ≠ M }) := by
  have htwo := two_mul_card_identityState_eq_add_symm I K
  have hcomp :
      Fintype.card { M : MultiplicityMatrix K I // M.transpose ≠ M } =
        Fintype.card (MultiplicityMatrix K I) -
          Fintype.card { M : MultiplicityMatrix K I // M.transpose = M } :=
    Fintype.card_subtype_compl fun M : MultiplicityMatrix K I => M.transpose = M
  have hle :
      Fintype.card { M : MultiplicityMatrix K I // M.transpose = M } ≤
        Fintype.card (MultiplicityMatrix K I) :=
    Fintype.card_subtype_le fun M : MultiplicityMatrix K I => M.transpose = M
  refine ⟨Fintype.card (IdentityState I K) -
    Fintype.card { M : MultiplicityMatrix K I // M.transpose = M }, by omega⟩

/-- Involution orbit-counting formula: the number of identity states $|\mathcal{C}_I^K|$ equals
the number of symmetric matrices in $\mathcal{M}_{I,K}$ plus half the number of asymmetric
matrices in $\mathcal{M}_{I,K}$. -/
theorem card_identityState_eq_symm_add_asymm_div_two (I K : ℕ) :
    Fintype.card (IdentityState I K) =
      Fintype.card { M : MultiplicityMatrix K I // M.transpose = M } +
        Fintype.card { M : MultiplicityMatrix K I // M.transpose ≠ M } / 2 := by
  have htwo := two_mul_card_identityState_eq_add_symm I K
  have hcomp :
      Fintype.card { M : MultiplicityMatrix K I // M.transpose ≠ M } =
        Fintype.card (MultiplicityMatrix K I) -
          Fintype.card { M : MultiplicityMatrix K I // M.transpose = M } :=
    Fintype.card_subtype_compl fun M : MultiplicityMatrix K I => M.transpose = M
  have hle :
      Fintype.card { M : MultiplicityMatrix K I // M.transpose = M } ≤
        Fintype.card (MultiplicityMatrix K I) :=
    Fintype.card_subtype_le fun M : MultiplicityMatrix K I => M.transpose = M
  omega

end InvolutionCounting

end Papers.arxiv_2410_00221
