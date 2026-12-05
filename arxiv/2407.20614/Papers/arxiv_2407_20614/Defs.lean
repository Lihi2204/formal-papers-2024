module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "On cover-free
   families of finite vector spaces", arXiv:2407.20614, https://arxiv.org/abs/2407.20614, DOI:
   https://doi.org/10.1016/j.jcta.2025.106131. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.RealGaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Field.ZMod

/-!
# Vector-Space Cover-Free Families, Grassmannians, and $q$-Steiner Systems

This module develops the foundational definitions, lattice-modular intersection identities,
Grassmannian and containing-subspace enumerations, quotient and direct-sum cover-free lifting
constructions, and $q$-Steiner system block-counting and cover-freeness theorems for the paper
*On cover-free families of finite vector spaces* (`arXiv:2407.20614`):

- **Direct-sum modular intersection identities**: over any ring $R$, restricted modular laws for
  $F_0 \sqcap (T \sqcup S) = T \sqcup (S \sqcap F_0)$ when $T \le F_0$ and
  $(T \sqcup R_0) \sqcap (T \sqcup S_0) = T \sqcup (R_0 \sqcap S_0)$ when $T \sqcap P = \bot$ and
  $R_0, S_0 \le P$, together with cancellation of direct-sum complements inside $W$.
- **Finite Grassmannians and containing-subspace families**: `grassmannian`,
  `grassmannianLe`, and `containingSubspaces` over any finite division ring $F$
  with exact `qBinom` cardinality formulas.
- **$2$-cover-free subspace families, containing subfamilies, quotients, and $F \times V$ lifts**:
  `IsSubspaceCoverFree`, `containingSubfamily`, and `quotientFamily`,
  together with antichain cover-free elimination, quotient correspondence, internal direct-sum
  lifting $S \mapsto E \sqcup S$, and ambient $1$-dimensional lifting into $F \times V$.
- **$q$-Steiner systems $S_q(t, k, n)$ and odd-to-even reduction**: `IsQSteinerSystemOn`
  and `IsQSteinerSystem`, cleared-denominator `ℕ` and exact real-division `ℝ` block-count
  and $i$-subspace replication formulas, converse packing criterion, cover-freeness of
  $S_q(t, 2t - 1, n)$ and its direct-sum lifts, and the converse deduction of $S_q(t, 2t - 1, n)$
  rigidity on $V$ from lifted $S_q(t, 2t - 1, n)$ rigidity in $F \times V$.
- **Concrete witnesses over $\mathbb{F}_2$**: positive and negative witnesses for
  `IsSubspaceCoverFree` and `IsQSteinerSystem` over $\mathbb{Z}/2\mathbb{Z}$.

## Main declarations

- `inf_sup_of_le`, `inf_sup_directSum_of_le`,
  `inf_sup_of_disjoint_of_le`, `sup_inf_sup_of_disjoint`,
  `sup_inf_sup_directSum_of_disjoint`, `eq_of_sup_eq_of_disjoint`: modular
  direct-sum intersection and complement-cancellation identities.
- `grassmannian`, `grassmannianLe`, `containingSubspaces`,
  `card_grassmannian`, `card_grassmannianLe`,
  `card_containingSubspaces`, `card_filter_le_grassmannianLe`,
  `card_filter_le_grassmannian`: finite Grassmannian and containing-subspace families.
- `IsSubspaceCoverFree`, `containingSubfamily`, `quotientFamily`,
  `IsSubspaceCoverFree.quotientFamily`,
  `isSubspaceCoverFree_image_sup_iff_of_disjoint`,
  `isSubspaceCoverFree_image_inl_sup_map_inr_iff`: $2$-cover-free subspace families,
  containing subfamilies, quotient families, and direct-sum lifting.
- `IsQSteinerSystemOn`, `IsQSteinerSystem`,
  `IsQSteinerSystemOn.card_mul_qBinom_eq`,
  `IsQSteinerSystemOn.card_cast_real_eq_div`,
  `IsQSteinerSystemOn.card_containingSubfamily_mul_qBinom_eq`,
  `isQSteinerSystemOn_of_card_mul_eq_of_finrank_inf_lt`,
  `IsQSteinerSystemOn.isSubspaceCoverFree`,
  `IsQSteinerSystemOn.isSubspaceCoverFree_image_sup`,
  `isQSteinerSystem_of_image_inl_sup_map_inr_eq`: $q$-Steiner systems, replication
  identities, cover-freeness, and the odd-to-even equality reduction.
- `exists_isQSteinerSystem_one_two_four_zmod_two`,
  `exists_isSubspaceCoverFree_four_zmod_two`,
  `exists_not_isSubspaceCoverFree_fin_three_zmod_two`,
  `not_isQSteinerSystem_one_two_three_zmod_two`: concrete positive and negative witnesses
  over $\mathbb{F}_2$.

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 108–120`): vector-space Grassmannian $\left[V \atop k\right]$
    (`grassmannian`), relative Grassmannian $\left[W \atop k\right]$
    (`grassmannianLe`), $2$-cover-free subspace family (`IsSubspaceCoverFree`),
    and $q$-Steiner system $S_q(t, k, n)$ (`IsQSteinerSystemOn`,
    `IsQSteinerSystem`, `IsQSteinerSystem.card_cast_real_eq_div`).
  - Lemma 1.3 (`\label{vv}`, `lines 152–179`): part (i) is `inf_sup_of_le` and
    `inf_sup_directSum_of_le`; part (ii) is `sup_inf_sup_of_disjoint` and
    `sup_inf_sup_directSum_of_disjoint`.
  - Proposition 1.4 (`\label{p22}`, `lines 181–211`, display `\eqref{a3}`): part (i) is
    `isSubspaceCoverFree_image_sup_iff_of_disjoint`,
    `isSubspaceCoverFree_image_prod_top_iff`, and
    `isSubspaceCoverFree_image_inl_sup_map_inr_iff`; part (ii) is
    `IsQSteinerSystemOn.isSubspaceCoverFree`,
    `IsQSteinerSystem.isSubspaceCoverFree`,
    `IsQSteinerSystemOn.isSubspaceCoverFree_image_sup`, and
    `IsQSteinerSystem.isSubspaceCoverFree_image_inl_sup_map_inr`.
  - Remark 1.5 (`\label{rm}`, `lines 213–215`): cardinality and odd-to-even reduction from
    $k = 2t$ in $F \times V$ to $k = 2t - 1$ in $V$ (`card_image_sup_of_disjoint`,
    `card_image_inl_sup_map_inr`,
    `image_inl_sup_map_inr_subset_grassmannian`,
    `isQSteinerSystem_of_image_inl_sup_map_inr_eq`).
  - Section 3 (`line 435`): containing subfamily $\mathcal{F}_T$ (`containingSubfamily`).

## Formalization Notes

None in Section 1; see `Papers.arxiv-2407.20614.Shadows` for documented errata in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2407_20614
open Submodule

/-! ### 1. Direct-Sum and Modular-Lattice Intersection Identities -/

section ModularIdentities

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Over any ring $R$, if $T \le F_0$, then $F_0 \sqcap (T \sqcup S) = T \sqcup (S \sqcap F_0)$. -/
theorem inf_sup_of_le {T S F₀ : Submodule R V} (hTF : T ≤ F₀) :
    F₀ ⊓ (T ⊔ S) = T ⊔ (S ⊓ F₀) := by
  rw [sup_comm T S, ← inf_sup_assoc_of_le S hTF, inf_comm F₀ S, sup_comm]

/-- Over any ring $R$, if $T \sqcap S = \bot$ and $T \le F_0$, then
$F_0 \sqcap (T \sqcup S) = T \sqcup (S \sqcap F_0)$ and $T \sqcap (S \sqcap F_0) = \bot$. -/
theorem inf_sup_directSum_of_le {T S F₀ : Submodule R V}
    (hTS : Disjoint T S) (hTF : T ≤ F₀) :
    F₀ ⊓ (T ⊔ S) = T ⊔ (S ⊓ F₀) ∧ Disjoint T (S ⊓ F₀) :=
  ⟨inf_sup_of_le hTF, hTS.mono_right inf_le_left⟩

/-- Over any ring $R$, if $T \sqcap P = \bot$ and $R_0, S_0 \le P$, then
$R_0 \sqcap (T \sqcup S_0) = R_0 \sqcap S_0$. -/
theorem inf_sup_of_disjoint_of_le {T P R₀ S₀ : Submodule R V}
    (hTP : Disjoint T P) (hRP : R₀ ≤ P) (hSP : S₀ ≤ P) :
    R₀ ⊓ (T ⊔ S₀) = R₀ ⊓ S₀ := by
  calc
    R₀ ⊓ (T ⊔ S₀) = (R₀ ⊓ P) ⊓ (T ⊔ S₀) := by rw [inf_eq_left.mpr hRP]
    _ = R₀ ⊓ ((P ⊓ T) ⊔ S₀) := by rw [inf_assoc, ← inf_sup_assoc_of_le T hSP]
    _ = R₀ ⊓ S₀ := by rw [inf_comm P T, hTP.eq_bot, bot_sup_eq]

/-- Over any ring $R$, if $T \sqcap P = \bot$ and $R_0, S_0 \le P$, then
$(T \sqcup R_0) \sqcap (T \sqcup S_0) = T \sqcup (R_0 \sqcap S_0)$. -/
theorem sup_inf_sup_of_disjoint {T P R₀ S₀ : Submodule R V}
    (hTP : Disjoint T P) (hRP : R₀ ≤ P) (hSP : S₀ ≤ P) :
    (T ⊔ R₀) ⊓ (T ⊔ S₀) = T ⊔ (R₀ ⊓ S₀) := by
  rw [sup_inf_assoc_of_le R₀ (le_sup_left : T ≤ T ⊔ S₀), inf_sup_of_disjoint_of_le hTP hRP hSP]

/-- Over any ring $R$, if $T \sqcap P = \bot$ and $R_0, S_0 \le P$, then
$(T \sqcup R_0) \sqcap (T \sqcup S_0) = T \sqcup (R_0 \sqcap S_0)$ with
$T \sqcap (R_0 \sqcap S_0) = \bot$. -/
theorem sup_inf_sup_directSum_of_disjoint {T P R₀ S₀ : Submodule R V}
    (hTP : Disjoint T P) (hRP : R₀ ≤ P) (hSP : S₀ ≤ P) :
    (T ⊔ R₀) ⊓ (T ⊔ S₀) = T ⊔ (R₀ ⊓ S₀) ∧ Disjoint T (R₀ ⊓ S₀) :=
  ⟨sup_inf_sup_of_disjoint hTP hRP hSP, hTP.mono_right (inf_le_left.trans hRP)⟩

/-- Direct-sum cancellation inside a disjoint ambient submodule: if $E \sqcap W = \bot$,
$S_1, S_2 \le W$, and $E \sqcup S_1 = E \sqcup S_2$, then $S_1 = S_2$. -/
theorem eq_of_sup_eq_of_disjoint {E W S₁ S₂ : Submodule R V}
    (hEW : Disjoint E W) (hS₁ : S₁ ≤ W) (hS₂ : S₂ ≤ W) (hEq : E ⊔ S₁ = E ⊔ S₂) : S₁ = S₂ := by
  have h1 : W ⊓ (E ⊔ S₁) = S₁ := by
    rw [inf_sup_of_disjoint_of_le hEW le_rfl hS₁, inf_eq_right.mpr hS₁]
  have h2 : W ⊓ (E ⊔ S₂) = S₂ := by
    rw [inf_sup_of_disjoint_of_le hEW le_rfl hS₂, inf_eq_right.mpr hS₂]
  rw [← h1, hEq, h2]

end ModularIdentities

/-! ### 2. Grassmannians and Containing-Subspace Families -/

section FiniteGrassmannian

/-- The finite Grassmannian of all $k$-dimensional subspaces of $V$ over $F$. -/
noncomputable def grassmannian (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (k : ℕ) : Finset (Submodule F V) :=
  have : Finite V := Module.finite_of_finite F
  Set.Finite.toFinset (Set.toFinite {W : Submodule F V | Module.finrank F W = k})

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Definitional characterization of `grassmannian` as the `toFinset` of rank-$k$ subspaces. -/
theorem grassmannian_def (k : ℕ) :
    grassmannian F V k =
      (have : Finite V := Module.finite_of_finite F
       Set.Finite.toFinset (Set.toFinite {W : Submodule F V | Module.finrank F W = k})) := rfl

/-- Membership in `grassmannian F V k` holds if and only if $\dim_F W = k$. -/
@[simp, grind =] theorem mem_grassmannian_iff {k : ℕ} {W : Submodule F V} :
    W ∈ grassmannian F V k ↔ Module.finrank F W = k := by simp [grassmannian_def]

/-- The cardinality of `grassmannian F V k` equals $\binom{\dim_F V}{k}_{|F|}$. -/
@[simp, grind =] theorem card_grassmannian (k : ℕ) :
    (grassmannian F V k).card = qBinom (Nat.card F) (Module.finrank F V) k := by
  rw [← Nat.card_eq_finsetCard, ← natCard_finrank_eq (F := F) (V := V) k]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_grassmannian_iff)

/-- At dimension $k = 0$, `grassmannian F V 0` is `{⊥}`. -/
@[simp, grind =] theorem grassmannian_zero : grassmannian F V 0 = {⊥} := by
  ext W; simp [finrank_eq_zero]

/-- At dimension $k = \dim_F V$, `grassmannian F V (Module.finrank F V)` is `{⊤}`. -/
theorem grassmannian_self : grassmannian F V (Module.finrank F V) = {⊤} := by
  ext W; simp only [mem_grassmannian_iff, Finset.mem_singleton]
  exact ⟨eq_top_of_finrank_eq, fun h ↦ by subst h; exact finrank_top F V⟩

/-- `grassmannian F V k` is empty whenever $\dim_F V < k$. -/
theorem grassmannian_eq_empty_of_lt {k : ℕ} (hk : Module.finrank F V < k) :
    grassmannian F V k = ∅ := by
  rw [← Finset.card_eq_zero, card_grassmannian, qBinom_eq_zero_of_lt _ hk]

/-- `grassmannian F V k` is nonempty whenever $k \le \dim_F V$. -/
theorem grassmannian_nonempty {k : ℕ} (hk : k ≤ Module.finrank F V) :
    (grassmannian F V k).Nonempty := by
  rw [← Finset.card_pos, card_grassmannian]; exact Nat.qBinom_pos _ hk

/-- The relative Grassmannian of all $k$-dimensional subspaces of $V$ contained in $W$. -/
noncomputable def grassmannianLe (W : Submodule F V) (k : ℕ) : Finset (Submodule F V) :=
  have : Finite V := Module.finite_of_finite F
  Set.Finite.toFinset (Set.toFinite {U : Submodule F V | U ≤ W ∧ Module.finrank F U = k})

/-- Definitional characterization of `grassmannianLe`. -/
theorem grassmannianLe_def (W : Submodule F V) (k : ℕ) :
    grassmannianLe W k =
      (have : Finite V := Module.finite_of_finite F
       Set.Finite.toFinset
         (Set.toFinite {U : Submodule F V | U ≤ W ∧ Module.finrank F U = k})) := rfl

/-- Membership in `grassmannianLe W k` holds if and only if $U \le W$ and $\dim_F U = k$. -/
@[simp, grind =] theorem mem_grassmannianLe_iff {W U : Submodule F V} {k : ℕ} :
    U ∈ grassmannianLe W k ↔ U ≤ W ∧ Module.finrank F U = k := by simp [grassmannianLe_def]

/-- Every member of `grassmannianLe W k` belongs to `grassmannian F V k`. -/
theorem grassmannianLe_subset_grassmannian (W : Submodule F V) (k : ℕ) :
    grassmannianLe W k ⊆ grassmannian F V k := fun _ hU ↦
  mem_grassmannian_iff.mpr (mem_grassmannianLe_iff.mp hU).2

/-- On `⊤ : Submodule F V`, `grassmannianLe` coincides with `grassmannian`. -/
@[simp, grind =] theorem grassmannianLe_top (k : ℕ) :
    grassmannianLe (⊤ : Submodule F V) k = grassmannian F V k := by ext U; simp

/-- `grassmannianLe` is monotone with respect to subspace inclusion $W_1 \le W_2$. -/
theorem grassmannianLe_mono {W₁ W₂ : Submodule F V} (h : W₁ ≤ W₂) (k : ℕ) :
    grassmannianLe W₁ k ⊆ grassmannianLe W₂ k := fun _ hU ↦
  mem_grassmannianLe_iff.mpr
    ⟨(mem_grassmannianLe_iff.mp hU).1.trans h, (mem_grassmannianLe_iff.mp hU).2⟩

/-- The cardinality of `grassmannianLe W k` equals $\binom{\dim_F W}{k}_{|F|}$. -/
@[simp, grind =] theorem card_grassmannianLe (W : Submodule F V) (k : ℕ) :
    (grassmannianLe W k).card = qBinom (Nat.card F) (Module.finrank F W) k := by
  rw [← Nat.card_eq_finsetCard, ← natCard_le_and_finrank_eq W k]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_grassmannianLe_iff)

/-- At dimension $k = 0$, `grassmannianLe W 0 = {⊥}`. -/
@[simp, grind =] theorem grassmannianLe_zero (W : Submodule F V) : grassmannianLe W 0 = {⊥} := by
  ext U; simp only [mem_grassmannianLe_iff, finrank_eq_zero, Finset.mem_singleton]
  exact ⟨And.right, fun h ↦ by subst h; exact ⟨bot_le, rfl⟩⟩

/-- At dimension $k = \dim_F W$, `grassmannianLe W (Module.finrank F W) = {W}`. -/
theorem grassmannianLe_self (W : Submodule F V) :
    grassmannianLe W (Module.finrank F W) = {W} := by
  ext U; simp only [mem_grassmannianLe_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hUW, hdim⟩ ↦ eq_of_le_of_finrank_eq hUW hdim, fun h ↦ by subst h; exact ⟨le_rfl, rfl⟩⟩

/-- `grassmannianLe W k` is empty whenever $\dim_F W < k$. -/
theorem grassmannianLe_eq_empty_of_lt {W : Submodule F V} {k : ℕ}
    (hk : Module.finrank F W < k) : grassmannianLe W k = ∅ := by
  rw [← Finset.card_eq_zero, card_grassmannianLe, qBinom_eq_zero_of_lt _ hk]

/-- `grassmannianLe W k` is nonempty whenever $k \le \dim_F W$. -/
theorem grassmannianLe_nonempty {W : Submodule F V} {k : ℕ} (hk : k ≤ Module.finrank F W) :
    (grassmannianLe W k).Nonempty := by
  rw [← Finset.card_pos, card_grassmannianLe]; exact Nat.qBinom_pos _ hk

/-- Interval counting inside $W$: for $U \le W$ and $\dim_F U \le k$, the number of $k$-dimensional
subspaces $B \le W$ containing $U$ equals $\binom{\dim_F W - \dim_F U}{k - \dim_F U}_{|F|}$. -/
theorem card_filter_le_grassmannianLe {U W : Submodule F V} {k : ℕ}
    (hUW : U ≤ W) (hUk : Module.finrank F U ≤ k) :
    ((grassmannianLe W k).finite_toSet.sep (fun B ↦ U ≤ B)).toFinset.card =
      qBinom (Nat.card F) (Module.finrank F W - Module.finrank F U) (k - Module.finrank F U) := by
  rw [← Nat.card_eq_finsetCard, ← natCard_le_and_le_and_finrank_eq hUW (k - Module.finrank F U)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun B ↦ ?_)
  have hk_add : Module.finrank F U + (k - Module.finrank F U) = k := Nat.add_sub_of_le hUk
  simp only [Set.Finite.mem_toFinset, Finset.mem_coe, mem_grassmannianLe_iff, hk_add,
    Set.mem_ofPred_eq]
  tauto

/-- Ambient interval counting: for $\dim_F U \le k$, the number of $k$-dimensional subspaces of $V$
containing $U$ equals $\binom{\dim_F V - \dim_F U}{k - \dim_F U}_{|F|}$. -/
theorem card_filter_le_grassmannian {U : Submodule F V} {k : ℕ} (hUk : Module.finrank F U ≤ k) :
    ((grassmannian F V k).finite_toSet.sep (fun B ↦ U ≤ B)).toFinset.card =
      qBinom (Nat.card F) (Module.finrank F V - Module.finrank F U) (k - Module.finrank F U) := by
  have h := card_filter_le_grassmannianLe (le_top : U ≤ ⊤) hUk
  simpa [finrank_top F V] using h

/-- The finite family of all $k$-dimensional subspaces of $V$ containing $U$. -/
noncomputable def containingSubspaces (U : Submodule F V) (k : ℕ) : Finset (Submodule F V) :=
  ((grassmannian F V k).finite_toSet.sep (fun B ↦ U ≤ B)).toFinset

/-- Definitional unfolding of `containingSubspaces`. -/
theorem containingSubspaces_def (U : Submodule F V) (k : ℕ) :
    containingSubspaces U k = ((grassmannian F V k).finite_toSet.sep (fun B ↦ U ≤ B)).toFinset :=
  rfl

/-- Membership in `containingSubspaces U k` holds iff $U \le B$ and $\dim_F B = k$. -/
@[simp, grind =] theorem mem_containingSubspaces_iff {U B : Submodule F V} {k : ℕ} :
    B ∈ containingSubspaces U k ↔ U ≤ B ∧ Module.finrank F B = k := by
  simp [containingSubspaces_def, and_comm]

/-- For $\dim_F U \le k$, `#(containingSubspaces U k)` equals
$\binom{\dim_F V - \dim_F U}{k - \dim_F U}_{|F|}$. -/
theorem card_containingSubspaces {U : Submodule F V} {k : ℕ} (hUk : Module.finrank F U ≤ k) :
    (containingSubspaces U k).card =
      qBinom (Nat.card F) (Module.finrank F V - Module.finrank F U) (k - Module.finrank F U) :=
  card_filter_le_grassmannian hUk

end FiniteGrassmannian

/-! ### 3. Cover-Free Subspace Families, Containing Subfamilies, Quotients, and Lifts -/

section SubspaceCoverFreeSemiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- A finite family $\mathcal{F}$ of submodules of $V$ is ($2$-)*cover-free* if for every three
pairwise distinct members $F_0, F_1, F_2 \in \mathcal{F}$, $F_0$ is not contained in
$(F_0 \sqcap F_1) \sqcup (F_0 \sqcap F_2)$. -/
def IsSubspaceCoverFree (ℱ : Finset (Submodule R V)) : Prop :=
  ∀ ⦃F₀⦄, F₀ ∈ ℱ → ∀ ⦃F₁⦄, F₁ ∈ ℱ → ∀ ⦃F₂⦄, F₂ ∈ ℱ →
    F₀ ≠ F₁ → F₀ ≠ F₂ → F₁ ≠ F₂ → ¬ (F₀ ≤ (F₀ ⊓ F₁) ⊔ (F₀ ⊓ F₂))

/-- Definitional unfolding of `IsSubspaceCoverFree`. -/
theorem isSubspaceCoverFree_def (ℱ : Finset (Submodule R V)) :
    IsSubspaceCoverFree ℱ =
      (∀ ⦃F₀⦄, F₀ ∈ ℱ → ∀ ⦃F₁⦄, F₁ ∈ ℱ → ∀ ⦃F₂⦄, F₂ ∈ ℱ →
        F₀ ≠ F₁ → F₀ ≠ F₂ → F₁ ≠ F₂ → ¬ (F₀ ≤ (F₀ ⊓ F₁) ⊔ (F₀ ⊓ F₂))) := rfl

/-- Characterization of `IsSubspaceCoverFree`. -/
@[simp, grind =] theorem isSubspaceCoverFree_iff {ℱ : Finset (Submodule R V)} :
    IsSubspaceCoverFree ℱ ↔
      ∀ ⦃F₀⦄, F₀ ∈ ℱ → ∀ ⦃F₁⦄, F₁ ∈ ℱ → ∀ ⦃F₂⦄, F₂ ∈ ℱ →
        F₀ ≠ F₁ → F₀ ≠ F₂ → F₁ ≠ F₂ → ¬ (F₀ ≤ (F₀ ⊓ F₁) ⊔ (F₀ ⊓ F₂)) := Iff.rfl

/-- The empty family of submodules is cover-free. -/
theorem isSubspaceCoverFree_empty : IsSubspaceCoverFree (∅ : Finset (Submodule R V)) := by simp

/-- Every singleton family of submodules is cover-free. -/
theorem isSubspaceCoverFree_singleton (W : Submodule R V) :
    IsSubspaceCoverFree ({W} : Finset (Submodule R V)) := by simp

/-- Every family of submodules of cardinality at most $2$ is cover-free. -/
theorem isSubspaceCoverFree_of_card_le_two {ℱ : Finset (Submodule R V)} (h : ℱ.card ≤ 2) :
    IsSubspaceCoverFree ℱ := by
  classical
  intro F₀ h₀ F₁ h₁ F₂ h₂ h01 h02 h12 _
  have hsub : ({F₀, F₁, F₂} : Finset (Submodule R V)) ⊆ ℱ := by
    intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> assumption
  have hcard : ({F₀, F₁, F₂} : Finset (Submodule R V)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  exact absurd (hcard ▸ Finset.card_le_card hsub) (by omega)

/-- Subfamilies of cover-free submodule families remain cover-free. -/
theorem IsSubspaceCoverFree.mono {ℱ₁ ℱ₂ : Finset (Submodule R V)}
    (h₂ : IsSubspaceCoverFree ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) : IsSubspaceCoverFree ℱ₁ :=
  fun _ h₀ _ h₁ _ h₂' h01 h02 h12 ↦ h₂ (hsub h₀) (hsub h₁) (hsub h₂') h01 h02 h12

/-- In an antichain of submodules, cover-freeness rules out $F_0 \le (F_0 \sqcap F_1) \sqcup
(F_0 \sqcap F_2)$ even without assuming $F_1 \ne F_2$. -/
theorem IsSubspaceCoverFree.not_le_inf_sup_inf_of_isAntichain {ℱ : Finset (Submodule R V)}
    (hanti : IsAntichain (· ≤ ·) (ℱ : Set (Submodule R V))) (hℱ : IsSubspaceCoverFree ℱ)
    {F₀ F₁ F₂ : Submodule R V} (h₀ : F₀ ∈ ℱ) (h₁ : F₁ ∈ ℱ) (h₂ : F₂ ∈ ℱ)
    (h01 : F₀ ≠ F₁) (h02 : F₀ ≠ F₂) : ¬ (F₀ ≤ (F₀ ⊓ F₁) ⊔ (F₀ ⊓ F₂)) := by
  rcases eq_or_ne F₁ F₂ with rfl | h12
  · rw [sup_idem, le_inf_iff]
    rintro ⟨-, hle⟩
    exact hanti h₀ h₁ h01 hle
  · exact hℱ h₀ h₁ h₂ h01 h02 h12

/-- Containing subfamily $\mathcal{F}_T = \{F_0 \in \mathcal{F} : T \le F_0\}$. -/
noncomputable def containingSubfamily (ℱ : Finset (Submodule R V)) (T : Submodule R V) :
    Finset (Submodule R V) := (ℱ.finite_toSet.sep (fun F₀ ↦ T ≤ F₀)).toFinset

/-- Definitional unfolding of `containingSubfamily`. -/
theorem containingSubfamily_def (ℱ : Finset (Submodule R V)) (T : Submodule R V) :
    containingSubfamily ℱ T = (ℱ.finite_toSet.sep (fun F₀ ↦ T ≤ F₀)).toFinset := rfl

/-- Membership characterization of `containingSubfamily ℱ T`. -/
@[simp, grind =]
theorem mem_containingSubfamily_iff {ℱ : Finset (Submodule R V)} {T F₀ : Submodule R V} :
    F₀ ∈ containingSubfamily ℱ T ↔ F₀ ∈ ℱ ∧ T ≤ F₀ := by simp [containingSubfamily_def]

/-- `containingSubfamily ℱ T` is a subfamily of `ℱ`. -/
theorem containingSubfamily_subset (ℱ : Finset (Submodule R V)) (T : Submodule R V) :
    containingSubfamily ℱ T ⊆ ℱ := fun _ h ↦ (mem_containingSubfamily_iff.mp h).1

/-- `containingSubfamily ℱ` is antitone with respect to submodule inclusion $T_1 \le T_2$. -/
theorem containingSubfamily_antitone (ℱ : Finset (Submodule R V)) {T₁ T₂ : Submodule R V}
    (hT : T₁ ≤ T₂) : containingSubfamily ℱ T₂ ⊆ containingSubfamily ℱ T₁ := fun _ hF₀ ↦
  mem_containingSubfamily_iff.mpr ⟨(mem_containingSubfamily_iff.mp hF₀).1,
    hT.trans (mem_containingSubfamily_iff.mp hF₀).2⟩

/-- Every member of $\mathcal{F}$ contains `⊥`. -/
@[simp, grind =] theorem containingSubfamily_bot (ℱ : Finset (Submodule R V)) :
    containingSubfamily ℱ ⊥ = ℱ := by ext F₀; simp

/-- If $F_0 \in \mathcal{F}$ and $T \le F_0$, then $|\mathcal{F}_T| \ge 1$. -/
theorem card_containingSubfamily_pos_of_mem {ℱ : Finset (Submodule R V)} {F₀ T : Submodule R V}
    (hF₀ : F₀ ∈ ℱ) (hTF : T ≤ F₀) : 0 < (containingSubfamily ℱ T).card :=
  Finset.card_pos.mpr ⟨F₀, mem_containingSubfamily_iff.mpr ⟨hF₀, hTF⟩⟩

/-- For $F_0 \in \mathcal{F}$ and $T \le F_0$, $|\mathcal{F}_T| = 1$ iff
$\mathcal{F}_T = \{F_0\}$. -/
theorem card_containingSubfamily_eq_one_iff_eq_singleton {ℱ : Finset (Submodule R V)}
    {F₀ T : Submodule R V} (hF₀ : F₀ ∈ ℱ) (hTF : T ≤ F₀) :
    (containingSubfamily ℱ T).card = 1 ↔ containingSubfamily ℱ T = {F₀} := by
  refine ⟨fun hcard ↦ ?_, fun hEq ↦ by rw [hEq, Finset.card_singleton]⟩
  obtain ⟨G, hG⟩ := Finset.card_eq_one.mp hcard
  have hmem : F₀ ∈ containingSubfamily ℱ T := mem_containingSubfamily_iff.mpr ⟨hF₀, hTF⟩
  rw [hG, Finset.mem_singleton] at hmem; rwa [← hmem] at hG

end SubspaceCoverFreeSemiring

section QuotientAndDirectSumLifts

/-- Any uniform subfamily $\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ k$ is an antichain. -/
theorem isAntichain_of_subset_grassmannian {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {ℱ : Finset (Submodule F V)} {k : ℕ}
    (hℱ : ℱ ⊆ grassmannian F V k) : IsAntichain (· ≤ ·) (ℱ : Set (Submodule F V)) := by
  intro A hA B hB hne hle
  exact hne (eq_of_le_of_finrank_eq hle
    ((mem_grassmannian_iff.mp (hℱ hA)).trans (mem_grassmannian_iff.mp (hℱ hB)).symm))

/-- In a uniform cover-free family $\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ k$,
$F_0 \le (F_0 \sqcap F_1) \sqcup (F_0 \sqcap F_2)$ is impossible whenever $F_0 \ne F_1$ and
$F_0 \ne F_2$. -/
theorem IsSubspaceCoverFree.not_le_inf_sup_inf_of_subset_grassmannian {F V : Type*} [DivisionRing F]
    [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℱ : Finset (Submodule F V)} {k : ℕ} (hℱ_unif : ℱ ⊆ grassmannian F V k)
    (hℱ : IsSubspaceCoverFree ℱ) {F₀ F₁ F₂ : Submodule F V}
    (h₀ : F₀ ∈ ℱ) (h₁ : F₁ ∈ ℱ) (h₂ : F₂ ∈ ℱ) (h01 : F₀ ≠ F₁) (h02 : F₀ ≠ F₂) :
    ¬ (F₀ ≤ (F₀ ⊓ F₁) ⊔ (F₀ ⊓ F₂)) :=
  hℱ.not_le_inf_sup_inf_of_isAntichain (isAntichain_of_subset_grassmannian hℱ_unif)
    h₀ h₁ h₂ h01 h02

/-- Quotient family $\{F_0 / E : F_0 \in \mathcal{F}_E\}$ in $V / E$ consisting of the images under
`E.mkQ` of all members of $\mathcal{F}$ containing $E$. -/
noncomputable def quotientFamily {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (ℱ : Finset (Submodule R V)) (E : Submodule R V) : Finset (Submodule R (V ⧸ E)) :=
  have := Classical.decEq (Submodule R (V ⧸ E))
  (containingSubfamily ℱ E).image (fun F₀ ↦ F₀.map E.mkQ)

/-- Definitional unfolding of `quotientFamily`. -/
theorem quotientFamily_def {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (ℱ : Finset (Submodule R V)) (E : Submodule R V) :
    quotientFamily ℱ E =
      @Finset.image _ _ (Classical.decEq _) (fun F₀ ↦ F₀.map E.mkQ) (containingSubfamily ℱ E) :=
  rfl

/-- Membership characterization of `quotientFamily ℱ E`. -/
@[simp, grind =] theorem mem_quotientFamily_iff {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] {ℱ : Finset (Submodule R V)} {E : Submodule R V} {Q : Submodule R (V ⧸ E)} :
    Q ∈ quotientFamily ℱ E ↔ ∃ F₀ ∈ ℱ, E ≤ F₀ ∧ F₀.map E.mkQ = Q := by
  simp [quotientFamily_def, and_assoc]

/-- `E.mkQ` induces a bijection from `containingSubfamily ℱ E` onto `quotientFamily ℱ E`. -/
theorem card_quotientFamily {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (ℱ : Finset (Submodule R V)) (E : Submodule R V) :
    (quotientFamily ℱ E).card = (containingSubfamily ℱ E).card := by
  rw [quotientFamily_def, Finset.card_image_of_injOn]
  intro F₁ h₁ F₂ h₂ hEq
  have hE₁ : LinearMap.ker E.mkQ ≤ F₁ := by
    simpa [ker_mkQ E] using (mem_containingSubfamily_iff.mp h₁).2
  have hE₂ : LinearMap.ker E.mkQ ≤ F₂ := by
    simpa [ker_mkQ E] using (mem_containingSubfamily_iff.mp h₂).2
  have hcom := congrArg (Submodule.comap E.mkQ) hEq
  rwa [comap_map_eq_self hE₁, comap_map_eq_self hE₂] at hcom

/-- Cover-freeness is preserved under passing to the quotient family `quotientFamily ℱ E`. -/
theorem IsSubspaceCoverFree.quotientFamily {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {ℱ : Finset (Submodule R V)} (hℱ : IsSubspaceCoverFree ℱ) (E : Submodule R V) :
    IsSubspaceCoverFree (quotientFamily ℱ E) := by
  intro Q₀ hQ₀ Q₁ hQ₁ Q₂ hQ₂ h01 h02 h12 hle
  rcases mem_quotientFamily_iff.mp hQ₀ with ⟨F₀, hF₀, hEF₀, rfl⟩
  rcases mem_quotientFamily_iff.mp hQ₁ with ⟨F₁, hF₁, hEF₁, rfl⟩
  rcases mem_quotientFamily_iff.mp hQ₂ with ⟨F₂, hF₂, hEF₂, rfl⟩
  refine hℱ hF₀ hF₁ hF₂ (fun h ↦ h01 (by rw [h])) (fun h ↦ h02 (by rw [h]))
    (fun h ↦ h12 (by rw [h])) fun x hx ↦ ?_
  have hxQ := hle (mem_map_of_mem hx)
  rw [mem_sup] at hxQ
  rcases hxQ with ⟨_, ⟨⟨a, ha0, rfl⟩, hu1⟩, _, ⟨⟨b, hb0, rfl⟩, hv2⟩, huv⟩
  have hker1 : LinearMap.ker E.mkQ ≤ F₁ := by simpa [ker_mkQ E] using hEF₁
  have hker2 : LinearMap.ker E.mkQ ≤ F₂ := by simpa [ker_mkQ E] using hEF₂
  have ha1 : a ∈ F₁ := (comap_map_eq_self hker1) ▸ (hu1 : a ∈ comap E.mkQ (F₁.map E.mkQ))
  have hb2 : b ∈ F₂ := (comap_map_eq_self hker2) ▸ (hv2 : b ∈ comap E.mkQ (F₂.map E.mkQ))
  have hdiff : x - (a + b) ∈ E := by
    rw [← ker_mkQ E, LinearMap.mem_ker, map_sub, map_add, huv, sub_self]
  have hsplit : x = (a + (x - (a + b))) + b := by abel
  rw [hsplit]
  exact add_mem_sup ⟨add_mem ha0 (hEF₀ hdiff), add_mem ha1 (hEF₁ hdiff)⟩ ⟨hb0, hb2⟩

/-- Internal direct-sum lifting: if $E \sqcap W = \bot$ and every $S \in \mathcal{S}$ satisfies
$S \le W$, then $\{E \sqcup S : S \in \mathcal{S}\}$ is cover-free iff $\mathcal{S}$ is
cover-free. -/
theorem isSubspaceCoverFree_image_sup_iff_of_disjoint {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] [DecidableEq (Submodule R V)] {E W : Submodule R V}
    {𝒮 : Finset (Submodule R V)} (hEW : Disjoint E W) (h𝒮W : ∀ S ∈ 𝒮, S ≤ W) :
    IsSubspaceCoverFree (𝒮.image (fun S ↦ E ⊔ S)) ↔ IsSubspaceCoverFree 𝒮 := by
  have hkey : ∀ {S₀ S₁ S₂ : Submodule R V}, S₀ ≤ W → S₁ ≤ W → S₂ ≤ W →
      (E ⊔ S₀ ≤ ((E ⊔ S₀) ⊓ (E ⊔ S₁)) ⊔ ((E ⊔ S₀) ⊓ (E ⊔ S₂)) ↔
        S₀ ≤ (S₀ ⊓ S₁) ⊔ (S₀ ⊓ S₂)) := by
    intro S₀ S₁ S₂ h₀ h₁ h₂
    rw [sup_inf_sup_of_disjoint hEW h₀ h₁, sup_inf_sup_of_disjoint hEW h₀ h₂]
    have hsup : (E ⊔ (S₀ ⊓ S₁)) ⊔ (E ⊔ (S₀ ⊓ S₂)) = E ⊔ ((S₀ ⊓ S₁) ⊔ (S₀ ⊓ S₂)) := by
      simp [sup_assoc, sup_left_comm]
    rw [hsup]
    refine ⟨fun hle ↦ ?_, fun hle ↦ sup_le_sup_left hle E⟩
    have hinf := inf_le_inf_left W hle
    rw [inf_sup_of_disjoint_of_le hEW le_rfl h₀, inf_eq_right.mpr h₀,
      inf_sup_of_disjoint_of_le hEW le_rfl
        (sup_le (inf_le_left.trans h₀) (inf_le_left.trans h₀)),
      inf_eq_right.mpr (sup_le (inf_le_left.trans h₀) (inf_le_left.trans h₀))] at hinf
    exact hinf
  refine ⟨fun himg S₀ h₀ S₁ h₁ S₂ h₂ h01 h02 h12 hle ↦ ?_, fun h𝒮 ↦ ?_⟩
  · refine himg (Finset.mem_image_of_mem _ h₀) (Finset.mem_image_of_mem _ h₁)
      (Finset.mem_image_of_mem _ h₂)
      (fun hEq ↦ h01 (eq_of_sup_eq_of_disjoint hEW (h𝒮W S₀ h₀) (h𝒮W S₁ h₁) hEq))
      (fun hEq ↦ h02 (eq_of_sup_eq_of_disjoint hEW (h𝒮W S₀ h₀) (h𝒮W S₂ h₂) hEq))
      (fun hEq ↦ h12 (eq_of_sup_eq_of_disjoint hEW (h𝒮W S₁ h₁) (h𝒮W S₂ h₂) hEq))
      ((hkey (h𝒮W S₀ h₀) (h𝒮W S₁ h₁) (h𝒮W S₂ h₂)).mpr hle)
  · intro F₀ hF₀ F₁ hF₁ F₂ hF₂ h01 h02 h12 hle
    rcases Finset.mem_image.mp hF₀ with ⟨S₀, h₀, rfl⟩
    rcases Finset.mem_image.mp hF₁ with ⟨S₁, h₁, rfl⟩
    rcases Finset.mem_image.mp hF₂ with ⟨S₂, h₂, rfl⟩
    exact h𝒮 h₀ h₁ h₂ (fun h ↦ h01 (by rw [h])) (fun h ↦ h02 (by rw [h]))
      (fun h ↦ h12 (by rw [h])) ((hkey (h𝒮W S₀ h₀) (h𝒮W S₁ h₁) (h𝒮W S₂ h₂)).mp hle)

/-- Cardinality of the internal direct-sum lift $\{E \sqcup S : S \in \mathcal{S}\}$ when
$E \sqcap W = \bot$ and every $S \in \mathcal{S}$ lies in $W$. -/
theorem card_image_sup_of_disjoint {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [DecidableEq (Submodule R V)] {E W : Submodule R V} {𝒮 : Finset (Submodule R V)}
    (hEW : Disjoint E W) (h𝒮W : ∀ S ∈ 𝒮, S ≤ W) :
    (𝒮.image (fun S ↦ E ⊔ S)).card = 𝒮.card :=
  Finset.card_image_of_injOn fun S₁ h₁ S₂ h₂ hEq ↦
    eq_of_sup_eq_of_disjoint hEW (h𝒮W S₁ h₁) (h𝒮W S₂ h₂) hEq

/-- In $R \times V$, joining `LinearMap.range (LinearMap.inl R R V)` with
`A.map (LinearMap.inr R R V)` equals `(⊤ : Submodule R R).prod A`. -/
theorem range_inl_sup_map_inr {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (A : Submodule R V) :
    LinearMap.range (LinearMap.inl R R V) ⊔ A.map (LinearMap.inr R R V) =
      (⊤ : Submodule R R).prod A := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rintro _ ⟨c, rfl⟩; exact mem_prod.mpr ⟨trivial, zero_mem A⟩
  · rintro _ ⟨v, hv, rfl⟩; exact mem_prod.mpr ⟨trivial, hv⟩
  · rintro ⟨c, v⟩ hcv
    have hv : v ∈ A := (mem_prod.mp hcv).2
    have hsplit : (c, v) = LinearMap.inl R R V c + LinearMap.inr R R V v := by ext <;> simp
    rw [hsplit]
    exact add_mem_sup (LinearMap.mem_range_self _ c) (mem_map_of_mem hv)

private theorem top_prod_le_iff {R E V : Type*} [Semiring R] [AddCommMonoid E]
    [AddCommMonoid V] [Module R E] [Module R V] {A B : Submodule R V} :
    (⊤ : Submodule R E).prod A ≤ (⊤ : Submodule R E).prod B ↔ A ≤ B :=
  ⟨fun h v hv ↦ (mem_prod.mp (@h (0, v) (mem_prod.mpr ⟨trivial, hv⟩))).2,
    fun h ⟨_, _⟩ hx ↦ mem_prod.mpr ⟨trivial, h (mem_prod.mp hx).2⟩⟩

private theorem top_prod_inj {R E V : Type*} [Semiring R] [AddCommMonoid E]
    [AddCommMonoid V] [Module R E] [Module R V] {A B : Submodule R V} :
    (⊤ : Submodule R E).prod A = (⊤ : Submodule R E).prod B ↔ A = B := by
  rw [le_antisymm_iff, top_prod_le_iff, top_prod_le_iff, le_antisymm_iff]

private theorem top_prod_sup {R E V : Type*} [Semiring R] [AddCommMonoid E]
    [AddCommMonoid V] [Module R E] [Module R V] (A B : Submodule R V) :
    (⊤ : Submodule R E).prod A ⊔ (⊤ : Submodule R E).prod B =
      (⊤ : Submodule R E).prod (A ⊔ B) := by
  refine le_antisymm (sup_le (top_prod_le_iff.mpr le_sup_left) (top_prod_le_iff.mpr le_sup_right))
    ?_
  rintro ⟨e, v⟩ h
  rcases mem_sup.mp (mem_prod.mp h).2 with ⟨a, ha, b, hb, rfl⟩
  have hsplit : (e, a + b) = (e, a) + (0, b) := by ext <;> simp
  rw [hsplit]
  exact add_mem_sup (mem_prod.mpr ⟨trivial, ha⟩) (mem_prod.mpr ⟨trivial, hb⟩)

/-- External direct-sum lifting into $E \times V$: `{⊤ × A : A ∈ ℱ}` is cover-free iff `ℱ` is
cover-free. -/
theorem isSubspaceCoverFree_image_prod_top_iff {R E V : Type*} [Semiring R] [AddCommMonoid E]
    [AddCommMonoid V] [Module R E] [Module R V] [DecidableEq (Submodule R (E × V))]
    (ℱ : Finset (Submodule R V)) :
    IsSubspaceCoverFree (ℱ.image (fun A ↦ (⊤ : Submodule R E).prod A)) ↔
      IsSubspaceCoverFree ℱ := by
  have hrel : ∀ {A₀ A₁ A₂ : Submodule R V},
      ((⊤ : Submodule R E).prod A₀ ≤
          ((⊤ : Submodule R E).prod A₀ ⊓ (⊤ : Submodule R E).prod A₁) ⊔
            ((⊤ : Submodule R E).prod A₀ ⊓ (⊤ : Submodule R E).prod A₂)) ↔
        A₀ ≤ (A₀ ⊓ A₁) ⊔ (A₀ ⊓ A₂) := by
    intro A₀ A₁ A₂
    have hinf : ∀ X Y : Submodule R V,
        (⊤ : Submodule R E).prod X ⊓ (⊤ : Submodule R E).prod Y =
          (⊤ : Submodule R E).prod (X ⊓ Y) := fun X Y ↦ by ext ⟨e, v⟩; simp [mem_prod]
    rw [hinf, hinf, top_prod_sup, top_prod_le_iff]
  refine ⟨fun himg A₀ h₀ A₁ h₁ A₂ h₂ h01 h02 h12 hle ↦ ?_,
    fun hℱ G₀ hG₀ G₁ hG₁ G₂ hG₂ h01 h02 h12 hle ↦ ?_⟩
  · exact himg (Finset.mem_image_of_mem _ h₀) (Finset.mem_image_of_mem _ h₁)
      (Finset.mem_image_of_mem _ h₂) (mt top_prod_inj.mp h01) (mt top_prod_inj.mp h02)
      (mt top_prod_inj.mp h12) (hrel.mpr hle)
  · rcases Finset.mem_image.mp hG₀ with ⟨A₀, h₀, rfl⟩
    rcases Finset.mem_image.mp hG₁ with ⟨A₁, h₁, rfl⟩
    rcases Finset.mem_image.mp hG₂ with ⟨A₂, h₂, rfl⟩
    exact hℱ h₀ h₁ h₂ (fun h ↦ h01 (by rw [h])) (fun h ↦ h02 (by rw [h]))
      (fun h ↦ h12 (by rw [h])) (hrel.mp hle)

/-- Explicit $1$-dimensional lifting into $R \times V$ along `E₀ = range (inl R R V)`:
the lifted family `{E₀ ⊔ A.map (inr R R V) : A ∈ ℱ}` is cover-free iff `ℱ` is cover-free. -/
theorem isSubspaceCoverFree_image_inl_sup_map_inr_iff {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] [DecidableEq (Submodule R (R × V))] (ℱ : Finset (Submodule R V)) :
    IsSubspaceCoverFree
        (ℱ.image (fun A ↦ LinearMap.range (LinearMap.inl R R V) ⊔ A.map (LinearMap.inr R R V))) ↔
      IsSubspaceCoverFree ℱ := by
  simp_rw [range_inl_sup_map_inr]
  exact isSubspaceCoverFree_image_prod_top_iff ℱ

/-- Cardinality invariance of the $1$-dimensional lift into $R \times V$. -/
theorem card_image_inl_sup_map_inr {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [DecidableEq (Submodule R (R × V))] (ℱ : Finset (Submodule R V)) :
    (ℱ.image (fun A ↦ LinearMap.range (LinearMap.inl R R V) ⊔ A.map (LinearMap.inr R R V))).card =
      ℱ.card := by
  simp_rw [range_inl_sup_map_inr]
  exact Finset.card_image_of_injective _ fun _ _ ↦ top_prod_inj.mp

private theorem finrank_top_prod {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (A : Submodule F V) :
    Module.finrank F ↥((⊤ : Submodule F F).prod A) = 1 + Module.finrank F A := by
  let e : (F × A) ≃ₗ[F] ↥((⊤ : Submodule F F).prod A) :=
    { toFun := fun p ↦ ⟨(p.1, p.2.1), mem_prod.mpr ⟨trivial, p.2.2⟩⟩
      invFun := fun x ↦ (x.1.1, ⟨x.1.2, (mem_prod.mp x.2).2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Uniformity of the $1$-dimensional lift into $F \times V$: if $\mathcal{F} \subseteq
\mathrm{grassmannian}\ F\ V\ k$, then its lift lies in
$\mathrm{grassmannian}\ F\ (F \times V)\ (k + 1)$. -/
theorem image_inl_sup_map_inr_subset_grassmannian {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [DecidableEq (Submodule F (F × V))]
    {ℱ : Finset (Submodule F V)} {k : ℕ} (hℱ : ℱ ⊆ grassmannian F V k) :
    ℱ.image (fun A ↦ LinearMap.range (LinearMap.inl F F V) ⊔ A.map (LinearMap.inr F F V)) ⊆
      grassmannian F (F × V) (k + 1) := by
  intro G hG
  rcases Finset.mem_image.mp hG with ⟨A, hA, rfl⟩
  rw [range_inl_sup_map_inr, mem_grassmannian_iff, finrank_top_prod,
    mem_grassmannian_iff.mp (hℱ hA), add_comm]

end QuotientAndDirectSumLifts

/-! ### 4. $q$-Steiner Systems $S_q(t, k, n)$ and Odd-to-Even Reduction -/

section QSteinerSystem

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Relative $q$-Steiner system $S_q(t, k, \dim_F W)$ on an ambient subspace $W \le V$:
$1 \le t \le k \le \dim_F W$, $\mathcal{S} \subseteq \mathrm{grassmannianLe}\ W\ k$, and every
$T \in \mathrm{grassmannianLe}\ W\ t$ is contained in a unique $S \in \mathcal{S}$. -/
def IsQSteinerSystemOn (t k : ℕ) (W : Submodule F V) (𝒮 : Finset (Submodule F V)) : Prop :=
  1 ≤ t ∧ t ≤ k ∧ k ≤ Module.finrank F W ∧ 𝒮 ⊆ grassmannianLe W k ∧
    ∀ ⦃T⦄, T ∈ grassmannianLe W t → ∃! S, S ∈ 𝒮 ∧ T ≤ S

/-- Definitional unfolding of `IsQSteinerSystemOn`. -/
theorem isQSteinerSystemOn_def (t k : ℕ) (W : Submodule F V) (𝒮 : Finset (Submodule F V)) :
    IsQSteinerSystemOn t k W 𝒮 = (1 ≤ t ∧ t ≤ k ∧ k ≤ Module.finrank F W ∧
      𝒮 ⊆ grassmannianLe W k ∧ ∀ ⦃T⦄, T ∈ grassmannianLe W t → ∃! S, S ∈ 𝒮 ∧ T ≤ S) := rfl

/-- Characterization of `IsQSteinerSystemOn`. -/
@[simp, grind =]
theorem isQSteinerSystemOn_iff {t k : ℕ} {W : Submodule F V} {𝒮 : Finset (Submodule F V)} :
    IsQSteinerSystemOn t k W 𝒮 ↔ 1 ≤ t ∧ t ≤ k ∧ k ≤ Module.finrank F W ∧
      𝒮 ⊆ grassmannianLe W k ∧ ∀ ⦃T⦄, T ∈ grassmannianLe W t → ∃! S, S ∈ 𝒮 ∧ T ≤ S := Iff.rfl

/-- Ambient $q$-Steiner system $S_q(t, k, \dim_F V)$ on $V$: $1 \le t \le k \le \dim_F V$,
$\mathcal{H} \subseteq \mathrm{grassmannian}\ F\ V\ k$, and every
$T \in \mathrm{grassmannian}\ F\ V\ t$ is contained in a unique $H \in \mathcal{H}$. -/
def IsQSteinerSystem (t k : ℕ) (ℋ : Finset (Submodule F V)) : Prop :=
  1 ≤ t ∧ t ≤ k ∧ k ≤ Module.finrank F V ∧ ℋ ⊆ grassmannian F V k ∧
    ∀ ⦃T⦄, T ∈ grassmannian F V t → ∃! H, H ∈ ℋ ∧ T ≤ H

/-- Definitional unfolding of `IsQSteinerSystem`. -/
theorem isQSteinerSystem_def (t k : ℕ) (ℋ : Finset (Submodule F V)) :
    IsQSteinerSystem t k ℋ = (1 ≤ t ∧ t ≤ k ∧ k ≤ Module.finrank F V ∧ ℋ ⊆ grassmannian F V k ∧
      ∀ ⦃T⦄, T ∈ grassmannian F V t → ∃! H, H ∈ ℋ ∧ T ≤ H) := rfl

/-- Characterization of `IsQSteinerSystem`. -/
@[simp, grind =] theorem isQSteinerSystem_iff {t k : ℕ} {ℋ : Finset (Submodule F V)} :
    IsQSteinerSystem t k ℋ ↔ 1 ≤ t ∧ t ≤ k ∧ k ≤ Module.finrank F V ∧ ℋ ⊆ grassmannian F V k ∧
      ∀ ⦃T⦄, T ∈ grassmannian F V t → ∃! H, H ∈ ℋ ∧ T ≤ H := Iff.rfl

/-- `IsQSteinerSystemOn` on `⊤ : Submodule F V` coincides with `IsQSteinerSystem`. -/
theorem isQSteinerSystemOn_top_iff {t k : ℕ} {ℋ : Finset (Submodule F V)} :
    IsQSteinerSystemOn t k (⊤ : Submodule F V) ℋ ↔ IsQSteinerSystem t k ℋ := by
  simp [finrank_top F V]

/-- Two distinct blocks of a relative $q$-Steiner system $S_q(t, k, \dim_F W)$ intersect in
dimension strictly less than $t$. -/
theorem IsQSteinerSystemOn.finrank_inf_lt_of_ne {t k : ℕ} {W : Submodule F V}
    {𝒮 : Finset (Submodule F V)} (h𝒮 : IsQSteinerSystemOn t k W 𝒮)
    {S₁ S₂ : Submodule F V} (h₁ : S₁ ∈ 𝒮) (h₂ : S₂ ∈ 𝒮) (hne : S₁ ≠ S₂) :
    Module.finrank F ↥(S₁ ⊓ S₂) < t := by
  by_contra! hge
  obtain ⟨T, hT_le, hT_dim⟩ := exists_le_and_finrank_eq (S₁ ⊓ S₂) hge
  have hS₁W : S₁ ≤ W := (mem_grassmannianLe_iff.mp (h𝒮.2.2.2.1 h₁)).1
  have hTW : T ∈ grassmannianLe W t :=
    mem_grassmannianLe_iff.mpr ⟨(hT_le.trans inf_le_left).trans hS₁W, hT_dim⟩
  obtain ⟨S, -, huniq⟩ := h𝒮.2.2.2.2 hTW
  exact hne ((huniq S₁ ⟨h₁, hT_le.trans inf_le_left⟩).trans
    (huniq S₂ ⟨h₂, hT_le.trans inf_le_right⟩).symm)

/-- Two distinct blocks of an ambient $q$-Steiner system $S_q(t, k, n)$ intersect in dimension
strictly less than $t$. -/
theorem IsQSteinerSystem.finrank_inf_lt_of_ne {t k : ℕ} {ℋ : Finset (Submodule F V)}
    (hℋ : IsQSteinerSystem t k ℋ) {H₁ H₂ : Submodule F V}
    (h₁ : H₁ ∈ ℋ) (h₂ : H₂ ∈ ℋ) (hne : H₁ ≠ H₂) : Module.finrank F ↥(H₁ ⊓ H₂) < t :=
  (isQSteinerSystemOn_top_iff.mpr hℋ).finrank_inf_lt_of_ne h₁ h₂ hne

/-- Derived $i$-subspace replication identity for `IsQSteinerSystemOn`: for any subspace $I \le W$
of dimension $i \le t$,
$|\mathcal{S}_I| \cdot \binom{k - i}{t - i}_{|F|} = \binom{\dim_F W - i}{t - i}_{|F|}$. -/
theorem IsQSteinerSystemOn.card_containingSubfamily_mul_qBinom_eq {t k : ℕ} {W I : Submodule F V}
    {𝒮 : Finset (Submodule F V)} (h𝒮 : IsQSteinerSystemOn t k W 𝒮)
    (hIW : I ≤ W) (hIt : Module.finrank F I ≤ t) :
    (containingSubfamily 𝒮 I).card *
        qBinom (Nat.card F) (k - Module.finrank F I) (t - Module.finrank F I) =
      qBinom (Nat.card F) (Module.finrank F W - Module.finrank F I) (t - Module.finrank F I) := by
  classical
  rcases h𝒮 with ⟨_, htk, _, h𝒮_sub, huniq⟩
  let 𝒯 := ((grassmannianLe W t).finite_toSet.sep (fun T ↦ I ≤ T)).toFinset
  have hpart : 𝒯 = (containingSubfamily 𝒮 I).biUnion
      (fun S ↦ ((grassmannianLe S t).finite_toSet.sep (fun T ↦ I ≤ T)).toFinset) := by
    ext T; simp only [𝒯, Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_coe,
      mem_containingSubfamily_iff, mem_grassmannianLe_iff]
    refine ⟨fun ⟨⟨hTW, hTdim⟩, hIT⟩ ↦ ?_, ?_⟩
    · obtain ⟨S, ⟨hS, hTS⟩, -⟩ := huniq (mem_grassmannianLe_iff.mpr ⟨hTW, hTdim⟩)
      exact ⟨S, ⟨hS, hIT.trans hTS⟩, ⟨hTS, hTdim⟩, hIT⟩
    · rintro ⟨S, ⟨hS, -⟩, ⟨hTS, hTdim⟩, hIT⟩
      exact ⟨⟨hTS.trans (mem_grassmannianLe_iff.mp (h𝒮_sub hS)).1, hTdim⟩, hIT⟩
  have hdisj : ((containingSubfamily 𝒮 I) : Set (Submodule F V)).PairwiseDisjoint
      (fun S ↦ ((grassmannianLe S t).finite_toSet.sep (fun T ↦ I ≤ T)).toFinset) := by
    intro S₁ h₁ S₂ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]; intro T hT₁ hT₂
    simp only [Set.Finite.mem_toFinset, Finset.mem_coe, mem_grassmannianLe_iff] at hT₁ hT₂
    have hS₁ := (mem_containingSubfamily_iff.mp h₁).1
    have hS₂ := (mem_containingSubfamily_iff.mp h₂).1
    have hTW : T ∈ grassmannianLe W t := mem_grassmannianLe_iff.mpr
      ⟨hT₁.1.1.trans (mem_grassmannianLe_iff.mp (h𝒮_sub hS₁)).1, hT₁.1.2⟩
    obtain ⟨S, -, hu⟩ := huniq hTW
    exact hne ((hu S₁ ⟨hS₁, hT₁.1.1⟩).trans (hu S₂ ⟨hS₂, hT₂.1.1⟩).symm)
  have hcard𝒯 : 𝒯.card =
      qBinom (Nat.card F) (Module.finrank F W - Module.finrank F I) (t - Module.finrank F I) :=
    card_filter_le_grassmannianLe hIW hIt
  rw [← hcard𝒯, hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ S ∈ containingSubfamily 𝒮 I,
      ((grassmannianLe S t).finite_toSet.sep (fun T ↦ I ≤ T)).toFinset.card =
        qBinom (Nat.card F) (k - Module.finrank F I) (t - Module.finrank F I) := by
    intro S hS
    rcases mem_containingSubfamily_iff.mp hS with ⟨hS𝒮, hIS⟩
    rw [card_filter_le_grassmannianLe hIS hIt, (mem_grassmannianLe_iff.mp (h𝒮_sub hS𝒮)).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Exact cleared-denominator block-count identity for `IsQSteinerSystemOn`:
$|\mathcal{S}| \cdot \binom{k}{t}_{|F|} = \binom{\dim_F W}{t}_{|F|}$. -/
theorem IsQSteinerSystemOn.card_mul_qBinom_eq {t k : ℕ} {W : Submodule F V}
    {𝒮 : Finset (Submodule F V)} (h𝒮 : IsQSteinerSystemOn t k W 𝒮) :
    𝒮.card * qBinom (Nat.card F) k t = qBinom (Nat.card F) (Module.finrank F W) t := by
  simpa [finrank_bot] using
    h𝒮.card_containingSubfamily_mul_qBinom_eq (bot_le : (⊥ : Submodule F V) ≤ W)
      (by simp : Module.finrank F (⊥ : Submodule F V) ≤ t)

/-- Divisibility necessary condition for `IsQSteinerSystemOn`. -/
theorem IsQSteinerSystemOn.dvd_qBinom {t k : ℕ} {W : Submodule F V}
    {𝒮 : Finset (Submodule F V)} (h𝒮 : IsQSteinerSystemOn t k W 𝒮) :
    qBinom (Nat.card F) k t ∣ qBinom (Nat.card F) (Module.finrank F W) t :=
  ⟨𝒮.card, by rw [mul_comm, h𝒮.card_mul_qBinom_eq]⟩

/-- Natural-division cardinality formula for `IsQSteinerSystemOn`. -/
theorem IsQSteinerSystemOn.card_eq_div {t k : ℕ} {W : Submodule F V}
    {𝒮 : Finset (Submodule F V)} (h𝒮 : IsQSteinerSystemOn t k W 𝒮) :
    𝒮.card = qBinom (Nat.card F) (Module.finrank F W) t / qBinom (Nat.card F) k t := by
  rw [← h𝒮.card_mul_qBinom_eq, Nat.mul_div_cancel _ (Nat.qBinom_pos (Nat.card F) h𝒮.2.1)]

/-- Exact real-division cardinality formula for `IsQSteinerSystemOn`:
$(|\mathcal{S}| : \mathbb{R}) = \binom{\dim_F W}{t}_{|F|} / \binom{k}{t}_{|F|}$. -/
theorem IsQSteinerSystemOn.card_cast_real_eq_div {t k : ℕ} {W : Submodule F V}
    {𝒮 : Finset (Submodule F V)} (h𝒮 : IsQSteinerSystemOn t k W 𝒮) :
    (𝒮.card : ℝ) = ((qBinom (Nat.card F) (Module.finrank F W) t : ℕ) : ℝ) /
      ((qBinom (Nat.card F) k t : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((qBinom (Nat.card F) k t : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos (Nat.card F) h𝒮.2.1)
  rw [eq_div_iff hpos.ne']
  exact_mod_cast h𝒮.card_mul_qBinom_eq

/-- Derived $i$-subspace replication identity for ambient `IsQSteinerSystem`. -/
theorem IsQSteinerSystem.card_containingSubfamily_mul_qBinom_eq {t k : ℕ} {I : Submodule F V}
    {ℋ : Finset (Submodule F V)} (hℋ : IsQSteinerSystem t k ℋ) (hIt : Module.finrank F I ≤ t) :
    (containingSubfamily ℋ I).card *
        qBinom (Nat.card F) (k - Module.finrank F I) (t - Module.finrank F I) =
      qBinom (Nat.card F) (Module.finrank F V - Module.finrank F I) (t - Module.finrank F I) := by
  simpa [finrank_top F V] using
    (isQSteinerSystemOn_top_iff.mpr hℋ).card_containingSubfamily_mul_qBinom_eq le_top hIt

/-- Exact cleared-denominator block-count identity for `IsQSteinerSystem`. -/
theorem IsQSteinerSystem.card_mul_qBinom_eq {t k : ℕ} {ℋ : Finset (Submodule F V)}
    (hℋ : IsQSteinerSystem t k ℋ) :
    ℋ.card * qBinom (Nat.card F) k t = qBinom (Nat.card F) (Module.finrank F V) t := by
  simpa [finrank_top F V] using (isQSteinerSystemOn_top_iff.mpr hℋ).card_mul_qBinom_eq

/-- Divisibility necessary condition for `IsQSteinerSystem`. -/
theorem IsQSteinerSystem.dvd_qBinom {t k : ℕ} {ℋ : Finset (Submodule F V)}
    (hℋ : IsQSteinerSystem t k ℋ) :
    qBinom (Nat.card F) k t ∣ qBinom (Nat.card F) (Module.finrank F V) t := by
  simpa [finrank_top F V] using (isQSteinerSystemOn_top_iff.mpr hℋ).dvd_qBinom

/-- Natural-division cardinality formula for `IsQSteinerSystem`. -/
theorem IsQSteinerSystem.card_eq_div {t k : ℕ} {ℋ : Finset (Submodule F V)}
    (hℋ : IsQSteinerSystem t k ℋ) :
    ℋ.card = qBinom (Nat.card F) (Module.finrank F V) t / qBinom (Nat.card F) k t := by
  simpa [finrank_top F V] using (isQSteinerSystemOn_top_iff.mpr hℋ).card_eq_div

/-- Exact real-division cardinality formula for `IsQSteinerSystem`:
$(|\mathcal{H}| : \mathbb{R}) = \binom{\dim_F V}{t}_{|F|} / \binom{k}{t}_{|F|}$. -/
theorem IsQSteinerSystem.card_cast_real_eq_div {t k : ℕ} {ℋ : Finset (Submodule F V)}
    (hℋ : IsQSteinerSystem t k ℋ) :
    (ℋ.card : ℝ) = ((qBinom (Nat.card F) (Module.finrank F V) t : ℕ) : ℝ) /
      ((qBinom (Nat.card F) k t : ℕ) : ℝ) := by
  simpa [finrank_top F V] using (isQSteinerSystemOn_top_iff.mpr hℋ).card_cast_real_eq_div

/-- Converse packing characterization of `IsQSteinerSystemOn`: if $\mathcal{S} \subseteq
\mathrm{grassmannianLe}\ W\ k$ has pairwise intersections of dimension $< t$ and satisfies
$|\mathcal{S}| \cdot \binom{k}{t}_{|F|} = \binom{\dim_F W}{t}_{|F|}$, then $\mathcal{S}$ is a
$q$-Steiner system on $W$. -/
theorem isQSteinerSystemOn_of_card_mul_eq_of_finrank_inf_lt
    {t k : ℕ} {W : Submodule F V} {𝒮 : Finset (Submodule F V)}
    (ht : 1 ≤ t) (htk : t ≤ k) (hkW : k ≤ Module.finrank F W)
    (h𝒮_sub : 𝒮 ⊆ grassmannianLe W k)
    (hcard : 𝒮.card * qBinom (Nat.card F) k t = qBinom (Nat.card F) (Module.finrank F W) t)
    (hinf_lt : ∀ ⦃S₁⦄, S₁ ∈ 𝒮 → ∀ ⦃S₂⦄, S₂ ∈ 𝒮 → S₁ ≠ S₂ → Module.finrank F ↥(S₁ ⊓ S₂) < t) :
    IsQSteinerSystemOn t k W 𝒮 := by
  classical
  refine ⟨ht, htk, hkW, h𝒮_sub, ?_⟩
  have hdisj : (𝒮 : Set (Submodule F V)).PairwiseDisjoint (fun S ↦ grassmannianLe S t) := by
    intro S₁ h₁ S₂ h₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro T hT₁ hT₂
    rcases mem_grassmannianLe_iff.mp hT₁ with ⟨hTS₁, hTdim⟩
    have hTS₂ := (mem_grassmannianLe_iff.mp hT₂).1
    have hle : t ≤ Module.finrank F ↥(S₁ ⊓ S₂) :=
      hTdim ▸ finrank_mono (le_inf hTS₁ hTS₂)
    exact (hinf_lt h₁ h₂ hne).not_ge hle
  have hsub_u : 𝒮.biUnion (fun S ↦ grassmannianLe S t) ⊆ grassmannianLe W t := by
    intro T hT; rcases Finset.mem_biUnion.mp hT with ⟨S, hS, hTS⟩
    exact grassmannianLe_mono (mem_grassmannianLe_iff.mp (h𝒮_sub hS)).1 t hTS
  have hcard_u : (𝒮.biUnion (fun S ↦ grassmannianLe S t)).card = (grassmannianLe W t).card := by
    rw [Finset.card_biUnion hdisj, card_grassmannianLe, ← hcard]
    have hterm : ∀ S ∈ 𝒮, (grassmannianLe S t).card = qBinom (Nat.card F) k t := fun S hS ↦ by
      rw [card_grassmannianLe, (mem_grassmannianLe_iff.mp (h𝒮_sub hS)).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have heq_u : 𝒮.biUnion (fun S ↦ grassmannianLe S t) = grassmannianLe W t :=
    Finset.eq_of_subset_of_card_le hsub_u hcard_u.ge
  intro T hT
  have hT' : T ∈ 𝒮.biUnion (fun S ↦ grassmannianLe S t) := heq_u.symm ▸ hT
  rcases Finset.mem_biUnion.mp hT' with ⟨S, hS, hTS⟩
  refine ⟨S, ⟨hS, (mem_grassmannianLe_iff.mp hTS).1⟩, fun S' ⟨hS', hTS'⟩ ↦ ?_⟩
  by_contra hne
  have hle : t ≤ Module.finrank F ↥(S' ⊓ S) :=
    (mem_grassmannianLe_iff.mp hT).2 ▸ finrank_mono (le_inf hTS' (mem_grassmannianLe_iff.mp hTS).1)
  exact (hinf_lt hS' hS hne).not_ge hle

/-- Converse packing characterization of ambient `IsQSteinerSystem`. -/
theorem isQSteinerSystem_of_card_mul_eq_of_finrank_inf_lt
    {t k : ℕ} {ℋ : Finset (Submodule F V)}
    (ht : 1 ≤ t) (htk : t ≤ k) (hkV : k ≤ Module.finrank F V)
    (hℋ_sub : ℋ ⊆ grassmannian F V k)
    (hcard : ℋ.card * qBinom (Nat.card F) k t = qBinom (Nat.card F) (Module.finrank F V) t)
    (hinf_lt : ∀ ⦃H₁⦄, H₁ ∈ ℋ → ∀ ⦃H₂⦄, H₂ ∈ ℋ → H₁ ≠ H₂ → Module.finrank F ↥(H₁ ⊓ H₂) < t) :
    IsQSteinerSystem t k ℋ :=
  isQSteinerSystemOn_top_iff.mp <|
    isQSteinerSystemOn_of_card_mul_eq_of_finrank_inf_lt ht htk
      (by simpa [finrank_top F V] using hkV) (by simpa using hℋ_sub)
      (by simpa [finrank_top F V] using hcard) hinf_lt

/-- Trivial relative $q$-Steiner system $S_q(k, k, \dim_F W)$ formed by `grassmannianLe W k`. -/
theorem isQSteinerSystemOn_grassmannianLe_self {k : ℕ} {W : Submodule F V}
    (hk : 1 ≤ k) (hkW : k ≤ Module.finrank F W) :
    IsQSteinerSystemOn k k W (grassmannianLe W k) :=
  ⟨hk, le_rfl, hkW, Finset.Subset.refl _, fun T hT ↦
    ⟨T, ⟨hT, le_rfl⟩, fun _ ⟨hS, hTS⟩ ↦ (eq_of_le_of_finrank_eq hTS
      ((mem_grassmannianLe_iff.mp hT).2.trans (mem_grassmannianLe_iff.mp hS).2.symm)).symm⟩⟩

/-- Trivial ambient $q$-Steiner system $S_q(k, k, \dim_F V)$ formed by `grassmannian F V k`. -/
theorem isQSteinerSystem_grassmannian_self {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ Module.finrank F V) :
    IsQSteinerSystem k k (grassmannian F V k) := by
  rw [← isQSteinerSystemOn_top_iff, ← grassmannianLe_top]
  exact isQSteinerSystemOn_grassmannianLe_self hk (by rwa [finrank_top F V])

/-- Every relative $q$-Steiner system $S_q(t, 2t - 1, \dim_F W)$ is a cover-free family. -/
theorem IsQSteinerSystemOn.isSubspaceCoverFree {t : ℕ} {W : Submodule F V}
    {𝒮 : Finset (Submodule F V)} (h𝒮 : IsQSteinerSystemOn t (2 * t - 1) W 𝒮) :
    IsSubspaceCoverFree 𝒮 := by
  intro S₀ h₀ S₁ h₁ S₂ h₂ h01 h02 _ hle
  have ht : 1 ≤ t := h𝒮.1
  have hd0 : Module.finrank F S₀ = 2 * t - 1 := (mem_grassmannianLe_iff.mp (h𝒮.2.2.2.1 h₀)).2
  have hd01 : Module.finrank F ↥(S₀ ⊓ S₁) < t := h𝒮.finrank_inf_lt_of_ne h₀ h₁ h01
  have hd02 : Module.finrank F ↥(S₀ ⊓ S₂) < t := h𝒮.finrank_inf_lt_of_ne h₀ h₂ h02
  have hmod := finrank_sup_add_finrank_inf_eq (S₀ ⊓ S₁) (S₀ ⊓ S₂)
  have hle_dim := finrank_mono hle
  omega

/-- Every ambient $q$-Steiner system $S_q(t, 2t - 1, n)$ is a cover-free family. -/
theorem IsQSteinerSystem.isSubspaceCoverFree {t : ℕ} {ℋ : Finset (Submodule F V)}
    (hℋ : IsQSteinerSystem t (2 * t - 1) ℋ) : IsSubspaceCoverFree ℋ :=
  (isQSteinerSystemOn_top_iff.mpr hℋ).isSubspaceCoverFree

/-- Direct-sum lift of a relative $q$-Steiner system $S_q(t, 2t - 1, \dim_F W)$ along a disjoint
$1$-dimensional subspace $E$: $\{E \sqcup S : S \in \mathcal{S}\}$ is a $(2t)$-uniform cover-free
family of cardinality $\binom{\dim_F W}{t}_{|F|} / \binom{2t - 1}{t}_{|F|}$. -/
theorem IsQSteinerSystemOn.isSubspaceCoverFree_image_sup [DecidableEq (Submodule F V)]
    {t : ℕ} {E W : Submodule F V} {𝒮 : Finset (Submodule F V)}
    (h𝒮 : IsQSteinerSystemOn t (2 * t - 1) W 𝒮) (hEW : Disjoint E W)
    (hEdim : Module.finrank F E = 1) :
    𝒮.image (fun S ↦ E ⊔ S) ⊆ grassmannian F V (2 * t) ∧
    IsSubspaceCoverFree (𝒮.image (fun S ↦ E ⊔ S)) ∧
    (𝒮.image (fun S ↦ E ⊔ S)).card =
      qBinom (Nat.card F) (Module.finrank F W) t / qBinom (Nat.card F) (2 * t - 1) t := by
  have h𝒮W : ∀ S ∈ 𝒮, S ≤ W := fun S hS ↦ (mem_grassmannianLe_iff.mp (h𝒮.2.2.2.1 hS)).1
  refine ⟨?_, (isSubspaceCoverFree_image_sup_iff_of_disjoint hEW h𝒮W).mpr h𝒮.isSubspaceCoverFree,
    (card_image_sup_of_disjoint hEW h𝒮W).trans h𝒮.card_eq_div⟩
  intro F₀ hF₀; rcases Finset.mem_image.mp hF₀ with ⟨S, hS, rfl⟩
  have hES : Disjoint E S := hEW.mono_right (h𝒮W S hS)
  have hSdim : Module.finrank F S = 2 * t - 1 := (mem_grassmannianLe_iff.mp (h𝒮.2.2.2.1 hS)).2
  have hdim := finrank_sup_add_finrank_inf_eq E S
  rw [hES.eq_bot, finrank_bot, add_zero, hEdim, hSdim] at hdim
  have ht : 1 ≤ t := h𝒮.1
  exact mem_grassmannian_iff.mpr (by omega)

/-- External direct-sum lift of an ambient $q$-Steiner system $S_q(t, 2t - 1, n)$ into $F \times V$:
the lifted family lies in `grassmannian F (F × V) (2 * t)`, is cover-free, and has cardinality
$\binom{\dim_F V}{t}_{|F|} / \binom{2t - 1}{t}_{|F|}$. -/
theorem IsQSteinerSystem.isSubspaceCoverFree_image_inl_sup_map_inr
    [DecidableEq (Submodule F (F × V))] {t : ℕ} {ℋ : Finset (Submodule F V)}
    (hℋ : IsQSteinerSystem t (2 * t - 1) ℋ) :
    ℋ.image (fun A ↦ LinearMap.range (LinearMap.inl F F V) ⊔ A.map (LinearMap.inr F F V)) ⊆
      grassmannian F (F × V) (2 * t) ∧
    IsSubspaceCoverFree
      (ℋ.image (fun A ↦ LinearMap.range (LinearMap.inl F F V) ⊔ A.map (LinearMap.inr F F V))) ∧
    (ℋ.image (fun A ↦ LinearMap.range (LinearMap.inl F F V) ⊔ A.map (LinearMap.inr F F V))).card =
      qBinom (Nat.card F) (Module.finrank F V) t / qBinom (Nat.card F) (2 * t - 1) t := by
  have ht : 1 ≤ t := hℋ.1
  have hsub := image_inl_sup_map_inr_subset_grassmannian hℋ.2.2.2.1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * t)] at hsub
  exact ⟨hsub, (isSubspaceCoverFree_image_inl_sup_map_inr_iff ℋ).mpr hℋ.isSubspaceCoverFree,
    (card_image_inl_sup_map_inr ℋ).trans hℋ.card_eq_div⟩

/-- Odd-to-even equality deduction: if $\mathcal{F} \subseteq \mathrm{grassmannian}\ F\ V\ (2t - 1)$
has $1$-dimensional lift into $F \times V$ equal to $\{E_1 \sqcup S : S \in \mathcal{S}\}$ for some
line $E_1 \le F \times V$, complement $W_1$ (`IsCompl E₁ W₁`), and $q$-Steiner system
$S_q(t, 2t - 1, \dim_F W_1)$ $\mathcal{S}$ on $W_1$, then $\mathcal{F}$ is a $q$-Steiner system
$S_q(t, 2t - 1, \dim_F V)$ on $V$. -/
theorem isQSteinerSystem_of_image_inl_sup_map_inr_eq [DecidableEq (Submodule F (F × V))]
    {t : ℕ} {ℱ : Finset (Submodule F V)} (hℱ_sub : ℱ ⊆ grassmannian F V (2 * t - 1))
    {E₁ W₁ : Submodule F (F × V)} {𝒮 : Finset (Submodule F (F × V))}
    (hE₁dim : Module.finrank F E₁ = 1) (hcompl : IsCompl E₁ W₁)
    (h𝒮 : IsQSteinerSystemOn t (2 * t - 1) W₁ 𝒮)
    (hEq : ℱ.image (fun A ↦ LinearMap.range (LinearMap.inl F F V) ⊔ A.map (LinearMap.inr F F V)) =
      𝒮.image (fun S ↦ E₁ ⊔ S)) :
    IsQSteinerSystem t (2 * t - 1) ℱ := by
  have hFV_dim : Module.finrank F (F × V) = 1 + Module.finrank F V := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hW₁_dim : Module.finrank F W₁ = Module.finrank F V := by
    have h := finrank_sup_add_finrank_inf_eq E₁ W₁
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top F (F × V), finrank_bot, add_zero, hE₁dim,
      hFV_dim] at h
    omega
  have h𝒮W₁ : ∀ S ∈ 𝒮, S ≤ W₁ := fun S hS ↦ (mem_grassmannianLe_iff.mp (h𝒮.2.2.2.1 hS)).1
  have hcard_eq : ℱ.card = 𝒮.card := by
    rw [← card_image_inl_sup_map_inr ℱ, hEq, card_image_sup_of_disjoint hcompl.disjoint h𝒮W₁]
  have hcard_mul : ℱ.card * qBinom (Nat.card F) (2 * t - 1) t =
      qBinom (Nat.card F) (Module.finrank F V) t := by
    rw [hcard_eq, ← hW₁_dim]; exact h𝒮.card_mul_qBinom_eq
  refine isQSteinerSystem_of_card_mul_eq_of_finrank_inf_lt h𝒮.1 h𝒮.2.1
    (hW₁_dim ▸ h𝒮.2.2.1) hℱ_sub hcard_mul ?_
  intro A₁ hA₁ A₂ hA₂ hne
  let lift : Submodule F V → Submodule F (F × V) :=
    fun A ↦ LinearMap.range (LinearMap.inl F F V) ⊔ A.map (LinearMap.inr F F V)
  have hG₁ : lift A₁ ∈ 𝒮.image (fun S ↦ E₁ ⊔ S) := hEq ▸ Finset.mem_image_of_mem lift hA₁
  have hG₂ : lift A₂ ∈ 𝒮.image (fun S ↦ E₁ ⊔ S) := hEq ▸ Finset.mem_image_of_mem lift hA₂
  rcases Finset.mem_image.mp hG₁ with ⟨S₁, hS₁, hEq₁⟩
  rcases Finset.mem_image.mp hG₂ with ⟨S₂, hS₂, hEq₂⟩
  have hSne : S₁ ≠ S₂ := fun hS ↦ hne <| by
    have hXY : lift A₁ = lift A₂ := hEq₁.symm.trans (hS ▸ hEq₂)
    simpa only [lift, range_inl_sup_map_inr, top_prod_inj] using hXY
  have hinf_prod : lift A₁ ⊓ lift A₂ = (⊤ : Submodule F F).prod (A₁ ⊓ A₂) := by
    simp only [lift, range_inl_sup_map_inr]; ext ⟨c, v⟩; simp [mem_prod]
  have hdim_left : Module.finrank F ↥(lift A₁ ⊓ lift A₂) = 1 + Module.finrank F ↥(A₁ ⊓ A₂) := by
    rw [hinf_prod, finrank_top_prod]
  have hdim_right : Module.finrank F ↥((E₁ ⊔ S₁) ⊓ (E₁ ⊔ S₂)) =
      1 + Module.finrank F ↥(S₁ ⊓ S₂) := by
    rw [sup_inf_sup_of_disjoint hcompl.disjoint (h𝒮W₁ S₁ hS₁) (h𝒮W₁ S₂ hS₂)]
    have h := finrank_sup_add_finrank_inf_eq E₁ (S₁ ⊓ S₂)
    rw [(hcompl.disjoint.mono_right (inf_le_left.trans (h𝒮W₁ S₁ hS₁))).eq_bot, finrank_bot,
      add_zero, hE₁dim] at h
    exact h
  have hltS : Module.finrank F ↥(S₁ ⊓ S₂) < t := h𝒮.finrank_inf_lt_of_ne hS₁ hS₂ hSne
  rw [← hEq₁, ← hEq₂] at hdim_left
  omega

end QSteinerSystem

/-! ### 5. Concrete Positive and Negative Witnesses over `ZMod 2` -/

section DefsWitnesses

/-- Positive witness for `IsQSteinerSystem` ($1 = t < k = 2 < n = 4$) over $\mathbb{F}_2$: the
Desarguesian $1$-spread of $(\mathbb{Z}/2\mathbb{Z})^2 \times (\mathbb{Z}/2\mathbb{Z})^2$ consists
of $5$ pairwise-disjoint planes forming an $S_2(1, 2, 4)$. -/
theorem exists_isQSteinerSystem_one_two_four_zmod_two :
    ∃ ℋ : Finset (Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))),
      IsQSteinerSystem 1 2 ℋ ∧ ℋ.card = 5 := by
  classical
  let U := Fin 2 → ZMod 2
  let mkLin (a b c d : ZMod 2) : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun x i ↦ if i = 0 then a * x 0 + b * x 1 else c * x 0 + d * x 1
      map_add' := fun x y ↦ by ext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r x ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let f : Fin 4 → (U →ₗ[ZMod 2] U) :=
    ![mkLin 0 0 0 0, mkLin 1 0 0 1, mkLin 0 1 1 1, mkLin 1 1 1 0]
  let gr (g : U →ₗ[ZMod 2] U) : Submodule (ZMod 2) (U × U) :=
    LinearMap.range (LinearMap.inl (ZMod 2) U U + LinearMap.inr (ZMod 2) U U ∘ₗ g)
  let Hinf : Submodule (ZMod 2) (U × U) := LinearMap.range (LinearMap.inr (ZMod 2) U U)
  have hU_dim : Module.finrank (ZMod 2) U = 2 := Module.finrank_fin_fun (ZMod 2)
  have hUU_dim : Module.finrank (ZMod 2) (U × U) = 4 := by rw [Module.finrank_prod, hU_dim]
  have hgr_dim : ∀ g : U →ₗ[ZMod 2] U, Module.finrank (ZMod 2) (gr g) = 2 := fun g ↦
    (LinearEquiv.ofInjective (LinearMap.inl (ZMod 2) U U + LinearMap.inr (ZMod 2) U U ∘ₗ g)
      (fun _ _ h ↦ by simpa using congrArg Prod.fst h)).finrank_eq.symm.trans hU_dim
  have hHinf_dim : Module.finrank (ZMod 2) Hinf = 2 :=
    (LinearEquiv.ofInjective (LinearMap.inr (ZMod 2) U U)
      LinearMap.inr_injective).finrank_eq.symm.trans hU_dim
  have hsep : ∀ i j : Fin 4, i ≠ j → ∀ u : U, f i u = f j u → u = 0 := by decide
  have hgr_inf : ∀ {i j : Fin 4}, i ≠ j → gr (f i) ⊓ gr (f j) = ⊥ := fun {i j} hij ↦ by
    rw [eq_bot_iff]; rintro ⟨u, v⟩ ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    obtain ⟨rfl, rfl⟩ : x₁ = u ∧ f i x₁ = v := Prod.mk.inj (by simpa using hx₁)
    obtain ⟨rfl, h₂⟩ : x₂ = x₁ ∧ f j x₂ = f i x₁ := Prod.mk.inj (by simpa using hx₂)
    have hu0 : x₂ = 0 := hsep i j hij x₂ h₂.symm; subst hu0; simp
  have hgr_inf_snd : ∀ i : Fin 4, gr (f i) ⊓ Hinf = ⊥ := fun i ↦ by
    rw [eq_bot_iff]; rintro ⟨u, v⟩ ⟨⟨x, hx⟩, ⟨w, hw⟩⟩
    obtain ⟨rfl, rfl⟩ : x = u ∧ f i x = v := Prod.mk.inj (by simpa using hx)
    obtain ⟨hx0, -⟩ : 0 = x ∧ w = f i x := Prod.mk.inj (by simpa using hw)
    subst hx0; simp
  let S : Finset (Submodule (ZMod 2) (U × U)) := Finset.univ.image (fun i : Fin 4 ↦ gr (f i))
  have hS_card : S.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun i j hEq ↦ ?_), Finset.card_univ, Fintype.card_fin]
    by_contra hij; have hbot := hgr_inf hij; rw [hEq, inf_idem] at hbot
    have hd := hgr_dim (f j); rw [hbot, finrank_bot] at hd; omega
  have hHinf_notMem : Hinf ∉ S := by
    rintro hmem; rcases Finset.mem_image.mp hmem with ⟨i, -, hEq⟩
    have hbot := hgr_inf_snd i; rw [hEq, inf_idem] at hbot
    rw [hbot, finrank_bot] at hHinf_dim; omega
  let ℋ : Finset (Submodule (ZMod 2) (U × U)) := insert Hinf S
  have hℋ_card : ℋ.card = 5 := by rw [Finset.card_insert_of_notMem hHinf_notMem, hS_card]
  have hℋ_sub : ℋ ⊆ grassmannian (ZMod 2) (U × U) 2 := by
    intro G hG; rcases Finset.mem_insert.mp hG with rfl | hGS
    · exact mem_grassmannian_iff.mpr hHinf_dim
    · rcases Finset.mem_image.mp hGS with ⟨i, -, rfl⟩
      exact mem_grassmannian_iff.mpr (hgr_dim (f i))
  have hcard_mul : ℋ.card * qBinom (Nat.card (ZMod 2)) 2 1 =
      qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (U × U)) 1 := by
    rw [hℋ_card, Nat.card_zmod 2, hUU_dim, qBinom_one_right, qBinom_one_right]; decide
  have hinf_lt : ∀ ⦃G₁⦄, G₁ ∈ ℋ → ∀ ⦃G₂⦄, G₂ ∈ ℋ → G₁ ≠ G₂ →
      Module.finrank (ZMod 2) ↥(G₁ ⊓ G₂) < 1 := by
    intro G₁ h₁ G₂ h₂ hne
    have hbot : G₁ ⊓ G₂ = ⊥ := by
      rcases Finset.mem_insert.mp h₁ with rfl | h₁S <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂S
      · exact False.elim (hne rfl)
      · rcases Finset.mem_image.mp h₂S with ⟨j, -, rfl⟩; rw [inf_comm]; exact hgr_inf_snd j
      · rcases Finset.mem_image.mp h₁S with ⟨i, -, rfl⟩; exact hgr_inf_snd i
      · rcases Finset.mem_image.mp h₁S with ⟨i, -, rfl⟩
        rcases Finset.mem_image.mp h₂S with ⟨j, -, rfl⟩
        exact hgr_inf (fun hij ↦ hne (by rw [hij]))
    rw [hbot, finrank_bot]; exact Nat.zero_lt_one
  exact ⟨ℋ, isQSteinerSystem_of_card_mul_eq_of_finrank_inf_lt le_rfl (by decide)
    (by change 2 ≤ Module.finrank (ZMod 2) (U × U); omega) hℋ_sub hcard_mul hinf_lt, hℋ_card⟩

/-- Positive witness for `IsSubspaceCoverFree` over $\mathbb{F}_2$: a $5$-element $2$-uniform
cover-free family of planes in $(\mathbb{Z}/2\mathbb{Z})^2 \times (\mathbb{Z}/2\mathbb{Z})^2$. -/
theorem exists_isSubspaceCoverFree_four_zmod_two :
    ∃ ℋ : Finset (Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))),
      ℋ ⊆ grassmannian (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) 2 ∧
      ℋ.card = 5 ∧ IsSubspaceCoverFree ℋ := by
  obtain ⟨ℋ, hℋ, hcard⟩ := exists_isQSteinerSystem_one_two_four_zmod_two
  refine ⟨ℋ, hℋ.2.2.2.1, hcard, fun F₀ h₀ F₁ h₁ F₂ h₂ h01 h02 _ hle ↦ ?_⟩
  have hbot : F₀ ⊓ F₁ = ⊥ :=
    finrank_eq_zero.mp (Nat.lt_one_iff.mp (hℋ.finrank_inf_lt_of_ne h₀ h₁ h01))
  rw [hbot, bot_sup_eq, le_inf_iff] at hle
  exact h02 (eq_of_le_of_finrank_eq hle.2
    ((mem_grassmannian_iff.mp (hℋ.2.2.2.1 h₀)).trans
      (mem_grassmannian_iff.mp (hℋ.2.2.2.1 h₂)).symm))

/-- Negative witness for `IsSubspaceCoverFree` over $\mathbb{F}_2$: the three coordinate planes in
$(\mathbb{Z}/2\mathbb{Z})^3$ form a $3$-element $2$-uniform family failing cover-freeness. -/
theorem exists_not_isSubspaceCoverFree_fin_three_zmod_two :
    ∃ ℱ : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2)),
      ℱ ⊆ grassmannian (ZMod 2) (Fin 3 → ZMod 2) 2 ∧ ℱ.card = 3 ∧ ¬ IsSubspaceCoverFree ℱ := by
  classical
  let e : Fin 3 → (Fin 3 → ZMod 2) := Pi.basisFun (ZMod 2) (Fin 3)
  let K : Fin 3 → Submodule (ZMod 2) (Fin 3 → ZMod 2) := fun i ↦ LinearMap.ker (LinearMap.proj i)
  have hVdim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  have hdimK : ∀ i : Fin 3, Module.finrank (ZMod 2) (K i) = 2 := fun i ↦ by
    have hsurj : Function.Surjective
        (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) i) := fun c ↦ ⟨fun _ ↦ c, rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) i)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top (ZMod 2) (ZMod 2), Module.finrank_self,
      hVdim] at hrn
    dsimp only [K]; omega
  have hne : ∀ {i j : Fin 3}, i ≠ j → K i ≠ K j := fun {i j} hij hEq ↦ by
    have hj : e j ∈ K i := by simp [K, e, Pi.basisFun_apply, hij.symm]
    rw [hEq] at hj; simp [K, e, Pi.basisFun_apply] at hj
  let ℱ : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2)) := {K 2, K 1, K 0}
  have hℱ_sub : ℱ ⊆ grassmannian (ZMod 2) (Fin 3 → ZMod 2) 2 := by
    intro G hG; simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hG
    rcases hG with rfl | rfl | rfl <;> exact mem_grassmannian_iff.mpr (hdimK _)
  have hℱ_card : ℱ.card = 3 := by
    rw [Finset.card_insert_of_notMem
        (by simp [hne (by decide : (2 : Fin 3) ≠ 1), hne (by decide : (2 : Fin 3) ≠ 0)]),
      Finset.card_insert_of_notMem (by simp [hne (by decide : (1 : Fin 3) ≠ 0)]),
      Finset.card_singleton]
  refine ⟨ℱ, hℱ_sub, hℱ_card, fun hcf ↦ @hcf (K 2) (by simp [ℱ]) (K 1) (by simp [ℱ]) (K 0)
    (by simp [ℱ]) (hne (by decide)) (hne (by decide)) (hne (by decide)) fun v hv ↦ ?_⟩
  have hv2 : v 2 = 0 := hv
  have hsplit : v = v 0 • e 0 + v 1 • e 1 := by
    ext i; fin_cases i <;> simp [e, Pi.basisFun_apply, hv2]
  rw [hsplit]; exact add_mem_sup
    ⟨smul_mem _ _ (by simp [K, e, Pi.basisFun_apply]),
      smul_mem _ _ (by simp [K, e, Pi.basisFun_apply])⟩
    ⟨smul_mem _ _ (by simp [K, e, Pi.basisFun_apply]),
      smul_mem _ _ (by simp [K, e, Pi.basisFun_apply])⟩

/-- Negative witness for `IsQSteinerSystem` over $\mathbb{F}_2$: no $S_2(1, 2, 3)$ exists on
$(\mathbb{Z}/2\mathbb{Z})^3$ since $\binom{2}{1}_2 = 3 \nmid 7 = \binom{3}{1}_2$. -/
theorem not_isQSteinerSystem_one_two_three_zmod_two
    (ℋ : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2))) : ¬ IsQSteinerSystem 1 2 ℋ := by
  intro hℋ; have hdvd := hℋ.dvd_qBinom
  rw [Nat.card_zmod 2, Module.finrank_fin_fun, qBinom_two_three_one, qBinom_one_right] at hdvd
  revert hdvd; decide

end DefsWitnesses

end Papers.arxiv_2407_20614
