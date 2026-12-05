module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Jorge Neves, Eliseo
   Sarmiento, "The minimum distance of a parameterized code over an even cycle",
   arXiv:2403.05445, https://arxiv.org/abs/2403.05445. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ParameterizedCode

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Even-Cycle Toric Setup, Dimension, and Affine Zero Count

Formalizes the preliminaries from Section 2 of *The minimum distance of a parameterized code over
an even cycle* (`arXiv:2403.05445`): the projective toric subset $X \subseteq \mathbb{P}^{2k-1}$
parameterized by an even cycle $\mathcal{C}_{2k}$ ($2 \le k$), its isomorphism with the graph
toric subset of `SimpleGraph.cycleGraph (2 * k)`, its cardinality
$\lvert X\rvert = (q - 1)^{2k - 2}$,
the degree-$1$ parameterized code $C = C_X(1)$ and proof that $\dim_{\mathbb{F}} C = 2k$ for
$q > 2$, and the affine torus zero count $\mathbf{z}(f_1, \dots, f_\ell)$ together with the
identity $\lvert Z(F) \cap X\rvert (q - 1)^2 = \mathbf{z}(f)$.

## Main declarations

* `Papers.«arxiv-2403.05445».evenCycleNext`, `Papers.«arxiv-2403.05445».evenCyclePrev`:
  cyclic successor and predecessor on `Fin (2 * k)`.
* `Papers.«arxiv-2403.05445».evenCyclePoint`, `Papers.«arxiv-2403.05445».evenCycleToricSet`:
  parameterized projective toric subset over $\mathcal{C}_{2k}$.
* `Papers.«arxiv-2403.05445».evenCycleEdgeEquiv`,
  `Papers.«arxiv-2403.05445».evenCycleToricSet_eq_map_graphToricSubset`:
  identification of `evenCycleToricSet` with `InformationTheory.graphToricSubset` of
  `SimpleGraph.cycleGraph (2 * k)`.
* `Papers.«arxiv-2403.05445».natCard_evenCycleToricSet`:
  $\lvert X\rvert = (q - 1)^{2k - 2}$.
* `Papers.«arxiv-2403.05445».evenCycleCode`, `Papers.«arxiv-2403.05445».finrank_evenCycleCode`:
  the parameterized code of order $1$ over $\mathcal{C}_{2k}$ and its dimension $2k$ for $q > 2$.
* `Papers.«arxiv-2403.05445».torusZeroCount`, `Papers.«arxiv-2403.05445».evenCyclePullback`,
  `Papers.«arxiv-2403.05445».card_zeroSet_evenCycleToricSet`,
  `Papers.«arxiv-2403.05445».hammingNorm_projEvalLinearMap_evenCycleToricSet`:
  torus zero count and the correspondence between projective zeros on $X$ and zeros on
  $(\mathbb{F}^*)^{2k}$.

## Source correspondence

* `main.tex` (`arXiv:2403.05445`):
  * §2.1, `\eqref{eq: the set}`: `evenCyclePoint`, `evenCycleToricSet`,
    `natCard_evenCycleToricSet`.
  * §2.2: `evenCycleCode`, `projectiveVanishingIdeal_evenCycleToricSet_inf_degree_one`,
    `finrank_evenCycleCode`.
  * §2.3, `\label{lemma: zeros affine}`: `torusZeroCount`, `evenCyclePullback`,
    `card_zeroSet_evenCycleToricSet`, `card_zeroSet_evenCycleToricSet_eq_div`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_05445

/-! ### 1. Cyclic index operations on `Fin (2 * k)` -/

section CyclicIndices

/-- Cyclic successor `(i + 1) mod (2 * k)` on `Fin (2 * k)`. -/
def evenCycleNext {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩

/-- Definitional formula for `evenCycleNext`. -/
theorem evenCycleNext_def {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    evenCycleNext hk i = ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
  (rfl)

/-- Cyclic predecessor `(i + 2 * k - 1) mod (2 * k)` on `Fin (2 * k)`. -/
def evenCyclePrev {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨(i.1 + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩

/-- Definitional formula for `evenCyclePrev`. -/
theorem evenCyclePrev_def {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    evenCyclePrev hk i = ⟨(i.1 + (2 * k - 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
  (rfl)

@[simp]
theorem evenCyclePrev_next {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    evenCyclePrev hk (evenCycleNext hk i) = i := by
  apply Fin.ext
  change ((i.1 + 1) % (2 * k) + (2 * k - 1)) % (2 * k) = i.1
  rw [Nat.mod_add_mod, show i.1 + 1 + (2 * k - 1) = i.1 + 2 * k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

@[simp]
theorem evenCycleNext_prev {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    evenCycleNext hk (evenCyclePrev hk i) = i := by
  apply Fin.ext
  change ((i.1 + (2 * k - 1)) % (2 * k) + 1) % (2 * k) = i.1
  rw [Nat.mod_add_mod, show i.1 + (2 * k - 1) + 1 = i.1 + 2 * k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

theorem evenCycleNext_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (evenCycleNext hk) :=
  fun _ _ h ↦ by simpa using congrArg (evenCyclePrev hk) h

theorem evenCycleNext_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    evenCycleNext hk i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  change (i.1 + 1) % (2 * k) = i.1 at hv
  have _ := i.2
  by_cases hi : i.1 + 1 < 2 * k
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have : i.1 + 1 = 2 * k := by omega
    rw [this, Nat.mod_self] at hv; omega

theorem evenCycleNext_ne_prev {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    evenCycleNext hk i ≠ evenCyclePrev hk i := by
  intro h
  have hv := congrArg Fin.val (congrArg (evenCycleNext hk) h)
  rw [evenCycleNext_prev] at hv
  change ((i.1 + 1) % (2 * k) + 1) % (2 * k) = i.1 at hv
  rw [Nat.mod_add_mod] at hv
  have _ := i.2
  by_cases hi : i.1 + 2 < 2 * k
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma fin_sub_val_eq_one_iff {k : ℕ} (hk : 2 ≤ k) (a b : Fin (2 * k)) :
    (a - b).val = 1 ↔ a = evenCycleNext hk b := by
  let _ : NeZero (2 * k) := ⟨by omega⟩
  have h1 : (1 : Fin (2 * k)).val = 1 := (Fin.val_one' (2 * k)).trans (Nat.mod_eq_of_lt (by omega))
  have hnext : evenCycleNext hk b = b + 1 := by
    apply Fin.ext
    change (b.1 + 1) % (2 * k) = (b.1 + (1 : Fin (2 * k)).val) % (2 * k)
    rw [h1]
  rw [← h1, ← Fin.ext_iff, sub_eq_iff_eq_add, add_comm, hnext]

theorem cycleGraph_adj_evenCycleNext {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    (SimpleGraph.cycleGraph (2 * k)).Adj i (evenCycleNext hk i) := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  exact (fin_sub_val_eq_one_iff hk _ i).mpr rfl

theorem cycleGraph_adj_iff_evenCycleNext {k : ℕ} (hk : 2 ≤ k) (u v : Fin (2 * k)) :
    (SimpleGraph.cycleGraph (2 * k)).Adj u v ↔
      v = evenCycleNext hk u ∨ u = evenCycleNext hk v := by
  rw [SimpleGraph.cycleGraph_adj', fin_sub_val_eq_one_iff hk u v,
    fin_sub_val_eq_one_iff hk v u, or_comm]

end CyclicIndices

/-! ### 2. Even-cycle toric set and graph identification -/

section EvenCycleToricSet

/-- The projective point `(x₀ x₁ : x₁ x₂ : ... : x_{2k-1} x₀) ∈ ℙ(F^(2k))` associated to a
unit tuple `x : Fin (2 * k) → Fˣ`. -/
def evenCyclePoint (F : Type*) [Field F] {k : ℕ} (hk : 2 ≤ k) (x : Fin (2 * k) → Fˣ) :
    ℙ F (Fin (2 * k) → F) :=
  @InformationTheory.projectiveTorusOfUnits F (Fin (2 * k)) _ ⟨⟨0, by omega⟩⟩
    fun i ↦ x i * x (evenCycleNext hk i)

/-- Definitional formula for `evenCyclePoint`. -/
theorem evenCyclePoint_def (F : Type*) [Field F] {k : ℕ} (hk : 2 ≤ k) (x : Fin (2 * k) → Fˣ) :
    evenCyclePoint F hk x =
      @InformationTheory.projectiveTorusOfUnits F (Fin (2 * k)) _ ⟨⟨0, by omega⟩⟩
        fun i ↦ x i * x (evenCycleNext hk i) :=
  (rfl)

theorem evenCyclePoint_mem_projectiveTorus (F : Type*) [Field F] {k : ℕ} (hk : 2 ≤ k)
    (x : Fin (2 * k) → Fˣ) :
    evenCyclePoint F hk x ∈ InformationTheory.projectiveTorus F (Fin (2 * k)) :=
  @InformationTheory.projectiveTorusOfUnits_mem F (Fin (2 * k)) _ ⟨⟨0, by omega⟩⟩ _

theorem evenCyclePoint_eq_iff (F : Type*) [Field F] {k : ℕ} (hk : 2 ≤ k)
    (x y : Fin (2 * k) → Fˣ) :
    evenCyclePoint F hk x = evenCyclePoint F hk y ↔
      ∃ c : Fˣ, ∀ i : Fin (2 * k),
        x i * x (evenCycleNext hk i) = c * (y i * y (evenCycleNext hk i)) :=
  @InformationTheory.projectiveTorusOfUnits_eq_iff F (Fin (2 * k)) _ ⟨⟨0, by omega⟩⟩ _ _

/-- The projective toric subset $X \subseteq \mathbb{P}^{2k-1}$ parameterized by the even cycle
$\mathcal{C}_{2k}$ ($2 \le k$). -/
def evenCycleToricSet (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k) :
    Set (ℙ F (Fin (2 * k) → F)) :=
  {P | ∃ x : Fin (2 * k) → Fˣ, P = evenCyclePoint F hk x}

/-- Definitional formula for `evenCycleToricSet`. -/
theorem evenCycleToricSet_def (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k) :
    evenCycleToricSet F k hk = {P | ∃ x : Fin (2 * k) → Fˣ, P = evenCyclePoint F hk x} :=
  (rfl)

/-- Membership characterization for `evenCycleToricSet`. -/
@[simp, grind =]
theorem mem_evenCycleToricSet_iff {F : Type*} [Field F] {k : ℕ} {hk : 2 ≤ k}
    {P : ℙ F (Fin (2 * k) → F)} :
    P ∈ evenCycleToricSet F k hk ↔ ∃ x : Fin (2 * k) → Fˣ, P = evenCyclePoint F hk x :=
  Iff.rfl

theorem evenCyclePoint_mem_evenCycleToricSet {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k)
    (x : Fin (2 * k) → Fˣ) :
    evenCyclePoint F hk x ∈ evenCycleToricSet F k hk :=
  ⟨x, rfl⟩

theorem evenCycleToricSet_subset_projectiveTorus (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k) :
    evenCycleToricSet F k hk ⊆ InformationTheory.projectiveTorus F (Fin (2 * k)) := by
  rintro P ⟨x, rfl⟩
  exact evenCyclePoint_mem_projectiveTorus F hk x

theorem evenCycleToricSet_subset_affineOpen (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k)
    (i₀ : Fin (2 * k)) :
    evenCycleToricSet F k hk ⊆ Projectivization.affineOpen i₀ :=
  (evenCycleToricSet_subset_projectiveTorus F k hk).trans
    (InformationTheory.projectiveTorus_subset_affineOpen i₀)

/-- Explicit bijection `Fin (2 * k) ≃ (SimpleGraph.cycleGraph (2 * k)).edgeSet` sending `i` to
`{i, evenCycleNext hk i}`. -/
def evenCycleEdgeEquiv (k : ℕ) (hk : 2 ≤ k) :
    Fin (2 * k) ≃ (SimpleGraph.cycleGraph (2 * k)).edgeSet where
  toFun i := ⟨s(i, evenCycleNext hk i),
    (SimpleGraph.cycleGraph (2 * k)).mem_edgeSet.mpr (cycleGraph_adj_evenCycleNext hk i)⟩
  invFun e := Sym2.lift ⟨fun u v ↦
    if evenCycleNext hk u = v then u else
    if evenCycleNext hk v = u then v else min u v, fun u v ↦ by
      by_cases huv : evenCycleNext hk u = v
      · have hvu : evenCycleNext hk v ≠ u := by
          intro hvu
          rw [← huv] at hvu
          exact evenCycleNext_ne_prev hk u
            (by simpa [hvu] using (evenCyclePrev_next hk (evenCycleNext hk u)).symm)
        simp [huv, hvu]
      · by_cases hvu : evenCycleNext hk v = u
        · simp [huv, hvu]
        · simp [huv, hvu, min_comm]⟩ e.1
  left_inv i := by
    simp only [Sym2.lift_mk, ↓reduceIte]
  right_inv e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : (SimpleGraph.cycleGraph (2 * k)).Adj u v :=
      (SimpleGraph.cycleGraph (2 * k)).mem_edgeSet.mp he
    apply Subtype.ext
    change s(Sym2.lift _ s(u, v), evenCycleNext hk (Sym2.lift _ s(u, v))) = s(u, v)
    rw [Sym2.lift_mk]
    rcases (cycleGraph_adj_iff_evenCycleNext hk u v).mp huv with rfl | rfl
    · simp
    · have hne : evenCycleNext hk (evenCycleNext hk v) ≠ v := by
        intro h
        exact evenCycleNext_ne_prev hk (evenCycleNext hk v)
          (by rw [h, evenCyclePrev_next])
      simp [hne, Sym2.eq_swap]

@[simp]
theorem evenCycleEdgeEquiv_apply {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    (evenCycleEdgeEquiv k hk i).1 = s(i, evenCycleNext hk i) :=
  (rfl)

theorem nonempty_edgeSet_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (SimpleGraph.cycleGraph (2 * k)).edgeSet :=
  ⟨evenCycleEdgeEquiv k hk ⟨0, by omega⟩⟩

/-- Identification of `evenCycleToricSet F k hk` as the projective coordinate relabeling of
`InformationTheory.graphToricSubset F (SimpleGraph.cycleGraph (2 * k))` along
`evenCycleEdgeEquiv`. -/
theorem evenCycleToricSet_eq_map_graphToricSubset (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k) :
    let σ := (evenCycleEdgeEquiv k hk).symm
    let eσ : ((SimpleGraph.cycleGraph (2 * k)).edgeSet → F) ≃ₗ[F] (Fin (2 * k) → F) :=
      LinearEquiv.funCongrLeft F F σ.symm
    evenCycleToricSet F k hk =
      Projectivization.map eσ.toLinearMap eσ.injective ''
        InformationTheory.graphToricSubset F (SimpleGraph.cycleGraph (2 * k)) := by
  intro σ eσ
  have hE : Nonempty (SimpleGraph.cycleGraph (2 * k)).edgeSet :=
    nonempty_edgeSet_cycleGraph_even hk
  have hpt (x : Fin (2 * k) → Fˣ) :
      Projectivization.map eσ.toLinearMap eσ.injective
          (InformationTheory.graphToricPoint (SimpleGraph.cycleGraph (2 * k)) x) =
        evenCyclePoint F hk x := by
    rw [InformationTheory.graphToricPoint_def, InformationTheory.projectiveTorusOfUnits_def,
      Projectivization.map_mk, evenCyclePoint_def, InformationTheory.projectiveTorusOfUnits_def]
    congr 1
    funext i
    change ((InformationTheory.edgeMonomialValue x ((evenCycleEdgeEquiv k hk) i).1 : Fˣ) : F) =
      ((x i * x (evenCycleNext hk i) : Fˣ) : F)
    rw [evenCycleEdgeEquiv_apply, InformationTheory.edgeMonomialValue_mk]
  ext P
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨InformationTheory.graphToricPoint (SimpleGraph.cycleGraph (2 * k)) x,
      InformationTheory.graphToricPoint_mem_graphToricSubset _ x, hpt x⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨x, rfl⟩ := (InformationTheory.mem_graphToricSubset_iff_of_nonempty (hE := hE)).mp hQ
    exact ⟨x, hpt x⟩

theorem connected_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.cycleGraph (2 * k)).Connected := by
  have heq : 2 * k = (2 * k - 1) + 1 := by omega
  rw [heq]
  exact SimpleGraph.connected_cycleGraph_add_one

theorem isBipartite_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.cycleGraph (2 * k)).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin (2 * k) ↦ ⟨v.1 % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro u v huv
  rcases (cycleGraph_adj_iff_evenCycleNext hk u v).mp huv with rfl | rfl
  · intro h
    have hv := congrArg Fin.val h
    change u.1 % 2 = ((u.1 + 1) % (2 * k)) % 2 at hv
    have _ := u.2
    by_cases hlt : u.1 + 1 < 2 * k
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : u.1 + 1 = 2 * k := by omega
      rw [this, Nat.mod_self] at hv; omega
  · intro h
    have hv := congrArg Fin.val h
    change ((v.1 + 1) % (2 * k)) % 2 = v.1 % 2 at hv
    have _ := v.2
    by_cases hlt : v.1 + 1 < 2 * k
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : v.1 + 1 = 2 * k := by omega
      rw [this, Nat.mod_self] at hv; omega

theorem nonBipartiteComponentCount_cycleGraph_even {k : ℕ} (hk : 2 ≤ k) :
    InformationTheory.nonBipartiteComponentCount (SimpleGraph.cycleGraph (2 * k)) = 0 := by
  rw [InformationTheory.nonBipartiteComponentCount_def, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨c, hc⟩ ↦ hc ?_⟩
  obtain ⟨col⟩ := isBipartite_cycleGraph_even hk
  exact ⟨col.comp c.toSimpleGraph_hom⟩

/-- Cardinality of `InformationTheory.graphToricSubset F (SimpleGraph.cycleGraph (2 * k))` over
$\mathbb{F}_q$ ($2 \le k$): $(q - 1)^{2k - 2}$. -/
theorem natCard_graphToricSubset_cycleGraph_even (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (hk : 2 ≤ k) :
    Nat.card ↥(InformationTheory.graphToricSubset F (SimpleGraph.cycleGraph (2 * k))) =
      (Fintype.card F - 1) ^ (2 * k - 2) := by
  have hb₀ : Nat.card (SimpleGraph.cycleGraph (2 * k)).ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr (connected_cycleGraph_even hk)
  rw [InformationTheory.natCard_graphToricSubset_of_nonBipartiteCount_eq_zero _
    (nonempty_edgeSet_cycleGraph_even hk) (nonBipartiteComponentCount_cycleGraph_even hk),
    Fintype.card_fin, hb₀, show 2 * k - 1 - 1 = 2 * k - 2 by omega]

/-- Cardinality of the even-cycle projective toric subset $X \subseteq \mathbb{P}^{2k-1}$ over
$\mathbb{F}_q$ ($2 \le k$): $\lvert X\rvert = (q - 1)^{2k - 2}$. -/
theorem natCard_evenCycleToricSet (F : Type*) [Field F] [Fintype F] (k : ℕ) (hk : 2 ≤ k) :
    Nat.card ↥(evenCycleToricSet F k hk) = (Fintype.card F - 1) ^ (2 * k - 2) := by
  let σ := (evenCycleEdgeEquiv k hk).symm
  let eσ : ((SimpleGraph.cycleGraph (2 * k)).edgeSet → F) ≃ₗ[F] (Fin (2 * k) → F) :=
    LinearEquiv.funCongrLeft F F σ.symm
  let mapP : ℙ F ((SimpleGraph.cycleGraph (2 * k)).edgeSet → F) → ℙ F (Fin (2 * k) → F) :=
    Projectivization.map eσ.toLinearMap eσ.injective
  let mapPInv : ℙ F (Fin (2 * k) → F) → ℙ F ((SimpleGraph.cycleGraph (2 * k)).edgeSet → F) :=
    Projectivization.map eσ.symm.toLinearMap eσ.symm.injective
  have hinj : Function.Injective mapP := fun P Q h ↦ by
    have hinv : ∀ R, mapPInv (mapP R) = R := fun R ↦ by
      induction R using Projectivization.ind with | h v hv =>
      simp [mapP, mapPInv, Projectivization.map_mk]
    simpa [hinv] using congrArg mapPInv h
  rw [evenCycleToricSet_eq_map_graphToricSubset F k hk,
    Nat.card_image_of_injective hinj, natCard_graphToricSubset_cycleGraph_even F hk]

end EvenCycleToricSet

/-! ### 3. Parameterized code of order 1 and dimension `2k` -/

section EvenCycleCode

/-- The parameterized evaluation code of order $1$ over the even cycle $\mathcal{C}_{2k}$ relative
to reference coordinate `i₀ : Fin (2 * k)`. -/
noncomputable def evenCycleCode (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k)
    (i₀ : Fin (2 * k)) : TauCeti.LinearCode F ↥(evenCycleToricSet F k hk) :=
  InformationTheory.projEvalCode F (evenCycleToricSet F k hk) i₀ 1

/-- Definitional formula for `evenCycleCode`. -/
theorem evenCycleCode_def (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k) (i₀ : Fin (2 * k)) :
    evenCycleCode F k hk i₀ = InformationTheory.projEvalCode F (evenCycleToricSet F k hk) i₀ 1 :=
  (rfl)

theorem isMonomialEquivalent_evenCycleCode_ref (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k)
    (i₀ i₁ : Fin (2 * k)) :
    TauCeti.IsMonomialEquivalent (evenCycleCode F k hk i₀) (evenCycleCode F k hk i₁) :=
  InformationTheory.isMonomialEquivalent_projEvalCode_ref 1
    (evenCycleToricSet_subset_affineOpen F k hk i₀)
    (evenCycleToricSet_subset_affineOpen F k hk i₁)

theorem isMonomialEquivalent_evenCycleCode_graphToricSubset (F : Type*) [Field F]
    (k : ℕ) (hk : 2 ≤ k) (i₀ : Fin (2 * k))
    (e₀ : (SimpleGraph.cycleGraph (2 * k)).edgeSet) :
    TauCeti.IsMonomialEquivalent
      (InformationTheory.projEvalCode F
        (InformationTheory.graphToricSubset F (SimpleGraph.cycleGraph (2 * k))) e₀ 1)
      (evenCycleCode F k hk i₀) := by
  have heq := evenCycleToricSet_eq_map_graphToricSubset F k hk
  dsimp only at heq
  rw [evenCycleCode_def, heq]
  exact InformationTheory.isMonomialEquivalent_projEvalCode_relabel
    (InformationTheory.graphToricSubset_subset_projectiveTorus F _)
    (evenCycleEdgeEquiv k hk).symm e₀ i₀ 1

/-- For `2 < |F|` (i.e. $q > 2$),
`InformationTheory.projEvalLinearMap F (evenCycleToricSet F k hk) i₀ 1`
is injective: no nonzero linear form vanishes on the even-cycle toric subset. -/
theorem projEvalLinearMap_evenCycleToricSet_injective (F : Type*) [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) (k : ℕ) (hk : 2 ≤ k) (i₀ : Fin (2 * k)) :
    Function.Injective
      (InformationTheory.projEvalLinearMap F (evenCycleToricSet F k hk) i₀ 1) := by
  classical
  have hunit_gt : 1 < Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  obtain ⟨a, ha1⟩ := Fintype.exists_ne_of_one_lt_card hunit_gt (1 : Fˣ)
  have ha_sub : (a : F) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ ha1 (Units.ext h))
  rw [injective_iff_map_eq_zero]
  intro f hf
  let p : MvPolynomial (Fin (2 * k)) F := f.1
  have hp : p ∈ Submodule.span F
      (Set.range (MvPolynomial.X : Fin (2 * k) → MvPolynomial (Fin (2 * k)) F)) := by
    rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact f.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hp
  obtain ⟨c, hc⟩ := hp
  have heval_zero (x : Fin (2 * k) → Fˣ) :
      ∑ i : Fin (2 * k), c i * ((x i : F) * (x (evenCycleNext hk i) : F)) = 0 := by
    let P := evenCyclePoint F hk x
    have h0 := congrFun hf ⟨P, evenCyclePoint_mem_evenCycleToricSet hk x⟩
    simp only [Pi.zero_apply, InformationTheory.projEvalLinearMap_apply] at h0
    have hne : (fun i ↦ ((x i * x (evenCycleNext hk i) : Fˣ) : F)) ≠ 0 :=
      Function.ne_iff.mpr ⟨⟨0, by omega⟩, (x _ * x _).ne_zero⟩
    have heqP : P = Projectivization.mk F
        (fun i ↦ ((x i * x (evenCycleNext hk i) : Fˣ) : F)) hne := by
      rw [show P = evenCyclePoint F hk x from rfl, evenCyclePoint_def,
        InformationTheory.projectiveTorusOfUnits_def]
    have hmk : InformationTheory.projHomogEval F i₀ 1 f P =
        MvPolynomial.eval (fun i ↦ ((x i * x (evenCycleNext hk i) : Fˣ) : F)) f.1 /
          ((x i₀ * x (evenCycleNext hk i₀) : Fˣ) : F) ^ 1 := by
      rw [heqP, InformationTheory.projHomogEval_mk F i₀ 1 f _ hne
        (x i₀ * x (evenCycleNext hk i₀)).ne_zero]
    rw [hmk, div_eq_zero_iff,
      or_iff_left (pow_ne_zero 1 (x i₀ * x (evenCycleNext hk i₀)).ne_zero),
      show f.1 = p from rfl, ← hc] at h0
    simpa [smul_eq_mul, mul_comm, Units.val_mul] using h0
  have hc_zero (r : Fin (2 * k)) : c r = 0 := by
    let r' := evenCycleNext hk r
    have hrr' : r ≠ r' := (evenCycleNext_ne_self hk r).symm
    let x1 : Fin (2 * k) → Fˣ := fun _ ↦ 1
    let x2 : Fin (2 * k) → Fˣ := fun i ↦ if i = r then a else 1
    let x3 : Fin (2 * k) → Fˣ := fun i ↦ if i = r' then a else 1
    let x4 : Fin (2 * k) → Fˣ := fun i ↦ if i = r ∨ i = r' then a else 1
    have hsum :
        (∑ i, c i * ((x4 i : F) * (x4 (evenCycleNext hk i) : F))) -
        (∑ i, c i * ((x3 i : F) * (x3 (evenCycleNext hk i) : F))) -
        (∑ i, c i * ((x2 i : F) * (x2 (evenCycleNext hk i) : F))) +
        (∑ i, c i * ((x1 i : F) * (x1 (evenCycleNext hk i) : F))) = 0 := by
      rw [heval_zero x4, heval_zero x3, heval_zero x2, heval_zero x1]
      ring
    have hterm (i : Fin (2 * k)) :
        c i * ((x4 i : F) * (x4 (evenCycleNext hk i) : F)) -
        c i * ((x3 i : F) * (x3 (evenCycleNext hk i) : F)) -
        c i * ((x2 i : F) * (x2 (evenCycleNext hk i) : F)) +
        c i * ((x1 i : F) * (x1 (evenCycleNext hk i) : F)) =
          if i = r then c r * ((a : F) - 1) ^ 2 else 0 := by
      by_cases hi : i = r
      · subst hi
        have h1 : evenCycleNext hk i ≠ i := evenCycleNext_ne_self hk i
        simp [x1, x2, x3, x4, r', h1, h1.symm]
        ring
      · simp only [hi, ↓reduceIte]
        have hnext_r' : evenCycleNext hk i ≠ r' := fun h ↦ hi (evenCycleNext_injective hk h)
        by_cases h1 : i = r'
        · subst h1
          have h2 : evenCycleNext hk r' ≠ r := by
            intro h
            have hprev : evenCyclePrev hk r' = r := evenCyclePrev_next hk r
            exact evenCycleNext_ne_prev hk r' (h.trans hprev.symm)
          simp [x1, x2, x3, x4, hrr'.symm, h2, hnext_r']
        · by_cases h2 : evenCycleNext hk i = r
          · simp [x1, x2, x3, x4, hi, h1, h2, hrr']
          · simp [x1, x2, x3, x4, hi, h1, h2, hnext_r']
    have hcomb :
        ∑ i : Fin (2 * k),
          (c i * ((x4 i : F) * (x4 (evenCycleNext hk i) : F)) -
           c i * ((x3 i : F) * (x3 (evenCycleNext hk i) : F)) -
           c i * ((x2 i : F) * (x2 (evenCycleNext hk i) : F)) +
           c i * ((x1 i : F) * (x1 (evenCycleNext hk i) : F))) =
          c r * ((a : F) - 1) ^ 2 := by
      simp [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum] at hcomb
    have hmul : c r * ((a : F) - 1) ^ 2 = 0 := hcomb.symm
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 ha_sub)
  apply Subtype.ext
  change p = 0
  rw [← hc]
  simp [hc_zero]

/-- For $q > 2$, no nonzero degree-$1$ homogeneous polynomial belongs to the vanishing ideal of
`evenCycleToricSet F k hk`. -/
theorem projectiveVanishingIdeal_evenCycleToricSet_inf_degree_one (F : Type*) [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) (k : ℕ) (hk : 2 ≤ k) :
    (InformationTheory.projectiveVanishingIdeal F (evenCycleToricSet F k hk)).restrictScalars F ⊓
      MvPolynomial.homogeneousSubmodule (Fin (2 * k)) F 1 = ⊥ := by
  rw [eq_bot_iff]
  intro f ⟨hfI, hf1⟩
  have hker : (⟨f, hf1⟩ : MvPolynomial.homogeneousSubmodule (Fin (2 * k)) F 1) ∈
      LinearMap.ker
        (InformationTheory.projEvalLinearMap F (evenCycleToricSet F k hk) ⟨0, by omega⟩ 1) :=
    (InformationTheory.mem_ker_projEvalLinearMap_iff
      (evenCycleToricSet_subset_affineOpen F k hk ⟨0, by omega⟩) ⟨f, hf1⟩).mpr hfI
  rw [LinearMap.ker_eq_bot.mpr
    (projEvalLinearMap_evenCycleToricSet_injective F hq k hk ⟨0, by omega⟩)] at hker
  exact congrArg Subtype.val hker

/-- Dimension of the parameterized code `evenCycleCode F k hk i₀` over $\mathbb{F}_q$ when
$q > 2$: $\dim_{\mathbb{F}} C = 2k$. -/
theorem finrank_evenCycleCode (F : Type*) [Field F] [Fintype F] (hq : 2 < Fintype.card F)
    (k : ℕ) (hk : 2 ≤ k) (i₀ : Fin (2 * k)) :
    Module.finrank F (evenCycleCode F k hk i₀) = 2 * k := by
  have hinj := projEvalLinearMap_evenCycleToricSet_injective F hq k hk i₀
  rw [evenCycleCode_def, InformationTheory.projEvalCode_def,
    (LinearEquiv.ofInjective _ hinj).finrank_eq.symm]
  have hlin : LinearIndependent F (fun i : Fin (2 * k) ↦
      (MvPolynomial.X i : MvPolynomial (Fin (2 * k)) F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (MvPolynomial.eval (Pi.single i (1 : F))) hg
    simp only [map_sum, map_zero, MvPolynomial.smul_eval, MvPolynomial.eval_X] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, finrank_span_eq_card hlin, Fintype.card_fin]

/-- Dimension of the degree-`1` projective evaluation code on
`InformationTheory.graphToricSubset F (SimpleGraph.cycleGraph (2 * k))` over $\mathbb{F}_q$
when $q > 2$: $\dim_{\mathbb{F}} C = 2k$. -/
theorem finrank_graphToricSubset_cycleGraph_even_code (F : Type*) [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) (k : ℕ) (hk : 2 ≤ k)
    (e₀ : (SimpleGraph.cycleGraph (2 * k)).edgeSet) :
    Module.finrank F
      (InformationTheory.projEvalCode F
        (InformationTheory.graphToricSubset F (SimpleGraph.cycleGraph (2 * k))) e₀ 1) =
      2 * k := by
  rw [(isMonomialEquivalent_evenCycleCode_graphToricSubset F k hk ⟨0, by omega⟩ e₀).finrank_eq]
  exact finrank_evenCycleCode F hq k hk ⟨0, by omega⟩

end EvenCycleCode

/-! ### 4. Affine torus zero count and projective zero correspondence -/

section TorusZeroCount

/-- The number of common zeros in `(Fˣ) ^ n` of a list of polynomials `fs`. -/
noncomputable def torusZeroCount (F : Type*) [Field F] {n : ℕ}
    (fs : List (MvPolynomial (Fin n) F)) : ℕ := by
  classical
  exact Nat.card {x : Fin n → Fˣ // ∀ f ∈ fs, MvPolynomial.eval (fun i ↦ (x i : F)) f = 0}

/-- Definitional formula for `torusZeroCount`. -/
theorem torusZeroCount_def (F : Type*) [Field F] {n : ℕ}
    (fs : List (MvPolynomial (Fin n) F)) :
    torusZeroCount F fs =
      Nat.card {x : Fin n → Fˣ // ∀ f ∈ fs, MvPolynomial.eval (fun i ↦ (x i : F)) f = 0} := by
  classical
  rfl

theorem torusZeroCount_singleton (F : Type*) [Field F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) :
    torusZeroCount F [f] =
      Nat.card {x : Fin n → Fˣ // MvPolynomial.eval (fun i ↦ (x i : F)) f = 0} := by
  rw [torusZeroCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by simp)

theorem torusZeroCount_pair (F : Type*) [Field F] {n : ℕ}
    (f g : MvPolynomial (Fin n) F) :
    torusZeroCount F [f, g] =
      Nat.card {x : Fin n → Fˣ //
        MvPolynomial.eval (fun i ↦ (x i : F)) f = 0 ∧
        MvPolynomial.eval (fun i ↦ (x i : F)) g = 0} := by
  rw [torusZeroCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by simp)

/-- The `F`-algebra endomorphism substituting `x_i * x_{i+1}` for each edge variable `t_i`. -/
noncomputable def evenCyclePullback (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k) :
    MvPolynomial (Fin (2 * k)) F →ₐ[F] MvPolynomial (Fin (2 * k)) F :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.X i * MvPolynomial.X (evenCycleNext hk i)

/-- Definitional formula for `evenCyclePullback`. -/
theorem evenCyclePullback_def (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k) :
    evenCyclePullback F k hk =
      MvPolynomial.aeval fun i ↦ MvPolynomial.X i * MvPolynomial.X (evenCycleNext hk i) :=
  (rfl)

@[simp]
theorem evenCyclePullback_X (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k) (i : Fin (2 * k)) :
    evenCyclePullback F k hk (MvPolynomial.X i) =
      MvPolynomial.X i * MvPolynomial.X (evenCycleNext hk i) :=
  MvPolynomial.aeval_X _ i

@[simp]
theorem eval_evenCyclePullback (F : Type*) [Field F] {k : ℕ} (hk : 2 ≤ k)
    (P : MvPolynomial (Fin (2 * k)) F) (x : Fin (2 * k) → F) :
    MvPolynomial.eval x (evenCyclePullback F k hk P) =
      MvPolynomial.eval (fun i ↦ x i * x (evenCycleNext hk i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private noncomputable def evenCycleKernelEquiv {F : Type*} [Field F] {k : ℕ} (hk : 2 ≤ k) :
    {u : Fin (2 * k) → Fˣ // ∃ c : Fˣ, ∀ i : Fin (2 * k), u i * u (evenCycleNext hk i) = c} ≃
      Fˣ × Fˣ where
  toFun u := ⟨u.1 ⟨0, by omega⟩, u.2.choose⟩
  invFun p :=
    ⟨fun i ↦ if i.1 % 2 = 0 then p.1 else p.2 * p.1⁻¹, p.2, fun i ↦ by
      have hi := i.2
      change (if i.1 % 2 = 0 then p.1 else p.2 * p.1⁻¹) *
        (if ((i.1 + 1) % (2 * k)) % 2 = 0 then p.1 else p.2 * p.1⁻¹) = p.2
      by_cases hlt : i.1 + 1 < 2 * k
      · rw [Nat.mod_eq_of_lt hlt]
        by_cases h0 : i.1 % 2 = 0
        · simp [h0, show (i.1 + 1) % 2 ≠ 0 by omega]
        · simp [h0, show (i.1 + 1) % 2 = 0 by omega]
      · have hi_eq : i.1 = 2 * k - 1 := by omega
        have h0 : i.1 % 2 ≠ 0 := by omega
        have h1 : ((i.1 + 1) % (2 * k)) % 2 = 0 := by
          rw [hi_eq, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self, Nat.zero_mod]
        simp [h0, h1]⟩
  left_inv u := Subtype.ext <| funext fun i ↦ by
    have hc : ∀ j : Fin (2 * k), u.1 j * u.1 (evenCycleNext hk j) = u.2.choose :=
      u.2.choose_spec
    have hind : ∀ n : ℕ, (hn : n < 2 * k) →
        u.1 ⟨n, hn⟩ =
          if n % 2 = 0 then u.1 ⟨0, by omega⟩ else u.2.choose * (u.1 ⟨0, by omega⟩)⁻¹ := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : m < 2 * k := by omega
        have hstep := hc ⟨m, hm'⟩
        have hnext : evenCycleNext hk ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
          apply Fin.ext
          exact Nat.mod_eq_of_lt hm
        rw [hnext] at hstep
        have hm_eq := ih hm'
        by_cases hm2 : m % 2 = 0
        · have hs2 : (m + 1) % 2 ≠ 0 := by omega
          simp only [hm2, ↓reduceIte] at hm_eq
          simp only [hs2, ↓reduceIte]
          rw [hm_eq] at hstep
          exact eq_mul_inv_of_mul_eq (by rw [mul_comm]; exact hstep)
        · have hs2 : (m + 1) % 2 = 0 := by omega
          simp only [hm2, ↓reduceIte] at hm_eq
          simp only [hs2, ↓reduceIte]
          rw [hm_eq, mul_assoc] at hstep
          have h1 : (u.1 ⟨0, by omega⟩)⁻¹ * u.1 ⟨m + 1, hm⟩ = 1 :=
            mul_left_cancel (a := u.2.choose) (hstep.trans (mul_one _).symm)
          exact (eq_of_inv_mul_eq_one h1).symm
    exact (hind i.1 i.2).symm
  right_inv p := Prod.ext (by simp) (by
    let u : Fin (2 * k) → Fˣ := fun i ↦ if i.1 % 2 = 0 then p.1 else p.2 * p.1⁻¹
    have hu : ∀ i, u i * u (evenCycleNext hk i) = p.2 := fun i ↦ by
      have hi := i.2
      change (if i.1 % 2 = 0 then p.1 else p.2 * p.1⁻¹) *
        (if ((i.1 + 1) % (2 * k)) % 2 = 0 then p.1 else p.2 * p.1⁻¹) = p.2
      by_cases hlt : i.1 + 1 < 2 * k
      · rw [Nat.mod_eq_of_lt hlt]
        by_cases h0 : i.1 % 2 = 0
        · simp [h0, show (i.1 + 1) % 2 ≠ 0 by omega]
        · simp [h0, show (i.1 + 1) % 2 = 0 by omega]
      · have hi_eq : i.1 = 2 * k - 1 := by omega
        have h0 : i.1 % 2 ≠ 0 := by omega
        have h1 : ((i.1 + 1) % (2 * k)) % 2 = 0 := by
          rw [hi_eq, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self, Nat.zero_mod]
        simp [h0, h1]
    have hc :=
      (⟨p.2, hu⟩ : ∃ c : Fˣ, ∀ i, u i * u (evenCycleNext hk i) = c).choose_spec ⟨0, by omega⟩
    exact (hu ⟨0, by omega⟩).symm.trans hc |>.symm)

/-- For any homogeneous polynomial $F \in \mathbb{F}_q[t_1, \dots, t_{2k}]$, the number of zeros
of $F$ on $X$ satisfies $\lvert Z(F) \cap X\rvert \cdot (q - 1)^2 = \mathbf{z}(f)$. -/
theorem card_zeroSet_evenCycleToricSet (Fq : Type*) [Field Fq] [Fintype Fq]
    {k : ℕ} (hk : 2 ≤ k) {d : ℕ} {F : MvPolynomial (Fin (2 * k)) Fq} (hF : F.IsHomogeneous d) :
    Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} *
        (Fintype.card Fq - 1) ^ 2 =
      torusZeroCount Fq [evenCyclePullback Fq k hk F] := by
  classical
  have hvan_iff (x : Fin (2 * k) → Fqˣ) :
      MvPolynomial.eval (evenCyclePoint Fq hk x).rep F = 0 ↔
        MvPolynomial.eval (fun i ↦ (x i : Fq)) (evenCyclePullback Fq k hk F) = 0 := by
    rw [eval_evenCyclePullback]
    have hne : (fun i ↦ ((x i * x (evenCycleNext hk i) : Fqˣ) : Fq)) ≠ 0 :=
      Function.ne_iff.mpr ⟨⟨0, by omega⟩, (x _ * x _).ne_zero⟩
    obtain ⟨μ, hμ⟩ := Projectivization.exists_smul_eq_mk_rep Fq _ hne
    have heqP : evenCyclePoint Fq hk x = Projectivization.mk Fq _ hne := by
      rw [evenCyclePoint_def, InformationTheory.projectiveTorusOfUnits_def]
    have hrep : (evenCyclePoint Fq hk x).rep =
        (μ : Fq) • fun i ↦ (x i : Fq) * (x (evenCycleNext hk i) : Fq) := by
      rw [← heqP] at hμ
      simpa [Units.smul_def, Units.val_mul] using hμ.symm
    rw [hrep, hF.eval_smul, mul_eq_zero, or_iff_right (pow_ne_zero d μ.ne_zero)]
  let φ : {x : Fin (2 * k) → Fqˣ //
      MvPolynomial.eval (fun i ↦ (x i : Fq)) (evenCyclePullback Fq k hk F) = 0} →
      {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} :=
    fun x ↦ ⟨⟨evenCyclePoint Fq hk x.1, evenCyclePoint_mem_evenCycleToricSet hk x.1⟩,
      (hvan_iff x.1).mpr x.2⟩
  have hmul_pt : ∀ (u : Fin (2 * k) → Fqˣ) (c : Fqˣ)
      (hc : ∀ i, u i * u (evenCycleNext hk i) = c) (x₀ : Fin (2 * k) → Fqˣ),
      evenCyclePoint Fq hk (fun i ↦ u i * x₀ i) = evenCyclePoint Fq hk x₀ := by
    intro u c hc x₀
    rw [evenCyclePoint_eq_iff]
    refine ⟨c, fun i ↦ ?_⟩
    rw [mul_mul_mul_comm, hc i]
  have hker_of_eq : ∀ {x x₀ : Fin (2 * k) → Fqˣ},
      evenCyclePoint Fq hk x = evenCyclePoint Fq hk x₀ →
      ∃ c : Fqˣ, ∀ i, (x i * (x₀ i)⁻¹) *
        (x (evenCycleNext hk i) * (x₀ (evenCycleNext hk i))⁻¹) = c := by
    intro x x₀ h
    obtain ⟨c, hc⟩ := (evenCyclePoint_eq_iff Fq hk x x₀).mp h
    refine ⟨c, fun i ↦ ?_⟩
    rw [mul_mul_mul_comm, ← mul_inv, hc i, mul_inv_cancel_right]
  let toF :
      {x : Fin (2 * k) → Fqˣ //
        MvPolynomial.eval (fun i ↦ (x i : Fq)) (evenCyclePullback Fq k hk F) = 0} →
      {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} × (Fqˣ × Fqˣ) :=
    fun x ↦
      let P := φ x
      ⟨P, evenCycleKernelEquiv hk ⟨fun i ↦ x.1 i * (P.1.2.choose i)⁻¹,
        hker_of_eq P.1.2.choose_spec⟩⟩
  let invF :
      {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} × (Fqˣ × Fqˣ) →
      {x : Fin (2 * k) → Fqˣ //
        MvPolynomial.eval (fun i ↦ (x i : Fq)) (evenCyclePullback Fq k hk F) = 0} :=
    fun ⟨P, ab⟩ ↦
      let x₀ := P.1.2.choose
      let u := (evenCycleKernelEquiv hk).symm ab
      ⟨fun i ↦ u.1 i * x₀ i, (hvan_iff _).mp <| by
        have hpt : evenCyclePoint Fq hk (fun i ↦ u.1 i * x₀ i) = P.1.1 :=
          (hmul_pt u.1 u.2.choose u.2.choose_spec x₀).trans P.1.2.choose_spec.symm
        simpa [hpt] using P.2⟩
  let e :
      {x : Fin (2 * k) → Fqˣ //
        MvPolynomial.eval (fun i ↦ (x i : Fq)) (evenCyclePullback Fq k hk F) = 0} ≃
      {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} × (Fqˣ × Fqˣ) :=
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only [toF, invF]
        rw [Equiv.symm_apply_apply, inv_mul_cancel_right]
      right_inv := fun ⟨P, ab⟩ ↦ by
        let x₀ := P.1.2.choose
        let u := (evenCycleKernelEquiv hk).symm ab
        have hpt : evenCyclePoint Fq hk (fun i ↦ u.1 i * x₀ i) = P.1.1 :=
          (hmul_pt u.1 u.2.choose u.2.choose_spec x₀).trans P.1.2.choose_spec.symm
        have hP : φ (invF ⟨P, ab⟩) = P := Subtype.ext (Subtype.ext hpt)
        have hx₀_eq : (φ (invF ⟨P, ab⟩)).1.2.choose = x₀ :=
          congrArg (fun R : ↥(evenCycleToricSet Fq k hk) ↦ R.2.choose) (congrArg Subtype.val hP)
        have hu_eq :
            (⟨fun i ↦ (invF ⟨P, ab⟩).1 i * ((φ (invF ⟨P, ab⟩)).1.2.choose i)⁻¹,
              hker_of_eq (φ (invF ⟨P, ab⟩)).1.2.choose_spec⟩ :
              {v : Fin (2 * k) → Fqˣ //
                ∃ c : Fqˣ, ∀ i, v i * v (evenCycleNext hk i) = c}) = u := by
          apply Subtype.ext
          funext i
          change (u.1 i * x₀ i) * ((φ (invF ⟨P, ab⟩)).1.2.choose i)⁻¹ = u.1 i
          rw [hx₀_eq, mul_inv_cancel_right]
        change (φ (invF ⟨P, ab⟩), evenCycleKernelEquiv hk
          ⟨fun i ↦ (invF ⟨P, ab⟩).1 i * ((φ (invF ⟨P, ab⟩)).1.2.choose i)⁻¹,
            hker_of_eq (φ (invF ⟨P, ab⟩)).1.2.choose_spec⟩) = (P, ab)
        refine Prod.ext hP ?_
        rw [hu_eq]
        exact (evenCycleKernelEquiv hk).apply_symm_apply ab }
  rw [torusZeroCount_singleton, Nat.card_congr e, Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Fqˣ), Fintype.card_units, sq]

/-- Division form of the projective-to-torus zero-count identity:
$\lvert Z(F) \cap X\rvert = \mathbf{z}(f) / (q - 1)^2$. -/
theorem card_zeroSet_evenCycleToricSet_eq_div (Fq : Type*) [Field Fq] [Fintype Fq]
    {k : ℕ} (hk : 2 ≤ k) {d : ℕ} {F : MvPolynomial (Fin (2 * k)) Fq} (hF : F.IsHomogeneous d) :
    Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep F = 0} =
      torusZeroCount Fq [evenCyclePullback Fq k hk F] / (Fintype.card Fq - 1) ^ 2 := by
  have hpos : 0 < (Fintype.card Fq - 1) ^ 2 :=
    pow_pos (Nat.sub_pos_of_lt Fintype.one_lt_card) 2
  rw [← card_zeroSet_evenCycleToricSet Fq hk hF, Nat.mul_div_cancel _ hpos]

/-- Complement identity relating the Hamming weight of an evaluated linear form on
`evenCycleToricSet` to its zero count: $\mathrm{wt}(\mathrm{ev}_1(f)) + \lvert Z(f) \cap X\rvert
= (q - 1)^{2k - 2}$. -/
theorem hammingNorm_projEvalLinearMap_evenCycleToricSet (Fq : Type*) [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {k : ℕ} (hk : 2 ≤ k) [Fintype ↥(evenCycleToricSet Fq k hk)]
    (i₀ : Fin (2 * k)) (f : MvPolynomial.homogeneousSubmodule (Fin (2 * k)) Fq 1) :
    hammingNorm (InformationTheory.projEvalLinearMap Fq (evenCycleToricSet Fq k hk) i₀ 1 f) +
        Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep f.1 = 0} =
      (Fintype.card Fq - 1) ^ (2 * k - 2) := by
  classical
  let s : Finset ↥(evenCycleToricSet Fq k hk) := Finset.univ
  have hsplit := Finset.card_filter_add_card_filter_not (s := s)
    (fun P : ↥(evenCycleToricSet Fq k hk) ↦
      InformationTheory.projEvalLinearMap Fq (evenCycleToricSet Fq k hk) i₀ 1 f P ≠ 0)
  have hnz : (s.filter fun P : ↥(evenCycleToricSet Fq k hk) ↦
      InformationTheory.projEvalLinearMap Fq (evenCycleToricSet Fq k hk) i₀ 1 f P ≠ 0).card =
      hammingNorm (InformationTheory.projEvalLinearMap Fq (evenCycleToricSet Fq k hk) i₀ 1 f) := rfl
  have hz : (s.filter fun P : ↥(evenCycleToricSet Fq k hk) ↦
      ¬ (InformationTheory.projEvalLinearMap Fq (evenCycleToricSet Fq k hk) i₀ 1 f P ≠ 0)).card =
      Nat.card {P : ↥(evenCycleToricSet Fq k hk) // MvPolynomial.eval P.1.rep f.1 = 0} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, s,
      InformationTheory.projEvalLinearMap_apply]
    exact InformationTheory.projHomogEval_eq_zero_iff Fq i₀ 1 f
      (evenCycleToricSet_subset_affineOpen Fq k hk i₀ P.2)
  rw [hz, hnz, Finset.card_univ, ← Nat.card_eq_fintype_card,
    natCard_evenCycleToricSet Fq k hk] at hsplit
  exact hsplit

end TorusZeroCount

end Papers.arxiv_2403_05445
