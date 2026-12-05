module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali K. Srinivasan, "Eigenbasis for a
   weighted adjacency matrix associated with the projective geometry $B_q(n)$",
   arXiv:2407.17796, https://arxiv.org/abs/2407.17796. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17796.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hyperplane Decomposition and Unipotent Group Action on $B_q(n + 1)$

Formalizes the first half of Section 2 of Srinivasan (`arXiv:2407.17796v1`), decomposing
$\mathbb{C}[B_q(n + 1)]$ into $\mathbb{C}[B_q(n)] \oplus \mathbb{C}[B_q^\partial(n + 1)]$,
establishing the structural properties of the lifting map $\widehat{Z}$ and equivalence classes
$[X]$ in $B_q^\partial(n + 1)$, analyzing the action of the unipotent subgroup
$H(n + 1, \mathbb{F}_q) \le GL_{n+1}(\mathbb{F}_q)$, and proving that $\theta_n$ maps
$\mathbb{C}[B_q(n)]$ isomorphically onto the trivial isotypical component $W(0)$.

## Main declarations

- `embedHyperplane`, `hyperplaneSubmodule`, `embedSubspace`: canonical embedding
  $\mathbb{F}_q^n \hookrightarrow \mathbb{F}_q^{n+1}$ and $B_q(n) \hookrightarrow B_q(n + 1)$.
- `PartialSubspace`, `PartialSubspaceLevel`: partial subspaces $B_q^\partial(n + 1)$ not
  contained in the hyperplane $\mathbb{F}_q^n$.
- `embedVecSubmodule`, `partialVecSubmodule`, `isCompl_embedVecSubmodule_partialVecSubmodule`:
  direct sum decomposition $\mathbb{C}[B_q(n + 1)] = \mathbb{C}[B_q(n)] \oplus
  \mathbb{C}[B_q^\partial(n + 1)]$.
- `liftHat`, `liftHatPartial`, `intersectHyperplane`, `partialEquivClass`,
  `finrank_intersectHyperplane`, `embedSubspace_le_iff_liftHat_le`, `partial_cover_iff`,
  `card_partialEquivClass`: covering relations and equivalence classes in $B_q^\partial(n + 1)$.
- `unipotentMatrix`, `unipotentGL`, `UnipotentGroup`, `unipotentIso`,
  `orbit_partialSubspace_eq_equivClass`, `biregular_cover_partialEquivClass`, `partialStab_mono`:
  unipotent subgroup $H(n + 1, \mathbb{F}_q) \cong \mathbb{F}_q^n$, orbits $[X]$, $(q, 1)$-biregular
  covering graphs, and stabilizer monotonicity.
- `unipotentVecOp`, `isotypicSubmodule`, `isotypicLevelSubmodule`, `thetaOp`, `range_thetaOp`,
  `partialProjOp`: permutation representation of $H(n + 1, \mathbb{F}_q)$, isotypical components
  $W(\chi)$ and $W(\chi, k)$, and isomorphism $\theta_n : \mathbb{C}[B_q(n)] \simeq W(0)$.

## Source correspondence

Source: `main.tex` (`arXiv:2407.17796v1`), Section 2 (lines 523–667):
- Eq.: `isCompl_embedVecSubmodule_partialVecSubmodule`.
- Lemma 2.2: `finrank_intersectHyperplane`, `embedSubspace_le_iff_liftHat_le`,
  `partial_cover_iff`, `card_partialEquivClass`.
- Lemma 2.3: `orbit_partialSubspace_eq_equivClass`,
  `biregular_cover_partialEquivClass`, `partialStab_mono`.
- Eq.: `range_thetaOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17796

open scoped BigOperators Papers.arxiv_2407_17796

private lemma exists_mem_not_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {X Y : Submodule F V} (h : ¬ (X ≤ Y)) : ∃ v ∈ X, v ∉ Y := by
  obtain ⟨v, hv⟩ := not_forall.mp h
  obtain ⟨hvX, hvY⟩ := not_imp.mp hv
  exact ⟨v, hvX, hvY⟩

section HyperplaneAndPartial

/-- Linear embedding $\mathbb{F}_q^n \hookrightarrow \mathbb{F}_q^{n+1}$ with last coord $0$. -/
def embedHyperplane (F : Type*) [Field F] (n : ℕ) : (Fin n → F) →ₗ[F] (Fin (n + 1) → F) where
  toFun v := Fin.snoc v 0
  map_add' _ _ := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  map_smul' _ _ := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp

@[simp, grind =] lemma embedHyperplane_apply (F : Type*) [Field F] (n : ℕ) (v : Fin n → F) :
    embedHyperplane F n v = Fin.snoc v 0 := rfl

lemma injective_embedHyperplane (F : Type*) [Field F] (n : ℕ) :
    Function.Injective (embedHyperplane F n) :=
  fun _ _ h ↦ funext fun i ↦ by simpa using congr_fun h i.castSucc

/-- The coordinate hyperplane $\mathbb{F}_q^n \le \mathbb{F}_q^{n+1}$ with last coordinate $0$. -/
def hyperplaneSubmodule (F : Type*) [Field F] (n : ℕ) : Submodule F (Fin (n + 1) → F) :=
  LinearMap.range (embedHyperplane F n)

lemma mem_hyperplaneSubmodule_iff {F : Type*} [Field F] {n : ℕ} {x : Fin (n + 1) → F} :
    x ∈ hyperplaneSubmodule F n ↔ x (Fin.last n) = 0 :=
  ⟨by rintro ⟨v, rfl⟩; simp,
   fun hx ↦ ⟨fun i ↦ x i.castSucc, by ext i; refine Fin.lastCases ?_ ?_ i <;> simp [hx]⟩⟩

/-- Image of a subspace $Z \in B_q(n)$ inside $B_q(n + 1)$ via `embedHyperplane`. -/
def embedSubspace {F : Type*} [Field F] (n : ℕ) (Z : Submodule F (Fin n → F)) :
    Submodule F (Fin (n + 1) → F) := Z.map (embedHyperplane F n)

lemma embedSubspace_le_hyperplaneSubmodule {F : Type*} [Field F] {n : ℕ}
    (Z : Submodule F (Fin n → F)) : embedSubspace n Z ≤ hyperplaneSubmodule F n := by
  rintro _ ⟨v, _, rfl⟩
  exact ⟨v, rfl⟩

lemma finrank_embedSubspace {F : Type*} [Field F] {n : ℕ} (Z : Submodule F (Fin n → F)) :
    Module.finrank F (embedSubspace n Z) = Module.finrank F Z :=
  (Submodule.equivMapOfInjective (embedHyperplane F n)
    (injective_embedHyperplane F n) Z).finrank_eq.symm

lemma embedSubspace_injective (F : Type*) [Field F] (n : ℕ) :
    Function.Injective (embedSubspace (F := F) n) :=
  Submodule.map_injective_of_injective (injective_embedHyperplane F n)

/-- Partial subspaces $B_q^\partial(n + 1)$ not contained in the hyperplane $\mathbb{F}_q^n$. -/
abbrev PartialSubspace (F : Type*) [Field F] (n : ℕ) : Type _ :=
  {X : Submodule F (Fin (n + 1) → F) // ¬ (X ≤ hyperplaneSubmodule F n)}

/-- The $k$-dimensional slice $B_q^\partial(n + 1, k)$ of $B_q^\partial(n + 1)$. -/
abbrev PartialSubspaceLevel (F : Type*) [Field F] (n k : ℕ) : Type _ :=
  {X : PartialSubspace F n // Module.finrank F X.1 = k}

/-- Subspace $\mathbb{C}[B_q(n)] \le \mathbb{C}[B_q(n + 1)]$ supported inside $\mathbb{F}_q^n$. -/
def embedVecSubmodule (F : Type*) [Field F] (n : ℕ) :
    Submodule ℂ (Submodule F (Fin (n + 1) → F) → ℂ) where
  carrier := {v | ∀ X, ¬ (X ≤ hyperplaneSubmodule F n) → v X = 0}
  zero_mem' _ _ := rfl
  add_mem' hu hv X hX := by simp [hu X hX, hv X hX]
  smul_mem' _ _ hv X hX := by simp [hv X hX]

/-- Subspace $\mathbb{C}[B_q^\partial(n + 1)] \le \mathbb{C}[B_q(n + 1)]$. -/
def partialVecSubmodule (F : Type*) [Field F] (n : ℕ) :
    Submodule ℂ (Submodule F (Fin (n + 1) → F) → ℂ) where
  carrier := {v | ∀ X, X ≤ hyperplaneSubmodule F n → v X = 0}
  zero_mem' _ _ := rfl
  add_mem' hu hv X hX := by simp [hu X hX, hv X hX]
  smul_mem' _ _ hv X hX := by simp [hv X hX]

/-- Direct sum decomposition $\mathbb{C}[B_q(n + 1)] = \mathbb{C}[B_q(n)] \oplus
\mathbb{C}[B_q^\partial(n + 1)]$. -/
theorem isCompl_embedVecSubmodule_partialVecSubmodule (F : Type*) [Field F] (n : ℕ) :
    IsCompl (embedVecSubmodule F n) (partialVecSubmodule F n) := by
  classical
  refine ⟨Submodule.disjoint_def.mpr fun v h1 h2 ↦ funext fun X ↦
    if hX : X ≤ hyperplaneSubmodule F n then h2 X hX else h1 X hX,
    codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ Submodule.mem_sup.mpr
      ⟨fun X ↦ if X ≤ hyperplaneSubmodule F n then v X else 0, fun X hX ↦ by simp [hX],
       fun X ↦ if X ≤ hyperplaneSubmodule F n then 0 else v X, fun X hX ↦ by simp [hX],
       funext fun X ↦ by dsimp; split_ifs <;> simp⟩)⟩

end HyperplaneAndPartial

lemma finrank_partial_pos {F : Type*} [Field F] {n : ℕ}
    {X : Submodule F (Fin (n + 1) → F)} (hX : ¬ (X ≤ hyperplaneSubmodule F n)) :
    1 ≤ Module.finrank F X := by
  obtain ⟨v, hvX, hvH⟩ := exists_mem_not_mem hX
  have h1 := Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvX))
  rwa [finrank_span_singleton fun h0 ↦ hvH (by rw [h0]; exact zero_mem _)] at h1

section EquivAndLift

variable (F : Type*) [Field F]

/-- Lift $\widehat{Z} = Z \oplus \mathbb{F}_q e_{n+1} \in B_q^\partial(n + 1)$ of $Z \in B_q(n)$. -/
def liftHat (n : ℕ) (Z : Submodule F (Fin n → F)) : Submodule F (Fin (n + 1) → F) :=
  embedSubspace n Z ⊔ Submodule.span F {Pi.single (Fin.last n) 1}

lemma liftHat_not_le_hyperplane (n : ℕ) (Z : Submodule F (Fin n → F)) :
    ¬ (liftHat F n Z ≤ hyperplaneSubmodule F n) := fun hle ↦ (one_ne_zero (α := F)) <| by
  simpa [mem_hyperplaneSubmodule_iff] using
    hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

/-- The subspace $\widehat{Z}$ viewed as an element of $B_q^\partial(n + 1)$. -/
def liftHatPartial (n : ℕ) (Z : Submodule F (Fin n → F)) : PartialSubspace F n :=
  ⟨liftHat F n Z, liftHat_not_le_hyperplane F n Z⟩

lemma liftHatPartial_def (n : ℕ) (Z : Submodule F (Fin n → F)) :
    liftHatPartial F n Z = ⟨liftHat F n Z, liftHat_not_le_hyperplane F n Z⟩ := rfl

@[simp] lemma liftHatPartial_coe (n : ℕ) (Z : Submodule F (Fin n → F)) :
    (liftHatPartial F n Z).1 = liftHat F n Z := rfl

/-- Intersection $X \cap \mathbb{F}_q^n$ pulled back to a subspace of $\mathbb{F}_q^n$. -/
def intersectHyperplane (n : ℕ) (X : Submodule F (Fin (n + 1) → F)) :
    Submodule F (Fin n → F) := X.comap (embedHyperplane F n)

lemma embedSubspace_intersectHyperplane {n : ℕ} (X : Submodule F (Fin (n + 1) → F)) :
    embedSubspace n (intersectHyperplane F n X) = X ⊓ hyperplaneSubmodule F n := by
  rw [embedSubspace, intersectHyperplane, Submodule.map_comap_eq, inf_comm]; rfl

lemma embedSubspace_intersectHyperplane_of_le {n : ℕ} {X : Submodule F (Fin (n + 1) → F)}
    (hX : X ≤ hyperplaneSubmodule F n) : embedSubspace n (intersectHyperplane F n X) = X := by
  rw [embedSubspace_intersectHyperplane, inf_of_le_left hX]

lemma span_last_disjoint_hyperplane (n : ℕ) :
    Disjoint (hyperplaneSubmodule F n) (Submodule.span F {Pi.single (Fin.last n) (1 : F)}) := by
  rw [Submodule.disjoint_def]
  rintro x hx1 hx2
  rcases Submodule.mem_span_singleton.mp hx2 with ⟨c, rfl⟩
  rw [mem_hyperplaneSubmodule_iff] at hx1
  simp at hx1
  simp [hx1]

@[simp] lemma intersectHyperplane_liftHat (n : ℕ) (Z : Submodule F (Fin n → F)) :
    intersectHyperplane F n (liftHat F n Z) = Z := by
  apply embedSubspace_injective F n
  rw [embedSubspace_intersectHyperplane, liftHat]
  refine le_antisymm ?_ (le_inf le_sup_left (embedSubspace_le_hyperplaneSubmodule Z))
  rintro x ⟨hx_sup, hxH⟩
  rcases Submodule.mem_sup.mp hx_sup with ⟨y, hy, z, hz, rfl⟩
  have hzH : z ∈ hyperplaneSubmodule F n := by
    simpa using (hyperplaneSubmodule F n).sub_mem hxH (embedSubspace_le_hyperplaneSubmodule Z hy)
  simpa [(Submodule.disjoint_def.mp (span_last_disjoint_hyperplane F n)) z hzH hz] using hy

lemma finrank_liftHat (n : ℕ) (Z : Submodule F (Fin n → F)) :
    Module.finrank F (liftHat F n Z) = Module.finrank F Z + 1 := by
  have hdisj :=
    (span_last_disjoint_hyperplane F n).mono_left (embedSubspace_le_hyperplaneSubmodule Z)
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq
    (embedSubspace n Z) (Submodule.span F {Pi.single (Fin.last n) (1 : F)})
  rw [← liftHat, hdisj.eq_bot, finrank_bot, add_zero, finrank_embedSubspace,
    finrank_span_singleton (ne_of_apply_ne (fun f ↦ f (Fin.last n)) (by simp))] at hfin
  exact hfin

/-- Equivalence class $[X] = \{Y \in B_q^\partial(n + 1) \mid Y \cap \mathbb{F}_q^n =
X \cap \mathbb{F}_q^n\}$. -/
def partialEquivClass (n : ℕ) (X : PartialSubspace F n) : Set (PartialSubspace F n) :=
  {Y | intersectHyperplane F n Y.1 = intersectHyperplane F n X.1}

lemma mem_partialEquivClass_iff (n : ℕ) (X Y : PartialSubspace F n) :
    Y ∈ partialEquivClass F n X ↔ intersectHyperplane F n Y.1 = intersectHyperplane F n X.1 :=
  Iff.rfl

lemma partialSubspace_eq_sup_singleton {n : ℕ} {X : Submodule F (Fin (n + 1) → F)}
    {v : Fin (n + 1) → F} (hvX : v ∈ X) (hvH : v ∉ hyperplaneSubmodule F n) :
    X = embedSubspace n (intersectHyperplane F n X) ⊔ Submodule.span F {v} := by
  rw [embedSubspace_intersectHyperplane]
  have hvlast : v (Fin.last n) ≠ 0 := by rwa [mem_hyperplaneSubmodule_iff] at hvH
  refine le_antisymm (fun w hw ↦ ?_)
    (sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvX)))
  let c : F := w (Fin.last n) * (v (Fin.last n))⁻¹
  have hw' : w - c • v ∈ X ⊓ hyperplaneSubmodule F n := ⟨X.sub_mem hw (X.smul_mem c hvX), by
    change w - c • v ∈ hyperplaneSubmodule F n
    rw [mem_hyperplaneSubmodule_iff]
    simp [c, mul_assoc, inv_mul_cancel₀ hvlast]⟩
  rw [show w = (w - c • v) + c • v by abel]
  exact Submodule.add_mem_sup hw' (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

/-- For $X \in B_q^\partial(n + 1)$, $\dim(X \cap \mathbb{F}_q^n) = \dim X - 1$ and
$\widehat{X \cap \mathbb{F}_q^n} \in [X]$. -/
theorem finrank_intersectHyperplane {n : ℕ} (X : PartialSubspace F n) :
    Module.finrank F (intersectHyperplane F n X.1) = Module.finrank F X.1 - 1 ∧
      liftHatPartial F n (intersectHyperplane F n X.1) ∈ partialEquivClass F n X := by
  obtain ⟨v, hvX, hvH⟩ := exists_mem_not_mem X.2
  have hdisj : Disjoint (embedSubspace n (intersectHyperplane F n X.1)) (Submodule.span F {v}) := by
    rw [Submodule.disjoint_def]
    rintro x hx1 hx2
    rcases Submodule.mem_span_singleton.mp hx2 with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd ((Submodule.smul_mem_iff _ hc).mp
        (embedSubspace_le_hyperplaneSubmodule _ hx1)) hvH
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq
    (embedSubspace n (intersectHyperplane F n X.1)) (Submodule.span F {v})
  rw [← partialSubspace_eq_sup_singleton F hvX hvH, hdisj.eq_bot, finrank_bot, add_zero,
    finrank_embedSubspace, finrank_span_singleton fun h ↦ hvH (by rw [h]; exact zero_mem _)] at hfin
  exact ⟨by omega, by simp [partialEquivClass, liftHatPartial]⟩

/-- Inclusion monotonicity $Z \le T \iff \widehat{Z} \le \widehat{T}$ on $B_q(n)$. -/
theorem embedSubspace_le_iff_liftHat_le {n : ℕ} (Z T : Submodule F (Fin n → F)) :
    Z ≤ T ↔ liftHat F n Z ≤ liftHat F n T :=
  ⟨fun hZT ↦ sup_le_sup_right (Submodule.map_mono hZT) _, fun hhat ↦ by
    rw [← intersectHyperplane_liftHat F n Z, ← intersectHyperplane_liftHat F n T]
    exact Submodule.comap_mono hhat⟩

/-- Characterization of covering relations in $B_q^\partial(n + 1)$. -/
theorem partial_cover_iff {n : ℕ} (X Y : PartialSubspace F n) :
    (X.1 ≤ Y.1 ∧ Module.finrank F Y.1 = Module.finrank F X.1 + 1) ↔
      ((intersectHyperplane F n X.1 ≤ intersectHyperplane F n Y.1 ∧
        Module.finrank F (intersectHyperplane F n Y.1) =
          Module.finrank F (intersectHyperplane F n X.1) + 1) ∧
       ∀ v ∈ X.1, v ∉ hyperplaneSubmodule F n →
        Y.1 = embedSubspace n (intersectHyperplane F n Y.1) ⊔ Submodule.span F {v}) := by
  have := (finrank_intersectHyperplane F X).1
  have := (finrank_intersectHyperplane F Y).1
  obtain ⟨v₀, hv₀X, hv₀H⟩ := exists_mem_not_mem X.2
  have hXpos := finrank_partial_pos X.2
  refine ⟨fun ⟨hXY, _⟩ ↦ ⟨⟨Submodule.comap_mono hXY, by omega⟩,
    fun v hvX hvH ↦ partialSubspace_eq_sup_singleton F (hXY hvX) hvH⟩,
    fun ⟨⟨hZ, _⟩, hspan⟩ ↦ ⟨?_, by omega⟩⟩
  rw [partialSubspace_eq_sup_singleton F hv₀X hv₀H, hspan v₀ hv₀X hv₀H]
  exact sup_le_sup_right (Submodule.map_mono hZ) _

end EquivAndLift

section UnipotentGroup

variable (F : Type*) [Field F]

/-- Unipotent matrix in $GL_{n+1}(\mathbb{F}_q)$ with $I_n$ top-left and column $a$ on the right. -/
def unipotentMatrix (n : ℕ) (a : Fin n → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  1 + Matrix.of fun i j ↦ if j = Fin.last n then Fin.lastCases 0 a i else 0

lemma unipotentMatrix_zero (n : ℕ) : unipotentMatrix F n 0 = 1 := by
  ext i j
  simp only [unipotentMatrix, Matrix.add_apply, Matrix.of_apply]
  split_ifs with hj
  · refine Fin.lastCases ?_ ?_ i <;> simp
  · simp

lemma unipotentMatrix_mul (n : ℕ) (a b : Fin n → F) :
    unipotentMatrix F n a * unipotentMatrix F n b = unipotentMatrix F n (a + b) := by
  let N (c : Fin n → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    Matrix.of fun i j ↦ if j = Fin.last n then Fin.lastCases 0 c i else 0
  have hNN : N a * N b = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = Fin.last n
    · subst hk; simp [N]
    · simp [N, hk]
  have hNadd : N a + N b = N (a + b) := by
    ext i j
    simp only [N, Matrix.add_apply, Matrix.of_apply]
    split_ifs with hj
    · refine Fin.lastCases ?_ ?_ i <;> simp
    · simp
  calc (1 + N a) * (1 + N b) = 1 + (N a + N b) + N a * N b := by noncomm_ring
    _ = 1 + N (a + b) := by rw [hNadd, hNN, add_zero]

/-- The group homomorphism $\phi : \mathbb{F}_q^n \to GL_{n+1}(\mathbb{F}_q)$. -/
def unipotentGL (n : ℕ) :
    Multiplicative (Fin n → F) →* Matrix.GeneralLinearGroup (Fin (n + 1)) F where
  toFun a := ⟨unipotentMatrix F n a.toAdd, unipotentMatrix F n (-a.toAdd),
    by rw [unipotentMatrix_mul, add_neg_cancel, unipotentMatrix_zero],
    by rw [unipotentMatrix_mul, neg_add_cancel, unipotentMatrix_zero]⟩
  map_one' := Units.ext (unipotentMatrix_zero F n)
  map_mul' _ _ := Units.ext (by simp [unipotentMatrix_mul])

lemma unipotentGL_injective (n : ℕ) : Function.Injective (unipotentGL F n) := fun a b h ↦ by
  ext k
  have h1 := congr_arg (fun u : Matrix.GeneralLinearGroup (Fin (n + 1)) F ↦
    u.1 k.castSucc (Fin.last n)) h
  simpa [unipotentGL, unipotentMatrix, Matrix.one_apply, Fin.castSucc_ne_last] using h1

/-- The unipotent subgroup $H(n + 1, \mathbb{F}_q) \le GL_{n+1}(\mathbb{F}_q)$. -/
def UnipotentGroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) F) :=
  (unipotentGL F n).range

/-- Group isomorphism $\phi : \mathbb{F}_q^n \simeq* H(n + 1, \mathbb{F}_q)$. -/
noncomputable def unipotentIso (n : ℕ) : Multiplicative (Fin n → F) ≃* UnipotentGroup F n where
  toFun a := ⟨unipotentGL F n a, a, rfl⟩
  invFun g := Classical.choose g.2
  left_inv a := unipotentGL_injective F n
    (Classical.choose_spec (⟨a, rfl⟩ : unipotentGL F n a ∈ UnipotentGroup F n))
  right_inv g := Subtype.ext (Classical.choose_spec g.2)
  map_mul' a b := Subtype.ext (map_mul (unipotentGL F n) a b)

lemma iso_symm_toAdd_mul {n : ℕ} (g h : UnipotentGroup F n) :
    ((unipotentIso F n).symm (g * h)).toAdd =
      ((unipotentIso F n).symm g).toAdd + ((unipotentIso F n).symm h).toAdd := by
  rw [map_mul, toAdd_mul]

lemma iso_symm_toAdd_inv {n : ℕ} (g : UnipotentGroup F n) :
    ((unipotentIso F n).symm g⁻¹).toAdd = -((unipotentIso F n).symm g).toAdd := by
  rw [map_inv, toAdd_inv]

/-- Scoped `Fintype` instance on the unipotent subgroup $H(n + 1, \mathbb{F}_q)$. -/
noncomputable scoped instance instFintypeUnipotentGroup [Fintype F] (n : ℕ) :
    Fintype (UnipotentGroup F n) :=
  Fintype.ofEquiv (Multiplicative (Fin n → F)) (unipotentIso F n).toEquiv

lemma card_unipotentGroup [Fintype F] (n : ℕ) :
    Fintype.card (UnipotentGroup F n) = (Fintype.card F) ^ n := by
  rw [Fintype.card_congr (unipotentIso F n).toEquiv.symm, Fintype.card_multiplicative,
    Fintype.card_fun, Fintype.card_fin]

/-- Left linear action of $g \in H(n + 1, \mathbb{F}_q)$ on $\mathbb{F}_q^{n+1}$. -/
def unipotentActionLin (n : ℕ) (g : UnipotentGroup F n) :
    (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin g.1.1) (Matrix.mulVecLin g⁻¹.1.1)
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec])

lemma unipotentIso_mulVec_snoc {n : ℕ} (a w : Fin n → F) (t : F) :
    unipotentActionLin F n (unipotentIso F n (Multiplicative.ofAdd a)) (Fin.snoc w t) =
      Fin.snoc (w + t • a) t := by
  ext i
  change ((unipotentMatrix F n a).mulVec (Fin.snoc w t)) i =
    (Fin.snoc (w + t • a) t : Fin (n + 1) → F) i
  simp only [Matrix.mulVec, dotProduct, unipotentMatrix, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases (by simp [(Fin.castSucc_ne_last _).symm]) (fun j ↦ ?_) i
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.castSucc_ne_last, ↓reduceIte, Fin.lastCases_castSucc, add_zero, Fin.castSucc_inj]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm])
    (fun hm ↦ absurd (Finset.mem_univ j) hm)]
  simp [mul_comm]

lemma unipotentActionLin_fix_hyperplane {n : ℕ} (g : UnipotentGroup F n)
    {x : Fin (n + 1) → F} (hx : x ∈ hyperplaneSubmodule F n) : unipotentActionLin F n g x = x := by
  obtain ⟨a, ha⟩ := (unipotentIso F n).surjective g
  obtain ⟨w, rfl⟩ := hx
  rw [← ha]
  simpa using unipotentIso_mulVec_snoc F a.toAdd w 0

lemma unipotentActionLin_one {n : ℕ} (w : Fin (n + 1) → F) :
    unipotentActionLin F n 1 w = w := by
  ext i
  change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).mulVec w) i = w i
  simp

lemma unipotentActionLin_mul {n : ℕ} (g h : UnipotentGroup F n) (w : Fin (n + 1) → F) :
    unipotentActionLin F n (g * h) w = unipotentActionLin F n g (unipotentActionLin F n h w) := by
  ext i
  change ((g.1.1 * h.1.1).mulVec w) i = (g.1.1.mulVec (h.1.1.mulVec w)) i
  rw [Matrix.mulVec_mulVec]

/-- Image of a subspace $X \le \mathbb{F}_q^{n+1}$ under $g \in H(n + 1, \mathbb{F}_q)$. -/
def unipotentSubmoduleSmul {n : ℕ} (g : UnipotentGroup F n)
    (X : Submodule F (Fin (n + 1) → F)) : Submodule F (Fin (n + 1) → F) :=
  X.map (unipotentActionLin F n g).toLinearMap

/-- Scoped multiplicative action of $H(n + 1, \mathbb{F}_q)$ on subspaces of
$\mathbb{F}_q^{n+1}$. -/
noncomputable scoped instance instMulActionUnipotentSubmodule (n : ℕ) :
    MulAction (UnipotentGroup F n) (Submodule F (Fin (n + 1) → F)) where
  smul := unipotentSubmoduleSmul F
  one_smul X := by
    ext v
    refine ⟨?_, fun hv ↦ ⟨v, hv, unipotentActionLin_one F v⟩⟩
    rintro ⟨w, hw, rfl⟩
    change unipotentActionLin F n 1 w ∈ X
    rwa [unipotentActionLin_one]
  mul_smul g h X := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨unipotentActionLin F n h w, ⟨w, hw, rfl⟩, ?_⟩
      change unipotentActionLin F n g (unipotentActionLin F n h w) =
        unipotentActionLin F n (g * h) w
      rw [unipotentActionLin_mul]
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      change unipotentActionLin F n (g * h) w =
        unipotentActionLin F n g (unipotentActionLin F n h w)
      rw [unipotentActionLin_mul]

lemma unipotent_smul_sub_def {n : ℕ} (g : UnipotentGroup F n)
    (X : Submodule F (Fin (n + 1) → F)) :
    g • X = X.map (unipotentActionLin F n g).toLinearMap := rfl

lemma finrank_unipotent_smul {n : ℕ} (g : UnipotentGroup F n)
    (M : Submodule F (Fin (n + 1) → F)) : Module.finrank F ↥(g • M) = Module.finrank F M :=
  (Submodule.equivMapOfInjective (unipotentActionLin F n g).toLinearMap
    (unipotentActionLin F n g).injective M).finrank_eq.symm

lemma smul_sub_hyperplane_eq {n : ℕ} (g : UnipotentGroup F n)
    {Y : Submodule F (Fin (n + 1) → F)} (hY : Y ≤ hyperplaneSubmodule F n) : g • Y = Y := by
  ext v
  simp only [unipotent_smul_sub_def, Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ (unipotentActionLin_fix_hyperplane F g (hY hu)).symm ▸ hu,
    fun hv ↦ ⟨v, hv, unipotentActionLin_fix_hyperplane F g (hY hv)⟩⟩

lemma intersectHyperplane_smul {n : ℕ} (g : UnipotentGroup F n)
    (X : Submodule F (Fin (n + 1) → F)) :
    intersectHyperplane F n (g • X) = intersectHyperplane F n X := by
  ext w
  change embedHyperplane F n w ∈ g • X ↔ embedHyperplane F n w ∈ X
  have hwH : embedHyperplane F n w ∈ hyperplaneSubmodule F n := ⟨w, rfl⟩
  simp only [unipotent_smul_sub_def, Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨fun ⟨u, hu, heq⟩ ↦
      (unipotentActionLin F n g).injective
        (heq.trans (unipotentActionLin_fix_hyperplane F g hwH).symm) ▸ hu,
    fun hw ↦ ⟨embedHyperplane F n w, hw, unipotentActionLin_fix_hyperplane F g hwH⟩⟩

lemma smul_not_le_hyperplane_iff {n : ℕ} (g : UnipotentGroup F n)
    (X : Submodule F (Fin (n + 1) → F)) :
    ¬ (g • X ≤ hyperplaneSubmodule F n) ↔ ¬ (X ≤ hyperplaneSubmodule F n) :=
  ⟨fun h hX ↦ h (by rw [smul_sub_hyperplane_eq F g hX]; exact hX), fun h hgX ↦ h <| by
    rw [show X = g⁻¹ • (g • X) by rw [← mul_smul, inv_mul_cancel, one_smul],
      smul_sub_hyperplane_eq F g⁻¹ hgX]
    exact hgX⟩

/-- Scoped multiplicative action of $H(n + 1, \mathbb{F}_q)$ on $B_q^\partial(n + 1)$. -/
noncomputable scoped instance instMulActionUnipotentPartialSubspace (n : ℕ) :
    MulAction (UnipotentGroup F n) (PartialSubspace F n) where
  smul g X := ⟨g • X.1, (smul_not_le_hyperplane_iff F g X.1).mpr X.2⟩
  one_smul X := Subtype.ext (one_smul _ X.1)
  mul_smul g h X := Subtype.ext (mul_smul g h X.1)

open scoped Papers.arxiv_2407_17796

@[simp] lemma unipotent_smul_partial_coe {n : ℕ} (g : UnipotentGroup F n)
    (X : PartialSubspace F n) : (g • X).1 = g • X.1 := rfl

lemma finrank_smul_partialSubspace {n : ℕ} (g : UnipotentGroup F n) (X : PartialSubspace F n) :
    Module.finrank F (g • X).1 = Module.finrank F X.1 := finrank_unipotent_smul F g X.1

/-- The stabilizer $G_X \le H(n + 1, \mathbb{F}_q)$ of $X \in B_q^\partial(n + 1)$. -/
noncomputable def partialStab (n : ℕ) (X : PartialSubspace F n) : Subgroup (UnipotentGroup F n) :=
  MulAction.stabilizer (UnipotentGroup F n) X

lemma mem_partialStab_iff (n : ℕ) (X : PartialSubspace F n) (g : UnipotentGroup F n) :
    g ∈ partialStab F n X ↔ g • X = X := Iff.rfl

/-- The orbit of $X \in B_q^\partial(n + 1)$ under $H(n + 1, \mathbb{F}_q)$ is $[X]$. -/
theorem orbit_partialSubspace_eq_equivClass {n : ℕ} (X : PartialSubspace F n) :
    MulAction.orbit (UnipotentGroup F n) X = partialEquivClass F n X := by
  ext Y
  simp only [MulAction.mem_orbit_iff, partialEquivClass, Set.mem_ofPred_eq]
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ intersectHyperplane_smul F g X.1, fun hZ ↦ ?_⟩
  obtain ⟨vX, hvX, hvXH⟩ := exists_mem_not_mem X.2
  obtain ⟨vY, hvY, hvYH⟩ := exists_mem_not_mem Y.2
  have hXlast : vX (Fin.last n) ≠ 0 := by rwa [mem_hyperplaneSubmodule_iff] at hvXH
  have hYlast : vY (Fin.last n) ≠ 0 := by rwa [mem_hyperplaneSubmodule_iff] at hvYH
  let uX : Fin (n + 1) → F := (vX (Fin.last n))⁻¹ • vX
  let uY : Fin (n + 1) → F := (vY (Fin.last n))⁻¹ • vY
  have huXlast : uX (Fin.last n) = 1 := by simp [uX, inv_mul_cancel₀ hXlast]
  have huYlast : uY (Fin.last n) = 1 := by simp [uY, inv_mul_cancel₀ hYlast]
  have huXH : uX ∉ hyperplaneSubmodule F n := by
    rw [mem_hyperplaneSubmodule_iff, huXlast]
    exact one_ne_zero
  have huYH : uY ∉ hyperplaneSubmodule F n := by
    rw [mem_hyperplaneSubmodule_iff, huYlast]
    exact one_ne_zero
  let a : Fin n → F := fun i ↦ uY i.castSucc - uX i.castSucc
  refine ⟨unipotentIso F n (Multiplicative.ofAdd a), Subtype.ext ?_⟩
  have hact : unipotentActionLin F n (unipotentIso F n (Multiplicative.ofAdd a)) uX = uY := by
    rw [show uX = Fin.snoc (fun i ↦ uX i.castSucc) 1 by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [huXlast], unipotentIso_mulVec_snoc]
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp [a, huYlast]
  rw [unipotent_smul_partial_coe,
    partialSubspace_eq_sup_singleton F (X.1.smul_mem _ hvX) huXH,
    partialSubspace_eq_sup_singleton F (Y.1.smul_mem _ hvY) huYH,
    ← hZ, unipotent_smul_sub_def, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
    ← unipotent_smul_sub_def, smul_sub_hyperplane_eq F _ (embedSubspace_le_hyperplaneSubmodule _)]
  change embedSubspace n (intersectHyperplane F n Y.1) ⊔
      Submodule.span F {unipotentActionLin F n (unipotentIso F n (Multiplicative.ofAdd a)) uX} =
    embedSubspace n (intersectHyperplane F n Y.1) ⊔ Submodule.span F {uY}
  rw [hact]

lemma mem_partialStab_liftHat_iff {n : ℕ} (Z : Submodule F (Fin n → F)) (a : Fin n → F) :
    unipotentIso F n (Multiplicative.ofAdd a) ∈ partialStab F n (liftHatPartial F n Z) ↔ a ∈ Z := by
  let g := unipotentIso F n (Multiplicative.ofAdd a)
  have hact : unipotentActionLin F n g (Pi.single (Fin.last n) 1) = Fin.snoc a 1 := by
    rw [show Pi.single (Fin.last n) (1 : F) = (Fin.snoc (0 : Fin n → F) 1 : Fin (n + 1) → F) by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Pi.single_eq_of_ne],
      unipotentIso_mulVec_snoc, one_smul, zero_add]
  have hdiff : Fin.snoc a (1 : F) - Pi.single (Fin.last n) 1 = embedHyperplane F n a := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp [Pi.single_eq_of_ne]
  refine ⟨fun hg ↦ ?_, fun ha ↦ Subtype.ext ?_⟩
  · have hg' : g • liftHat F n Z = liftHat F n Z :=
      congr_arg (fun P : PartialSubspace F n ↦ P.1) hg
    have hmem : Fin.snoc a 1 ∈ liftHat F n Z := by
      rw [← hg', unipotent_smul_sub_def, Submodule.mem_map]
      exact ⟨_, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), hact⟩
    have hcomap : a ∈ intersectHyperplane F n (liftHat F n Z) := by
      change embedHyperplane F n a ∈ liftHat F n Z
      rw [← hdiff]
      exact (liftHat F n Z).sub_mem hmem
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    rwa [intersectHyperplane_liftHat] at hcomap
  · change g • liftHat F n Z = liftHat F n Z
    have hact' : (unipotentActionLin F n g).toLinearMap (Pi.single (Fin.last n) 1) =
        Fin.snoc a 1 := hact
    rw [liftHat, unipotent_smul_sub_def, Submodule.map_sup, Submodule.map_span,
      Set.image_singleton, hact', ← unipotent_smul_sub_def,
      smul_sub_hyperplane_eq F g (embedSubspace_le_hyperplaneSubmodule Z)]
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [Submodule.span_le, Set.singleton_subset_iff,
        show Fin.snoc a (1 : F) = embedHyperplane F n a + Pi.single (Fin.last n) 1 by
          rw [← hdiff]; abel]
      exact Submodule.add_mem_sup
        (Submodule.mem_map_of_mem ha) (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff,
        show Pi.single (Fin.last n) (1 : F) = Fin.snoc a 1 - embedHyperplane F n a by
          rw [← hdiff]; abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_map_of_mem ha))

/-- The number of subspaces $Z' \in B_q^\partial(n + 1)$ with $Z' \cap \mathbb{F}_q^n = Z$ is
$q^{n - \dim Z}$. -/
theorem card_partialEquivClass [Fintype F] {n : ℕ} (Z : Submodule F (Fin n → F)) :
    Nat.card {Z' : PartialSubspace F n // intersectHyperplane F n Z'.1 = Z} =
      (Fintype.card F) ^ (n - Module.finrank F Z) := by
  classical
  have hset : {Z' : PartialSubspace F n // intersectHyperplane F n Z'.1 = Z} ≃
      MulAction.orbit (UnipotentGroup F n) (liftHatPartial F n Z) :=
    Equiv.subtypeEquivRight fun Y ↦ by
      rw [orbit_partialSubspace_eq_equivClass F (liftHatPartial F n Z)]
      change intersectHyperplane F n Y.1 = Z ↔
        intersectHyperplane F n Y.1 = intersectHyperplane F n (liftHat F n Z)
      rw [intersectHyperplane_liftHat]
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (G := UnipotentGroup F n) (b := liftHatPartial F n Z)
  have hstab : MulAction.stabilizer (UnipotentGroup F n) (liftHatPartial F n Z) ≃ Z :=
    ⟨fun g ↦ ⟨((unipotentIso F n).symm g.1).toAdd, by
      have hg := g.2
      rw [← (unipotentIso F n).apply_symm_apply g.1] at hg
      exact (mem_partialStab_liftHat_iff F Z _).mp hg⟩,
     fun a ↦ ⟨unipotentIso F n (Multiplicative.ofAdd a.1),
       (mem_partialStab_liftHat_iff F Z a.1).mpr a.2⟩,
     fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr hstab,
    Nat.card_eq_fintype_card, card_unipotentGroup, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := Z)] at horb
  have : Module.finrank F Z ≤ n := by simpa using Submodule.finrank_le Z
  rw [show (Fintype.card F) ^ n =
      (Fintype.card F) ^ (n - Module.finrank F Z) * (Fintype.card F) ^ Module.finrank F Z by
    rw [← pow_add]; congr 1; omega] at horb
  rw [Nat.card_eq_fintype_card, Fintype.card_congr hset]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (@Fintype.card_pos F _ _) (Module.finrank F Z)) horb

lemma card_partialEquivClass_of_partial [Fintype F] {n : ℕ} (X : PartialSubspace F n) :
    Nat.card (partialEquivClass F n X) = (Fintype.card F) ^ (n + 1 - Module.finrank F X.1) := by
  have h := card_partialEquivClass F (intersectHyperplane F n X.1)
  have := (finrank_intersectHyperplane F X).1
  have := finrank_partial_pos X.2
  have : Module.finrank F X.1 ≤ n + 1 := by simpa using Submodule.finrank_le X.1
  rwa [show n - Module.finrank F (intersectHyperplane F n X.1) =
    n + 1 - Module.finrank F X.1 by omega] at h

/-- When $Y$ covers $X$ in $B_q^\partial(n + 1)$, the covering bipartite graph between $[Y]$ and
$[X]$ is $(q, 1)$-biregular. -/
theorem biregular_cover_partialEquivClass [Fintype F] {n : ℕ} {X Y : PartialSubspace F n}
    (hXY : X.1 ≤ Y.1) (hdim : Module.finrank F Y.1 = Module.finrank F X.1 + 1) :
    (∀ Y' ∈ partialEquivClass F n Y,
      Nat.card {X' : PartialSubspace F n // X' ∈ partialEquivClass F n X ∧
        X'.1 ≤ Y'.1 ∧ Module.finrank F Y'.1 = Module.finrank F X'.1 + 1} = Fintype.card F) ∧
    (∀ X' ∈ partialEquivClass F n X,
      Nat.card {Y' : PartialSubspace F n // Y' ∈ partialEquivClass F n Y ∧
        X'.1 ≤ Y'.1 ∧ Module.finrank F Y'.1 = Module.finrank F X'.1 + 1} = 1) := by
  classical
  have hright : ∀ X' ∈ partialEquivClass F n X,
      Nat.card {Y' : PartialSubspace F n // Y' ∈ partialEquivClass F n Y ∧
        X'.1 ≤ Y'.1 ∧ Module.finrank F Y'.1 = Module.finrank F X'.1 + 1} = 1 := by
    intro X' hX'
    obtain ⟨g, rfl⟩ := (orbit_partialSubspace_eq_equivClass F X).symm ▸ hX'
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨_, h1, l1, _⟩ ⟨_, h2, l2, _⟩ ↦ ?_⟩,
      ⟨g • Y, (orbit_partialSubspace_eq_equivClass F Y) ▸ ⟨g, rfl⟩,
       Submodule.map_mono hXY, ?_⟩⟩
    · obtain ⟨v, hvX, hvH⟩ := exists_mem_not_mem (g • X).2
      ext1; ext1
      rw [partialSubspace_eq_sup_singleton F (l1 hvX) hvH,
        partialSubspace_eq_sup_singleton F (l2 hvX) hvH, h1, h2]
    · rw [unipotent_smul_partial_coe, unipotent_smul_partial_coe,
        finrank_unipotent_smul, finrank_unipotent_smul, hdim]
  refine ⟨?_, hright⟩
  let d := Nat.card {X' : PartialSubspace F n // X' ∈ partialEquivClass F n X ∧
    X'.1 ≤ Y.1 ∧ Module.finrank F Y.1 = Module.finrank F X'.1 + 1}
  have hdegY : ∀ Y' ∈ partialEquivClass F n Y,
      Nat.card {X' : PartialSubspace F n // X' ∈ partialEquivClass F n X ∧
        X'.1 ≤ Y'.1 ∧ Module.finrank F Y'.1 = Module.finrank F X'.1 + 1} = d := by
    intro Y' hY'
    obtain ⟨g, rfl⟩ := (orbit_partialSubspace_eq_equivClass F Y).symm ▸ hY'
    refine Nat.card_congr
      ⟨fun ⟨X', hX', hle', hd'⟩ ↦
        have hle'' : X'.1 ≤ (g • Y.1 : Submodule F (Fin (n + 1) → F)) := hle'
        have hd'' : Module.finrank F ↥(g • Y.1 : Submodule F (Fin (n + 1) → F)) =
            Module.finrank F X'.1 + 1 := hd'
        ⟨g⁻¹ • X',
         by simpa [partialEquivClass, intersectHyperplane_smul] using hX',
         by rw [unipotent_smul_partial_coe, unipotent_smul_sub_def]
            have h := Submodule.map_mono (f := (unipotentActionLin F n g⁻¹).toLinearMap) hle''
            rw [← unipotent_smul_sub_def, ← unipotent_smul_sub_def, inv_smul_smul] at h
            exact h,
         by rw [unipotent_smul_partial_coe, finrank_unipotent_smul]
            rw [finrank_unipotent_smul] at hd''
            exact hd''⟩,
       fun ⟨X', hX', hle', hd'⟩ ↦ ⟨g • X',
         by simpa [partialEquivClass, intersectHyperplane_smul] using hX',
         Submodule.map_mono hle',
         by rw [unipotent_smul_partial_coe, unipotent_smul_partial_coe,
              finrank_unipotent_smul, finrank_unipotent_smul]; exact hd'⟩,
       fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  have hswap := Nat.card_congr
    (⟨fun ⟨y, x⟩ ↦ ⟨x.1, ⟨y, x.2⟩⟩, fun ⟨x, y⟩ ↦ ⟨y.1, ⟨x, y.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      (Σ y : partialEquivClass F n Y, {x : partialEquivClass F n X //
        x.1.1 ≤ y.1.1 ∧ Module.finrank F y.1.1 = Module.finrank F x.1.1 + 1}) ≃
      (Σ x : partialEquivClass F n X, {y : partialEquivClass F n Y //
        x.1.1 ≤ y.1.1 ∧ Module.finrank F y.1.1 = Module.finrank F x.1.1 + 1}))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_sigma]
    at hswap
  have hlhs : ∀ y : partialEquivClass F n Y,
      Fintype.card {x : partialEquivClass F n X //
        x.1.1 ≤ y.1.1 ∧ Module.finrank F y.1.1 = Module.finrank F x.1.1 + 1} = d := fun y ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩,
      fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (hdegY y.1 y.2)
  have hrhs : ∀ x : partialEquivClass F n X,
      Fintype.card {y : partialEquivClass F n Y //
        x.1.1 ≤ y.1.1 ∧ Module.finrank F y.1.1 = Module.finrank F x.1.1 + 1} = 1 := fun x ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr ⟨fun y ↦ ⟨y.1.1, y.1.2, y.2⟩,
      fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (hright x.1 x.2)
  simp_rw [hlhs, hrhs, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, card_partialEquivClass_of_partial, hdim] at hswap
  have : Module.finrank F X.1 + 1 ≤ n + 1 := by rw [← hdim]; simpa using Submodule.finrank_le Y.1
  rw [show n + 1 - Module.finrank F X.1 = (n + 1 - (Module.finrank F X.1 + 1)) + 1 by omega,
    pow_succ] at hswap
  intro Y' hY'
  rw [hdegY Y' hY', Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) hswap]

/-- Stabilizer monotonicity $X \le Y \implies G_X \le G_Y$ in $B_q^\partial(n + 1)$. -/
theorem partialStab_mono {n : ℕ} {X Y : PartialSubspace F n} (hXY : X.1 ≤ Y.1) :
    partialStab F n X ≤ partialStab F n Y := by
  intro g hg
  obtain ⟨v, hvX, hvH⟩ := exists_mem_not_mem X.2
  have hv_gx : v ∈ g • X.1 := by
    have h1 : v ∈ (g • X).1 := by rw [hg]; exact hvX
    exact h1
  have hvgY : v ∈ g • Y.1 := Submodule.map_mono hXY hv_gx
  ext1
  rw [unipotent_smul_partial_coe]
  conv_lhs => rw [partialSubspace_eq_sup_singleton F hvgY hvH, intersectHyperplane_smul]
  rw [← partialSubspace_eq_sup_singleton F (hXY hvX) hvH]

end UnipotentGroup

section IsotypicalDefs

variable (F : Type*) [Field F]

/-- Left linear representation of $H(n + 1, \mathbb{F}_q)$ on $\mathbb{C}[B_q(n + 1)]$. -/
noncomputable def unipotentVecOp (n : ℕ) (g : UnipotentGroup F n) :
    (Submodule F (Fin (n + 1) → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin (n + 1) → F) → ℂ) where
  toFun v X := v (g⁻¹ • X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma unipotentVecOp_apply (n : ℕ) (g : UnipotentGroup F n)
    (v : Submodule F (Fin (n + 1) → F) → ℂ) (X : Submodule F (Fin (n + 1) → F)) :
    unipotentVecOp F n g v X = v (g⁻¹ • X) := rfl

lemma unipotentVecOp_stdVec (n : ℕ) (g : UnipotentGroup F n) (X : Submodule F (Fin (n + 1) → F)) :
    unipotentVecOp F n g (stdVec F X) = stdVec F (g • X) := funext fun Y ↦ by
  dsimp [unipotentVecOp]
  by_cases h1 : g⁻¹ • Y = X
  · rw [h1, show Y = g • X by rw [← h1, smul_inv_smul], stdVec_apply_self, stdVec_apply_self]
  · rw [stdVec_apply_of_ne F h1, stdVec_apply_of_ne F fun h ↦ h1 (by rw [h, inv_smul_smul])]

lemma unipotentVecOp_mul (n : ℕ) (g h : UnipotentGroup F n)
    (v : Submodule F (Fin (n + 1) → F) → ℂ) :
    unipotentVecOp F n (g * h) v = unipotentVecOp F n g (unipotentVecOp F n h v) :=
  funext fun X ↦ by simp [unipotentVecOp, mul_inv_rev, mul_smul]

/-- The isotypical component $W(\chi) \le \mathbb{C}[B_q^\partial(n + 1)]$. -/
noncomputable def isotypicSubmodule (n : ℕ) (χ : AddChar (Fin n → F) ℂ) :
    Submodule ℂ (Submodule F (Fin (n + 1) → F) → ℂ) where
  carrier := {v ∈ partialVecSubmodule F n |
    ∀ g : UnipotentGroup F n, unipotentVecOp F n g v = χ ((unipotentIso F n).symm g).toAdd • v}
  zero_mem' := ⟨zero_mem _, fun _ ↦ by simp⟩
  add_mem' hu hv := ⟨add_mem hu.1 hv.1, fun g ↦ by simp [hu.2 g, hv.2 g, smul_add]⟩
  smul_mem' c v hv := ⟨Submodule.smul_mem _ c hv.1, fun g ↦ by simp [hv.2 g, smul_comm c]⟩

/-- The homogeneous $k$-dimensional slice $W(\chi, k) \le W(\chi)$. -/
noncomputable def isotypicLevelSubmodule (n k : ℕ) (χ : AddChar (Fin n → F) ℂ) :
    Submodule ℂ (Submodule F (Fin (n + 1) → F) → ℂ) :=
  isotypicSubmodule F n χ ⊓
    { carrier := {v | ∀ X : Submodule F (Fin (n + 1) → F), Module.finrank F X ≠ k → v X = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hu hv X hX ↦ by simp [hu X hX, hv X hX]
      smul_mem' := fun _ _ hv X hX ↦ by simp [hv X hX] }

/-- The linear map $\theta_n : \mathbb{C}[B_q(n)] \to \mathbb{C}[B_q(n + 1)]$ sending $Z$ to
$\sum_{Y \in [\widehat{Z}]} Y$. -/
noncomputable def thetaOp (n : ℕ) :
    (Submodule F (Fin n → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin (n + 1) → F) → ℂ) where
  toFun v Y := by
    classical
    exact if ¬ (Y ≤ hyperplaneSubmodule F n) then v (intersectHyperplane F n Y) else 0
  map_add' _ _ := by classical ext Y; dsimp; split_ifs <;> simp
  map_smul' _ _ := by classical ext Y; dsimp; split_ifs <;> simp

lemma thetaOp_apply_of_le {n : ℕ} (v : Submodule F (Fin n → F) → ℂ)
    {Y : Submodule F (Fin (n + 1) → F)} (hY : Y ≤ hyperplaneSubmodule F n) :
    thetaOp F n v Y = 0 := by
  classical
  simp [thetaOp, hY]

lemma thetaOp_apply_of_not_le {n : ℕ} (v : Submodule F (Fin n → F) → ℂ)
    {Y : Submodule F (Fin (n + 1) → F)} (hY : ¬ (Y ≤ hyperplaneSubmodule F n)) :
    thetaOp F n v Y = v (intersectHyperplane F n Y) := by
  classical
  simp [thetaOp, hY]

/-- Linear isomorphism $\theta_n : \mathbb{C}[B_q(n)] \simeq W(0)$ onto the trivial isotypical
component. -/
theorem range_thetaOp (n : ℕ) :
    LinearMap.range (thetaOp F n) = isotypicSubmodule F n 1 ∧ Function.Injective (thetaOp F n) := by
  classical
  refine ⟨le_antisymm ?_ ?_, fun _ _ h ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨fun Y hY ↦ by simp [thetaOp, hY], fun g ↦ funext fun Y ↦ ?_⟩
    simp [unipotentVecOp, thetaOp, intersectHyperplane_smul,
      not_iff_not.mp (smul_not_le_hyperplane_iff F g⁻¹ Y)]
  · intro w hw
    refine ⟨fun Z ↦ w (liftHat F n Z), funext fun Y ↦ ?_⟩
    dsimp [thetaOp]
    by_cases hY : Y ≤ hyperplaneSubmodule F n
    · simp [hY, hw.1 Y hY]
    · simp only [hY, not_false_eq_true, ↓reduceIte]
      obtain ⟨g, hg⟩ := (orbit_partialSubspace_eq_equivClass F
            (liftHatPartial F n (intersectHyperplane F n Y))).symm ▸
          (by simp [partialEquivClass, liftHatPartial] :
            (⟨Y, hY⟩ : PartialSubspace F n) ∈ partialEquivClass F n
              (liftHatPartial F n (intersectHyperplane F n Y)))
      have hgy : g⁻¹ • Y = liftHat F n (intersectHyperplane F n Y) := by
        simpa [inv_smul_smul, liftHatPartial] using
          (congr_arg (fun P : PartialSubspace F n ↦ (g⁻¹ • P).1) hg).symm
      rw [← hgy]
      simpa [unipotentVecOp] using congr_fun (hw.2 g) Y
  · ext Z
    simpa [thetaOp, liftHat_not_le_hyperplane F n Z] using congr_fun h (liftHat F n Z)

/-- Projection onto $\mathbb{C}[B_q^\partial(n + 1)]$ along $\mathbb{C}[B_q(n)]$. -/
noncomputable def partialProjOp (n : ℕ) :
    (Submodule F (Fin (n + 1) → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin (n + 1) → F) → ℂ) where
  toFun v Y := by
    classical
    exact if ¬ (Y ≤ hyperplaneSubmodule F n) then v Y else 0
  map_add' _ _ := by classical ext Y; dsimp; split_ifs <;> simp
  map_smul' _ _ := by classical ext Y; dsimp; split_ifs <;> simp

lemma partialProjOp_apply_of_le {n : ℕ} (v : Submodule F (Fin (n + 1) → F) → ℂ)
    {Y : Submodule F (Fin (n + 1) → F)} (hY : Y ≤ hyperplaneSubmodule F n) :
    partialProjOp F n v Y = 0 := by
  classical
  simp [partialProjOp, hY]

lemma partialProjOp_apply_of_not_le {n : ℕ} (v : Submodule F (Fin (n + 1) → F) → ℂ)
    {Y : Submodule F (Fin (n + 1) → F)} (hY : ¬ (Y ≤ hyperplaneSubmodule F n)) :
    partialProjOp F n v Y = v Y := by
  classical
  simp [partialProjOp, hY]

lemma partialProjOp_eq_self {n : ℕ} {v : Submodule F (Fin (n + 1) → F) → ℂ}
    (hv : ∀ Y, Y ≤ hyperplaneSubmodule F n → v Y = 0) : partialProjOp F n v = v := by
  classical
  ext Y
  dsimp [partialProjOp]
  by_cases hY : Y ≤ hyperplaneSubmodule F n
  · simp [hY, hv Y hY]
  · simp [hY]

end IsotypicalDefs

end Papers.arxiv_2407_17796
