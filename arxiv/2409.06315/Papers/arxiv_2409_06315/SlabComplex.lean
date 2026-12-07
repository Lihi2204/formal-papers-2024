module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Montserrat Casals‐Ruiz, Ilya Kazachkov,
   Mallika Roy, "Presentation of kernels of rational characters of right‐angled Artin groups",
   arXiv:2409.06315v1, https://arxiv.org/abs/2409.06315, DOI: https://doi.org/10.1112/blms.70090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Papers.arxiv_2409_06315.ReidemeisterSchreier

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Papers.arxiv_2409_06315.Domination

/-!
# Height-Bounded Slab 2-Complexes and Infinite-Slab Kernel Presentation

For a right-angled Artin group `Γ.RightAngledArtinGroup` equipped with nonnegative integer weights
`n : V → ℕ`, this module constructs the height-bounded quotient $2$-complexes $Q_{[a, b]}$ of the
universal Cayley $2$-complex modulo `φ.ker`, establishes greedy step-reordering connectivity on any
slab of width at least `2 * maxWeight n`, builds a finite rooted spanning tree on
`[0, 3 * maxWeight n]` and its bi-infinite extension $T_\infty$, and proves the canonical
isomorphism `PresentedGroup (infRelators ...) ≃* φ.ker` under standard Lean axioms.

## Main declarations

* `maxWeight`, `SlabEdge`, `slabInclFG`, `slabToInfFG`, `slabSquareWord`, `infSquareWord`,
  `reidemeisterRewriteFG_commutator_shift`: maximum generator weight, height-bounded slab edges,
  inclusion maps, commutator $2$-cell boundary words, and Reidemeister rewriting of shifted
  commutators.
* `exists_slab_path`, `BaseSlabTree`, `exists_baseSlabTree`: greedy-reordering connectivity on
  `[0, 3 * maxWeight n]` and finite rooted spanning tree on the base slab.
* `slabTreeEdges`, `slabRelators`, `infTreeEdges`, `infRelators`, `treeWord`, `infTreeGen`,
  `infSlabPresentationEquiv`: extended slab/infinite spanning trees, slab relator families,
  telescoping tree words, and `PresentedGroup (infRelators Γ T u₀) ≃* φ.ker`.

## Source correspondence

Anchors refer to `main.tex`:

* Definition 3.4, Remark 3.6, Lemma 3.7 (lines 513--584): `infSquareWord`,
  `reidemeisterRewriteFG_commutator_shift`, `infSlabPresentationEquiv`.
* Theorem 3.14, Theorem 3.16 (lines 797--950, geometric height-bounded slab model $Q_{[a, b]}$):
  `maxWeight`, `SlabEdge`, `slabSquareWord`, `exists_slab_path`, `BaseSlabTree`, `slabTreeEdges`,
  `slabRelators`, `treeWord`.

## Formalization Notes

* **Discrepancy 3 (lines 797--950)**: In the printed relations $R_1$ and $R_1'$, each closed
  weighted walk $\prod e_{i_r, i_{r+1}}^{N q}$ telescopes to `1` in `FreeGroup V` before applying
  `τ`, making the literal formula collapse to `1 = 1` and omitting commutator consequences outside
  the residual shift window. Modeling $Q_{[a, b]}$ directly on `SlabEdge n a b` with
  `slabRelators` and `infRelators` provides the faithful geometric carrier for the retraction
  theorems in `Papers.arxiv_2409_06315.SlabRetraction`.
-/

public section

namespace Papers.arxiv_2409_06315

open TauCeti SimpleGraph SimpleGraph.RightAngledArtinGroup

/-! ### 1. Weight bound, slab edges, and commutator square words -/

section SlabDefs
variable {V : Type*}

/-- Maximum generator weight `max_{v ∈ V} n v` (equal to `0` when `V` is empty). -/
def maxWeight [Fintype V] (n : V → ℕ) : ℕ := Finset.univ.sup n

/-- Definitional unfolding of `maxWeight`. -/
theorem maxWeight_def [Fintype V] (n : V → ℕ) : maxWeight n = Finset.univ.sup n := by
  rw [maxWeight]

/-- Every vertex weight is bounded above by `maxWeight n`. -/
theorem le_maxWeight [Fintype V] (n : V → ℕ) (v : V) : n v ≤ maxWeight n :=
  Finset.le_sup (f := n) (Finset.mem_univ v)

/-- Cast version of `le_maxWeight` in `ℤ`. -/
theorem natCast_le_maxWeight [Fintype V] (n : V → ℕ) (v : V) :
    (n v : ℤ) ≤ (maxWeight n : ℤ) :=
  Int.ofNat_le.mpr (le_maxWeight n v)

/-- If some vertex has strictly positive weight, `maxWeight n` is strictly positive. -/
theorem maxWeight_pos_of_exists_pos [Fintype V] {n : V → ℕ} (h : ∃ v, 0 < n v) :
    0 < maxWeight n := by
  obtain ⟨v, hv⟩ := h; exact lt_of_lt_of_le hv (le_maxWeight n v)

/-- Directed edges `(m, v)` of the quotient Cayley $1$-skeleton whose endpoints `m` and `m + n v`
both lie in `[a, b]`. -/
abbrev SlabEdge (n : V → ℕ) (a b : ℤ) : Type _ :=
  { p : ℤ × V // a ≤ p.1 ∧ p.1 + (n p.2 : ℤ) ≤ b }

/-- Helper constructor for `SlabEdge` from `(m, v)` and endpoint bounds. -/
@[expose] def mkSlabEdge {n : V → ℕ} {a b : ℤ} (m : ℤ) (v : V) (hlo : a ≤ m)
    (hhi : m + (n v : ℤ) ≤ b) : SlabEdge n a b :=
  ⟨(m, v), hlo, hhi⟩

@[simp, grind =] theorem mkSlabEdge_val {n : V → ℕ} {a b : ℤ} (m : ℤ) (v : V) (hlo : a ≤ m)
    (hhi : m + (n v : ℤ) ≤ b) : (mkSlabEdge m v hlo hhi).1 = (m, v) := by rw [mkSlabEdge]

/-- When `V` is finite, `SlabEdge n a b` is finite for every interval `[a, b]`. -/
scoped instance instFiniteSlabEdge [Finite V] (n : V → ℕ) (a b : ℤ) : Finite (SlabEdge n a b) := by
  refine Finite.of_injective
    (fun e : SlabEdge n a b ↦
      ((⟨e.1.1, Finset.mem_Icc.mpr ⟨e.2.1, by have := e.2.2; omega⟩⟩ : Finset.Icc a b), e.1.2))
    fun e₁ e₂ h ↦ Subtype.ext (Prod.ext
      (congrArg (fun q : Finset.Icc a b × V ↦ (q.1 : ℤ)) h)
      (congrArg (fun q : Finset.Icc a b × V ↦ q.2) h))

/-- Inclusion of slab edges under enlarging `[a, b]` to `[a', b']`. -/
@[expose] def slabEdgeIncl {n : V → ℕ} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b')
    (e : SlabEdge n a b) : SlabEdge n a' b' :=
  ⟨e.1, le_trans ha e.2.1, le_trans e.2.2 hb⟩

@[simp, grind =] theorem slabEdgeIncl_val {n : V → ℕ} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b')
    (e : SlabEdge n a b) : (slabEdgeIncl ha hb e).1 = e.1 := by rw [slabEdgeIncl]

@[simp, grind =] theorem slabEdgeIncl_mkSlabEdge {n : V → ℕ} {a b a' b' : ℤ}
    (ha : a' ≤ a) (hb : b ≤ b') (m : ℤ) (v : V) (hlo : a ≤ m) (hhi : m + (n v : ℤ) ≤ b) :
    slabEdgeIncl ha hb (mkSlabEdge m v hlo hhi) =
      mkSlabEdge m v (le_trans ha hlo) (le_trans hhi hb) := by
  apply Subtype.ext; rw [slabEdgeIncl_val, mkSlabEdge_val, mkSlabEdge_val]

/-- Free-group homomorphism induced by `slabEdgeIncl`. -/
@[expose] def slabInclFG {n : V → ℕ} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    FreeGroup (SlabEdge n a b) →* FreeGroup (SlabEdge n a' b') :=
  FreeGroup.map (slabEdgeIncl ha hb)

@[simp, grind =] theorem slabInclFG_of {n : V → ℕ} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b')
    (e : SlabEdge n a b) :
    slabInclFG ha hb (FreeGroup.of e) = FreeGroup.of (slabEdgeIncl ha hb e) := by
  rw [slabInclFG, FreeGroup.map.of]

/-- Functoriality of `slabInclFG` under nested intervals. -/
theorem slabInclFG_comp {n : V → ℕ} {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (ha₁ : a₂ ≤ a₁) (hb₁ : b₁ ≤ b₂) (ha₂ : a₃ ≤ a₂) (hb₂ : b₂ ≤ b₃) :
    (slabInclFG ha₂ hb₂).comp (slabInclFG ha₁ hb₁) =
      slabInclFG (n := n) (le_trans ha₂ ha₁) (le_trans hb₁ hb₂) := by
  apply FreeGroup.ext_hom; intro e
  rw [MonoidHom.comp_apply, slabInclFG_of, slabInclFG_of, slabInclFG_of]
  exact congrArg FreeGroup.of (Subtype.ext (by simp))

/-- Forgetful map from `FreeGroup (SlabEdge n a b)` to `FreeGroup (ℤ × V)`. -/
@[expose] def slabToInfFG {n : V → ℕ} {a b : ℤ} :
    FreeGroup (SlabEdge n a b) →* FreeGroup (ℤ × V) :=
  FreeGroup.map Subtype.val

@[simp, grind =] theorem slabToInfFG_of {n : V → ℕ} {a b : ℤ} (e : SlabEdge n a b) :
    slabToInfFG (FreeGroup.of e) = FreeGroup.of e.1 := by rw [slabToInfFG, FreeGroup.map.of]

@[simp] theorem slabToInfFG_slabInclFG {n : V → ℕ} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b')
    (w : FreeGroup (SlabEdge n a b)) :
    slabToInfFG (slabInclFG ha hb w) = slabToInfFG w := by
  have hc : slabToInfFG.comp (slabInclFG (n := n) ha hb) = slabToInfFG := by
    apply FreeGroup.ext_hom; intro e; simp
  exact DFunLike.congr_fun hc w

/-- Commutator $2$-cell boundary word at base height `m` inside `FreeGroup (SlabEdge n a b)`. -/
@[expose] def slabSquareWord {n : V → ℕ} {a b : ℤ} (m : ℤ) (u v : V) (hlo : a ≤ m)
    (hhi : m + (n u : ℤ) + (n v : ℤ) ≤ b) : FreeGroup (SlabEdge n a b) :=
  FreeGroup.of (mkSlabEdge m u hlo (by omega)) *
    FreeGroup.of (mkSlabEdge (m + (n u : ℤ)) v (by omega) hhi) *
    (FreeGroup.of (mkSlabEdge (m + (n v : ℤ)) u (by omega) (by omega)))⁻¹ *
    (FreeGroup.of (mkSlabEdge m v hlo (by omega)))⁻¹

/-- Definitional unfolding of `slabSquareWord`. -/
theorem slabSquareWord_def {n : V → ℕ} {a b : ℤ} (m : ℤ) (u v : V) (hlo : a ≤ m)
    (hhi : m + (n u : ℤ) + (n v : ℤ) ≤ b) :
    slabSquareWord (n := n) (a := a) (b := b) m u v hlo hhi =
      FreeGroup.of (mkSlabEdge m u hlo (by omega)) *
        FreeGroup.of (mkSlabEdge (m + (n u : ℤ)) v (by omega) hhi) *
        (FreeGroup.of (mkSlabEdge (m + (n v : ℤ)) u (by omega) (by omega)))⁻¹ *
        (FreeGroup.of (mkSlabEdge m v hlo (by omega)))⁻¹ := by rw [slabSquareWord]

/-- Commutator $2$-cell boundary word at base height `m` in the infinite $1$-skeleton `ℤ × V`. -/
@[expose] def infSquareWord (n : V → ℕ) (m : ℤ) (u v : V) : FreeGroup (ℤ × V) :=
  FreeGroup.of (m, u) * FreeGroup.of (m + (n u : ℤ), v) *
    (FreeGroup.of (m + (n v : ℤ), u))⁻¹ * (FreeGroup.of (m, v))⁻¹

/-- Definitional unfolding of `infSquareWord`. -/
theorem infSquareWord_def (n : V → ℕ) (m : ℤ) (u v : V) :
    infSquareWord n m u v =
      FreeGroup.of (m, u) * FreeGroup.of (m + (n u : ℤ), v) *
        (FreeGroup.of (m + (n v : ℤ), u))⁻¹ * (FreeGroup.of (m, v))⁻¹ := by rw [infSquareWord]

@[simp, grind =] theorem slabInclFG_slabSquareWord {n : V → ℕ} {a b a' b' : ℤ}
    (ha : a' ≤ a) (hb : b ≤ b') (m : ℤ) (u v : V) (hlo : a ≤ m)
    (hhi : m + (n u : ℤ) + (n v : ℤ) ≤ b) :
    slabInclFG ha hb (slabSquareWord m u v hlo hhi) =
      slabSquareWord m u v (le_trans ha hlo) (le_trans hhi hb) := by simp [slabSquareWord_def]

@[simp, grind =] theorem slabToInfFG_slabSquareWord {n : V → ℕ} {a b : ℤ} (m : ℤ) (u v : V)
    (hlo : a ≤ m) (hhi : m + (n u : ℤ) + (n v : ℤ) ≤ b) :
    slabToInfFG (slabSquareWord (n := n) (a := a) (b := b) m u v hlo hhi) =
      infSquareWord n m u v := by simp [slabSquareWord_def, infSquareWord_def]

/-- Inverse of `slabSquareWord` swaps `u` and `v`. -/
theorem inv_slabSquareWord {n : V → ℕ} {a b : ℤ} (m : ℤ) (u v : V) (hlo : a ≤ m)
    (hhi : m + (n u : ℤ) + (n v : ℤ) ≤ b) :
    (slabSquareWord (n := n) (a := a) (b := b) m u v hlo hhi)⁻¹ =
      slabSquareWord m v u hlo (by omega) := by
  simp only [slabSquareWord_def]; group

private lemma reidemeisterRewrite_commutator_zero (n : V → ℕ) (u v : V) :
    reidemeisterRewrite (fun x ↦ (n x : ℤ)) [(u, true), (v, true), (u, false), (v, false)] =
      infSquareWord n 0 u v := by
  have hmk_t : ∀ (p : ℤ × V) (w : TauCeti.PresentationWord (ℤ × V)),
      FreeGroup.mk ((p, true) :: w) = FreeGroup.of p * FreeGroup.mk w := fun p w ↦ by
    change FreeGroup.mk ([(p, true)] ++ w) = _; rw [← FreeGroup.mul_mk]; rfl
  have hmk_f : ∀ (p : ℤ × V) (w : TauCeti.PresentationWord (ℤ × V)),
      FreeGroup.mk ((p, false) :: w) = (FreeGroup.of p)⁻¹ * FreeGroup.mk w := fun p w ↦ by
    change FreeGroup.mk ([(p, false)] ++ w) = _; rw [← FreeGroup.mul_mk]
    simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  rw [reidemeisterRewrite_def]
  simp only [TauCeti.Schreier.rewrite_cons_true, TauCeti.Schreier.rewrite_cons_false,
    TauCeti.Schreier.rewrite_nil, charPerm_apply, charPerm_symm_apply, zero_add]
  rw [hmk_t, hmk_t, hmk_f, hmk_f, ← FreeGroup.one_eq_mk]
  have hsub : (n u : ℤ) + (n v : ℤ) - (n u : ℤ) = (n v : ℤ) := by omega
  have hsub2 : (n v : ℤ) - (n v : ℤ) = 0 := by omega
  simp only [mul_one, hsub, hsub2, infSquareWord_def, zero_add]; group

/-- Rewriting `g * [u, v] * g⁻¹` under `reidemeisterRewriteFG` yields a conjugate of
`infSquareWord n m u v`, where `m` is the character height of `g`. -/
theorem reidemeisterRewriteFG_commutator_shift (n : V → ℕ) {g : FreeGroup V} {m : ℤ}
    (hg : charLift (fun v ↦ (n v : ℤ)) g = Multiplicative.ofAdd m) (u v : V) :
    reidemeisterRewriteFG (fun v ↦ (n v : ℤ))
        (g * (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) * g⁻¹) =
      reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) g * infSquareWord n m u v *
        (reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) g)⁻¹ := by
  classical
  set nZ : V → ℤ := fun x ↦ (n x : ℤ)
  let cw : TauCeti.PresentationWord V := [(u, true), (v, true), (u, false), (v, false)]
  have hcw_mk : FreeGroup.mk cw =
      FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹ := by
    change FreeGroup.mk ([(u, true)] ++ [(v, true)] ++ [(u, false)] ++ [(v, false)]) = _
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
    simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  have hcw_ker : charLift nZ (FreeGroup.mk cw) = 1 := by
    rw [hcw_mk, map_mul, map_mul, map_mul, map_inv, map_inv, charLift_of, charLift_of,
      mul_comm (Multiplicative.ofAdd (nZ u)) (Multiplicative.ofAdd (nZ v))]; group
  have hwg : FreeGroup.mk g.toWord = g := FreeGroup.mk_toWord
  have hword : FreeGroup.mk (g.toWord ++ cw ++ FreeGroup.invRev g.toWord) =
      g * (FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) * g⁻¹ := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, hwg, hcw_mk]
  rw [← hword, reidemeisterRewriteFG_mk, reidemeisterRewrite_append, reidemeisterRewrite_append]
  have h1 : Multiplicative.toAdd (charLift nZ (FreeGroup.mk (g.toWord ++ cw))) = m := by
    rw [← FreeGroup.mul_mk, map_mul, hwg, hg, hcw_ker, mul_one, toAdd_ofAdd]
  have h2 : Multiplicative.toAdd (charLift nZ (FreeGroup.mk g.toWord)) = m := by
    rw [hwg, hg, toAdd_ofAdd]
  rw [h1, h2, reidemeisterRewrite_invRev, h2]
  have hcancel : ∀ x : FreeGroup (ℤ × V),
      FreeGroup.map (fun p : ℤ × V ↦ (m + p.1, p.2))
        (FreeGroup.map (fun p : ℤ × V ↦ (-m + p.1, p.2)) x) = x := fun x ↦ by
    have hc : (FreeGroup.map (fun p : ℤ × V ↦ (m + p.1, p.2))).comp
        (FreeGroup.map (fun p : ℤ × V ↦ (-m + p.1, p.2))) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom; intro ⟨a, b⟩; simp
    exact DFunLike.congr_fun hc x
  rw [hcancel, reidemeisterRewrite_commutator_zero]
  have hmap : FreeGroup.map (fun p : ℤ × V ↦ (m + p.1, p.2)) (infSquareWord n 0 u v) =
      infSquareWord n m u v := by simp [infSquareWord_def]
  rw [hmap, ← reidemeisterRewriteFG_mk, hwg]

end SlabDefs

/-! ### 2. Greedy step-reordering connectivity and base spanning tree -/

section GreedyAndBaseTree
variable {V : Type*}

/-- Signed weight shift of a single presentation letter `(v, s)`. -/
def stepDelta (n : V → ℕ) (l : V × Bool) : ℤ := if l.2 then (n l.1 : ℤ) else -(n l.1 : ℤ)

/-- An undirected path in `SlabEdge n a b` from height `x` to height `y`. -/
inductive SlabPath (n : V → ℕ) (a b : ℤ) : ℤ → ℤ → Type _
  /-- Trivial zero-step path at height `x`. -/
  | nil (x : ℤ) : SlabPath n a b x x
  /-- Forward step along `e : SlabEdge n a b` from `e.1.1` to `e.1.1 + n e.1.2`. -/
  | consFwd {z : ℤ} (e : SlabEdge n a b) (p : SlabPath n a b (e.1.1 + (n e.1.2 : ℤ)) z) :
      SlabPath n a b e.1.1 z
  /-- Backward step along `e : SlabEdge n a b` from `e.1.1 + n e.1.2` to `e.1.1`. -/
  | consBwd {z : ℤ} (e : SlabEdge n a b) (p : SlabPath n a b e.1.1 z) :
      SlabPath n a b (e.1.1 + (n e.1.2 : ℤ)) z

/-- Copy a `SlabPath` along equalities of endpoints. -/
def SlabPath.copy {n : V → ℕ} {a b x x' y y' : ℤ} (p : SlabPath n a b x y)
    (hx : x = x') (hy : y = y') : SlabPath n a b x' y' := hx ▸ hy ▸ p

/-- Enlarge the ambient interval `[a, b]` of a `SlabPath` to `[a', b']`. -/
def SlabPath.incl {n : V → ℕ} {a b a' b' x y : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    SlabPath n a b x y → SlabPath n a' b' x y
  | .nil x => .nil x
  | .consFwd e p => .consFwd (slabEdgeIncl ha hb e) (p.incl ha hb)
  | .consBwd e p => .consBwd (slabEdgeIncl ha hb e) (p.incl ha hb)

/-- Concatenation of two `SlabPath`s with matching middle height. -/
def SlabPath.append {n : V → ℕ} {a b x y z : ℤ} :
    SlabPath n a b x y → SlabPath n a b y z → SlabPath n a b x z
  | .nil _, q => q
  | .consFwd e p, q => .consFwd e (p.append q)
  | .consBwd e p, q => .consBwd e (p.append q)

private lemma exists_split_mem {α : Type*} {l : List α} {p : α → Prop} (h : ∃ x ∈ l, p x) :
    ∃ (l₁ l₂ : List α) (x : α), p x ∧ l = l₁ ++ x :: l₂ := by
  induction l with
  | nil => obtain ⟨_, hx, _⟩ := h; exact (List.not_mem_nil hx).elim
  | cons a t ih =>
    by_cases ha : p a
    · exact ⟨[], t, a, ha, rfl⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact (ha hpx).elim
      · obtain ⟨l₁, l₂, y, hpy, ht⟩ := ih ⟨x, hxt, hpx⟩
        exact ⟨a :: l₁, l₂, y, hpy, by rw [ht]; rfl⟩

private lemma slabPath_prepend_step {n : V → ℕ} {a b x z : ℤ} (l : V × Bool)
    (hx : a ≤ x ∧ x ≤ b) (hx' : a ≤ x + stepDelta n l ∧ x + stepDelta n l ≤ b)
    (p : SlabPath n a b (x + stepDelta n l) z) : Nonempty (SlabPath n a b x z) := by
  rcases l with ⟨v, s⟩; cases s
  · change _ ≤ x + -(n v : ℤ) ∧ _ at hx'; change SlabPath n a b (x + -(n v : ℤ)) z at p
    exact ⟨(SlabPath.consBwd (mkSlabEdge (x + -(n v : ℤ)) v hx'.1 (by omega)) p).copy
      (by dsimp [mkSlabEdge]; omega) rfl⟩
  · change _ ≤ x + (n v : ℤ) ∧ _ at hx'; change SlabPath n a b (x + (n v : ℤ)) z at p
    exact ⟨SlabPath.consFwd (mkSlabEdge x v hx.1 hx'.2) p⟩

private lemma list_sum_nonpos {L : List ℤ} (h : ∀ x ∈ L, x ≤ 0) : L.sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    omega

private lemma greedy_reorder_slabPath (n : V → ℕ) {M c : ℤ} (hM : ∀ v, (n v : ℤ) ≤ M) :
    ∀ (k : ℕ) (L : List (V × Bool)), L.length = k → ∀ x : ℤ, c ≤ x → x ≤ c + 2 * M →
      c ≤ x + (L.map (stepDelta n)).sum → x + (L.map (stepDelta n)).sum ≤ c + 2 * M →
      Nonempty (SlabPath n c (c + 2 * M) x (x + (L.map (stepDelta n)).sum)) := by
  intro k; induction k with
  | zero =>
    intro L hlen x _ _ _ _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; exact ⟨(SlabPath.nil x).copy rfl (by simp)⟩
  | succ k ih =>
    intro L hlen x hx_lo hx_hi hy_lo hy_hi
    have hstep_bdd : ∀ l : V × Bool, -M ≤ stepDelta n l ∧ stepDelta n l ≤ M := by
      rintro ⟨v, s⟩; have := hM v; cases s <;> dsimp [stepDelta] <;> omega
    by_cases hmid : x ≤ c + M
    · by_cases hpos : ∃ l ∈ L, 0 < stepDelta n l
      · obtain ⟨L₁, L₂, l, hl_pos, rfl⟩ := exists_split_mem hpos
        have := hstep_bdd l
        have hsum : x + ((L₁ ++ l :: L₂).map (stepDelta n)).sum =
            (x + stepDelta n l) + ((L₁ ++ L₂).map (stepDelta n)).sum := by
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        have hlen' : (L₁ ++ L₂).length = k := by
          simp only [List.length_append, List.length_cons] at hlen ⊢; omega
        obtain ⟨p₂⟩ := ih (L₁ ++ L₂) hlen' (x + stepDelta n l) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨p⟩ := slabPath_prepend_step l ⟨hx_lo, hx_hi⟩ ⟨by omega, by omega⟩ p₂
        exact ⟨p.copy rfl hsum.symm⟩
      · cases L with
        | nil => simp at hlen
        | cons l L' =>
          have hnp : ∀ z ∈ l :: L', stepDelta n z ≤ 0 := fun z hz ↦ by
            by_contra hgt; exact hpos ⟨z, hz, by omega⟩
          have := hnp l (List.mem_cons_self ..)
          have : (L'.map (stepDelta n)).sum ≤ 0 := list_sum_nonpos fun d hd ↦ by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd; exact hnp z (List.mem_cons_of_mem l hz)
          simp only [List.map_cons, List.sum_cons] at hy_lo hy_hi ⊢
          have hlen' : L'.length = k := by simp only [List.length_cons] at hlen; omega
          obtain ⟨p₂⟩ := ih L' hlen' (x + stepDelta n l) (by omega) (by omega)
            (by omega) (by omega)
          obtain ⟨p⟩ := slabPath_prepend_step l ⟨hx_lo, hx_hi⟩ ⟨by omega, by omega⟩ p₂
          exact ⟨p.copy rfl (by omega)⟩
    · by_cases hneg : ∃ l ∈ L, stepDelta n l < 0
      · obtain ⟨L₁, L₂, l, hl_neg, rfl⟩ := exists_split_mem hneg
        have := hstep_bdd l
        have hsum : x + ((L₁ ++ l :: L₂).map (stepDelta n)).sum =
            (x + stepDelta n l) + ((L₁ ++ L₂).map (stepDelta n)).sum := by
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        have hlen' : (L₁ ++ L₂).length = k := by
          simp only [List.length_append, List.length_cons] at hlen ⊢; omega
        obtain ⟨p₂⟩ := ih (L₁ ++ L₂) hlen' (x + stepDelta n l) (by omega) (by omega)
          (by omega) (by omega)
        obtain ⟨p⟩ := slabPath_prepend_step l ⟨hx_lo, hx_hi⟩ ⟨by omega, by omega⟩ p₂
        exact ⟨p.copy rfl hsum.symm⟩
      · cases L with
        | nil => simp at hlen
        | cons l L' =>
          have hnn : ∀ z ∈ l :: L', 0 ≤ stepDelta n z := fun z hz ↦ by
            by_contra hlt; exact hneg ⟨z, hz, by omega⟩
          have := hnn l (List.mem_cons_self ..)
          have : 0 ≤ (L'.map (stepDelta n)).sum := List.sum_nonneg fun d hd ↦ by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd; exact hnn z (List.mem_cons_of_mem l hz)
          simp only [List.map_cons, List.sum_cons] at hy_lo hy_hi ⊢
          have hlen' : L'.length = k := by simp only [List.length_cons] at hlen; omega
          obtain ⟨p₂⟩ := ih L' hlen' (x + stepDelta n l) (by omega) (by omega)
            (by omega) (by omega)
          obtain ⟨p⟩ := slabPath_prepend_step l ⟨hx_lo, hx_hi⟩ ⟨by omega, by omega⟩ p₂
          exact ⟨p.copy rfl (by omega)⟩

private lemma charLift_mk_eq_ofAdd_sum_stepDelta (n : V → ℕ) (w : TauCeti.PresentationWord V) :
    charLift (fun v ↦ (n v : ℤ)) (FreeGroup.mk w) =
      Multiplicative.ofAdd (w.map (stepDelta n)).sum := by
  induction w with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, List.map_nil, List.sum_nil, ofAdd_zero]
  | cons l w ih =>
    rcases l with ⟨v, s⟩
    have hcons : FreeGroup.mk ((v, s) :: w) =
        (if s then FreeGroup.of v else (FreeGroup.of v)⁻¹) * FreeGroup.mk w := by
      change FreeGroup.mk ([(v, s)] ++ w) = _; rw [← FreeGroup.mul_mk]
      cases s <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    rw [hcons, map_mul, ih, List.map_cons, List.sum_cons, ofAdd_add]; congr 1
    cases s <;> simp [stepDelta, charLift_of]

private lemma sum_flatten_replicate_stepDelta [DecidableEq V] (n : V → ℕ) (g : FreeGroup V)
    (hg : charLift (fun v ↦ (n v : ℤ)) g = Multiplicative.ofAdd 1) (d : ℤ) :
    (((List.replicate d.natAbs
      (if 0 ≤ d then g.toWord else FreeGroup.invRev g.toWord)).flatten).map
      (stepDelta n)).sum = d := by
  let baseW : TauCeti.PresentationWord V :=
    if 0 ≤ d then g.toWord else FreeGroup.invRev g.toWord
  have hbase_sum : (baseW.map (stepDelta n)).sum = if 0 ≤ d then 1 else -1 := by
    have hmk := charLift_mk_eq_ofAdd_sum_stepDelta n baseW
    by_cases hd : 0 ≤ d
    · have hb : baseW = g.toWord := ite_eq_left hd
      rw [hb, FreeGroup.mk_toWord, hg] at hmk; rw [hb, ite_eq_left hd]
      exact Multiplicative.ofAdd.injective hmk.symm
    · have hb : baseW = FreeGroup.invRev g.toWord := ite_eq_right hd
      rw [hb, ← FreeGroup.inv_mk, FreeGroup.mk_toWord, map_inv, hg, ← ofAdd_neg] at hmk
      rw [hb, ite_eq_right hd]; exact Multiplicative.ofAdd.injective hmk.symm
  change (((List.replicate d.natAbs baseW).flatten).map (stepDelta n)).sum = d
  rw [List.map_flatten, List.sum_flatten, List.map_replicate, List.map_replicate,
    List.sum_replicate, hbase_sum, nsmul_eq_mul]
  cases d with
  | ofNat k => simp
  | negSucc k =>
    rw [ite_eq_right (by omega : ¬ (0 ≤ Int.negSucc k))]; simp only [Int.natAbs_negSucc]; omega

/-- Greedy slab connectivity on `[0, 3 * maxWeight n]`: whenever `charLift` hits `1`, every pair
of heights in `[0, 3 * maxWeight n]` is connected by a `SlabPath` inside `SlabEdge n 0 (3 * M)`. -/
theorem exists_slab_path [Fintype V] (n : V → ℕ)
    (hsurj : ∃ g : FreeGroup V, charLift (fun v ↦ (n v : ℤ)) g = Multiplicative.ofAdd 1)
    {x y : ℤ} (hx : 0 ≤ x ∧ x ≤ 3 * (maxWeight n : ℤ))
    (hy : 0 ≤ y ∧ y ≤ 3 * (maxWeight n : ℤ)) :
    Nonempty (SlabPath n 0 (3 * (maxWeight n : ℤ)) x y) := by
  classical
  set M : ℤ := (maxWeight n : ℤ); obtain ⟨g, hg⟩ := hsurj
  have hM_pos : 0 < M := by
    by_contra hle
    have h0 : ∀ v, n v = 0 := fun v ↦ by have := natCast_le_maxWeight n v; omega
    have hg0 : charLift (fun v ↦ (n v : ℤ)) g = 1 := by
      have hc : charLift (fun v ↦ (n v : ℤ)) = 1 := by
        apply FreeGroup.ext_hom; intro v; simp [h0 v]
      rw [hc]; rfl
    rw [hg0] at hg; exact absurd (Multiplicative.toAdd.congr_arg hg) (by decide)
  have hwin : ∀ (c u w : ℤ), 0 ≤ c → c + 2 * M ≤ 3 * M →
      c ≤ u → u ≤ c + 2 * M → c ≤ w → w ≤ c + 2 * M → Nonempty (SlabPath n 0 (3 * M) u w) := by
    intro c u w hc0 hc3 hu1 hu2 hw1 hw2
    let d : ℤ := w - u
    let L :=
      (List.replicate d.natAbs (if 0 ≤ d then g.toWord else FreeGroup.invRev g.toWord)).flatten
    have hL : (L.map (stepDelta n)).sum = d := sum_flatten_replicate_stepDelta n g hg d
    obtain ⟨p⟩ := greedy_reorder_slabPath (c := c) n (natCast_le_maxWeight n) L.length L rfl u
      hu1 hu2 (by rw [hL]; dsimp [d]; omega) (by rw [hL]; dsimp [d]; omega)
    exact ⟨(p.incl hc0 hc3).copy rfl (by rw [hL]; dsimp [d]; omega)⟩
  obtain ⟨hx_lo, hx_hi⟩ := hx; obtain ⟨hy_lo, hy_hi⟩ := hy
  by_cases hx2 : x ≤ 2 * M
  · by_cases hy2 : y ≤ 2 * M
    · exact hwin 0 x y (le_refl 0) (by omega) hx_lo (by omega) hy_lo (by omega)
    · obtain ⟨p₁⟩ := hwin 0 x M (le_refl 0) (by omega) hx_lo (by omega) (by omega) (by omega)
      obtain ⟨p₂⟩ := hwin M M y (by omega) (by omega) (le_refl M) (by omega) (by omega) (by omega)
      exact ⟨p₁.append p₂⟩
  · by_cases hy2 : y ≤ 2 * M
    · obtain ⟨p₁⟩ := hwin M x M (by omega) (by omega) (by omega) (by omega) (le_refl M) (by omega)
      obtain ⟨p₂⟩ := hwin 0 M y (le_refl 0) (by omega) (by omega) (by omega) hy_lo (by omega)
      exact ⟨p₁.append p₂⟩
    · exact hwin M x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private structure PartialSlabTree (n : V → ℕ) (M : ℤ) where
  verts : Finset ℤ
  edges : Set (SlabEdge n 0 (3 * M))
  edges_finite : edges.Finite
  verts_subset : verts ⊆ Finset.Icc 0 (3 * M)
  zero_mem : (0 : ℤ) ∈ verts
  word : ℤ → FreeGroup V
  word_zero : word 0 = 1
  charLift_word : ∀ m ∈ verts, charLift (fun v ↦ (n v : ℤ)) (word m) = Multiplicative.ofAdd m
  rewrite_word : ∀ m ∈ verts, ∃ w : FreeGroup (SlabEdge n 0 (3 * M)),
    w ∈ Subgroup.closure (FreeGroup.of '' edges) ∧
      slabToInfFG w = reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) (word m)
  edge_endpoints : ∀ e ∈ edges, e.1.1 ∈ verts ∧ e.1.1 + (n e.1.2 : ℤ) ∈ verts
  edge_word : ∀ e ∈ edges, word e.1.1 * FreeGroup.of e.1.2 * (word (e.1.1 + (n e.1.2 : ℤ)))⁻¹ = 1

private lemma first_crossing_edge {n : V → ℕ} {M x y : ℤ} {S : Finset ℤ}
    (p : SlabPath n 0 (3 * M) x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ (u w : ℤ) (e : SlabEdge n 0 (3 * M)) (dir : Bool),
      u ∈ S ∧ w ∉ S ∧ w ∈ Finset.Icc 0 (3 * M) ∧
        ((dir = true ∧ e.1.1 = u ∧ u + (n e.1.2 : ℤ) = w) ∨
          (dir = false ∧ e.1.1 = w ∧ w + (n e.1.2 : ℤ) = u)) := by
  induction p with
  | nil _ => exact (hy hx).elim
  | @consFwd z e q ih =>
    by_cases hnext : e.1.1 + (n e.1.2 : ℤ) ∈ S
    · exact ih hnext hy
    · exact ⟨e.1.1, e.1.1 + (n e.1.2 : ℤ), e, true, hx, hnext,
        Finset.mem_Icc.mpr ⟨by have := e.2.1; omega, e.2.2⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | @consBwd z e q ih =>
    by_cases hnext : e.1.1 ∈ S
    · exact ih hnext hy
    · exact ⟨e.1.1 + (n e.1.2 : ℤ), e.1.1, e, false, hx, hnext,
        Finset.mem_Icc.mpr ⟨e.2.1, by have := e.2.2; omega⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩

private lemma reidemeisterRewriteFG_mul_of (n : V → ℕ) {g : FreeGroup V} {m : ℤ}
    (hg : charLift (fun v ↦ (n v : ℤ)) g = Multiplicative.ofAdd m) (v : V) :
    reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) (g * FreeGroup.of v) =
      reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) g * FreeGroup.of (m, v) := by
  classical
  have hwg : FreeGroup.mk g.toWord = g := FreeGroup.mk_toWord
  have hword : FreeGroup.mk (g.toWord ++ [(v, true)]) = g * FreeGroup.of v := by
    rw [← FreeGroup.mul_mk, hwg]; rfl
  rw [← hword, reidemeisterRewriteFG_mk, reidemeisterRewrite_append, hwg, hg, toAdd_ofAdd,
    reidemeisterRewrite_singleton_true, FreeGroup.map.of, add_zero, ← reidemeisterRewriteFG_mk, hwg]

private lemma reidemeisterRewriteFG_mul_inv_of (n : V → ℕ) {g : FreeGroup V} {m : ℤ}
    (hg : charLift (fun v ↦ (n v : ℤ)) g = Multiplicative.ofAdd m) (v : V) :
    reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) (g * (FreeGroup.of v)⁻¹) =
      reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) g * (FreeGroup.of (m - (n v : ℤ), v))⁻¹ := by
  classical
  have hwg : FreeGroup.mk g.toWord = g := FreeGroup.mk_toWord
  have hmk_inv : FreeGroup.mk [(v, false)] = (FreeGroup.of v)⁻¹ := by
    simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  have hword : FreeGroup.mk (g.toWord ++ [(v, false)]) = g * (FreeGroup.of v)⁻¹ := by
    rw [← FreeGroup.mul_mk, hwg, hmk_inv]
  rw [← hword, reidemeisterRewriteFG_mk, reidemeisterRewrite_append, hwg, hg, toAdd_ofAdd,
    reidemeisterRewrite_singleton_false, map_inv, FreeGroup.map.of, ← reidemeisterRewriteFG_mk,
    hwg]
  exact congrArg (fun p : ℤ × V ↦ _ * (FreeGroup.of p)⁻¹) (Prod.ext (by omega) rfl)

/-- Rooted spanning tree data on the base slab `[0, 3 * maxWeight n]`. -/
structure BaseSlabTree [Fintype V] (n : V → ℕ) where
  /-- Finite set of tree edges in `SlabEdge n 0 (3 * maxWeight n)`. -/
  edges : Set (SlabEdge n 0 (3 * (maxWeight n : ℤ)))
  /-- Finiteness of `edges`. -/
  edges_finite : edges.Finite
  /-- Tree word in `FreeGroup V` reaching each height `m ∈ [0, 3 * maxWeight n]`. -/
  word : ℤ → FreeGroup V
  /-- Trivial word at basepoint `0`. -/
  word_zero : word 0 = 1
  /-- Character height of `word m` is `m` for every `m ∈ [0, 3 * maxWeight n]`. -/
  charLift_word : ∀ {m : ℤ}, 0 ≤ m → m ≤ 3 * (maxWeight n : ℤ) →
    charLift (fun v ↦ (n v : ℤ)) (word m) = Multiplicative.ofAdd m
  /-- Rewriting `word m` lifts to an element in the subgroup generated by `edges`. -/
  rewrite_word : ∀ {m : ℤ}, 0 ≤ m → m ≤ 3 * (maxWeight n : ℤ) →
    ∃ w : FreeGroup (SlabEdge n 0 (3 * (maxWeight n : ℤ))),
      w ∈ Subgroup.closure (FreeGroup.of '' edges) ∧
        slabToInfFG w = reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) (word m)
  /-- Tree-edge telescoping identity in `FreeGroup V` for every edge of the base tree. -/
  edge_word : ∀ e ∈ edges,
    word e.1.1 * FreeGroup.of e.1.2 * (word (e.1.1 + (n e.1.2 : ℤ)))⁻¹ = 1

/-- Existence of a rooted spanning tree `BaseSlabTree n` on `[0, 3 * maxWeight n]` whenever
`charLift` hits `1`. -/
theorem exists_baseSlabTree [Fintype V] (n : V → ℕ)
    (hsurj : ∃ g : FreeGroup V, charLift (fun v ↦ (n v : ℤ)) g = Multiplicative.ofAdd 1) :
    Nonempty (BaseSlabTree n) := by
  classical
  set M : ℤ := (maxWeight n : ℤ); let box : Finset ℤ := Finset.Icc 0 (3 * M)
  have h0_box : (0 : ℤ) ∈ box := Finset.mem_Icc.mpr ⟨le_refl 0, by positivity⟩
  have hinit : PartialSlabTree n M :=
    { verts := {0}
      edges := ∅
      edges_finite := Set.finite_empty
      verts_subset := Finset.singleton_subset_iff.mpr h0_box
      zero_mem := Finset.mem_singleton_self 0
      word := fun _ ↦ 1
      word_zero := rfl
      charLift_word := fun m hm ↦ by rw [Finset.mem_singleton.mp hm, map_one, ofAdd_zero]
      rewrite_word := fun _ _ ↦ ⟨1, one_mem _, by simp⟩
      edge_endpoints := fun _ he ↦ he.elim
      edge_word := fun _ he ↦ he.elim }
  have hgrow : ∀ r : ℕ, (∃ T : PartialSlabTree n M, box.card - T.verts.card ≤ r) →
      ∃ T : PartialSlabTree n M, box.card - T.verts.card ≤ 0 := by
    intro r; induction r with
    | zero => exact id
    | succ r ihr =>
      rintro ⟨T, _⟩
      by_cases hfull : box ⊆ T.verts
      · have heq : T.verts = box := Finset.Subset.antisymm T.verts_subset hfull
        exact ⟨T, by rw [heq]; omega⟩
      · obtain ⟨y, hy_box, hy_not⟩ := Finset.not_subset.mp hfull
        obtain ⟨hy_lo, hy_hi⟩ := Finset.mem_Icc.mp hy_box
        obtain ⟨p⟩ := exists_slab_path n hsurj ⟨le_refl 0, by positivity⟩ ⟨hy_lo, hy_hi⟩
        obtain ⟨u, w, e, dir, hu_mem, hw_not, hw_box, hstep⟩ :=
          first_crossing_edge p T.zero_mem hy_not
        have hw_ne_zero : w ≠ 0 := fun h0 ↦ hw_not (h0 ▸ T.zero_mem)
        have hu_ne_w : u ≠ w := fun h ↦ hw_not (h ▸ hu_mem)
        let newWord : FreeGroup V :=
          if dir then T.word u * FreeGroup.of e.1.2 else T.word u * (FreeGroup.of e.1.2)⁻¹
        obtain ⟨w_u, hw_u_mem, hw_u_eq⟩ := T.rewrite_word u hu_mem
        have hu_char := T.charLift_word u hu_mem
        have hnew_char : charLift (fun v ↦ (n v : ℤ)) newWord = Multiplicative.ofAdd w := by
          rcases hstep with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
          · simp [newWord, hu_char, ← ofAdd_add]
          · simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, hu_char, charLift_of,
              ← ofAdd_neg, ← ofAdd_add, newWord]; congr 1; omega
        have hnew_rew : ∃ w_e : FreeGroup (SlabEdge n 0 (3 * M)),
            w_e ∈ Subgroup.closure (FreeGroup.of '' insert e T.edges) ∧
              slabToInfFG w_e = reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) newWord := by
          have hw_u' : w_u ∈ Subgroup.closure (FreeGroup.of '' insert e T.edges) :=
            Subgroup.closure_mono (Set.image_mono (Set.subset_insert e T.edges)) hw_u_mem
          have he_m : FreeGroup.of e ∈ Subgroup.closure (FreeGroup.of '' insert e T.edges) :=
            Subgroup.subset_closure ⟨e, Set.mem_insert e T.edges, rfl⟩
          rcases hstep with ⟨rfl, he_fst, rfl⟩ | ⟨rfl, _, _⟩
          · refine ⟨w_u * FreeGroup.of e, mul_mem hw_u' he_m, ?_⟩
            simp only [↓reduceIte, map_mul, hw_u_eq, slabToInfFG_of, newWord,
              reidemeisterRewriteFG_mul_of n hu_char]
            have he_pair : e.1 = (u, e.1.2) := Prod.ext he_fst rfl
            rw [he_pair]
          · refine ⟨w_u * (FreeGroup.of e)⁻¹, mul_mem hw_u' (inv_mem he_m), ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, hw_u_eq, slabToInfFG_of,
              newWord, reidemeisterRewriteFG_mul_inv_of n hu_char]
            have he_pair : e.1 = (u - (n e.1.2 : ℤ), e.1.2) := Prod.ext (by omega) rfl
            rw [he_pair]
        let T' : PartialSlabTree n M :=
          { verts := insert w T.verts
            edges := insert e T.edges
            edges_finite := T.edges_finite.insert e
            verts_subset := Finset.insert_subset_iff.mpr ⟨hw_box, T.verts_subset⟩
            zero_mem := Finset.mem_insert_of_mem T.zero_mem
            word := fun m ↦ if m = w then newWord else T.word m
            word_zero := by simp [hw_ne_zero.symm, T.word_zero]
            charLift_word := fun m hm ↦ by
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · simp [hnew_char]
              · have hmw : m ≠ w := fun h ↦ hw_not (h ▸ hm')
                simp [hmw, T.charLift_word m hm']
            rewrite_word := fun m hm ↦ by
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · simpa using hnew_rew
              · have hmw : m ≠ w := fun h ↦ hw_not (h ▸ hm')
                obtain ⟨wm, hwm1, hwm2⟩ := T.rewrite_word m hm'
                exact ⟨wm,
                  Subgroup.closure_mono (Set.image_mono (Set.subset_insert e T.edges)) hwm1,
                  by simpa [hmw] using hwm2⟩
            edge_endpoints := fun e' he' ↦ by
              rcases Set.mem_insert_iff.mp he' with rfl | he_old
              · rcases hstep with ⟨_, he_fst, rfl⟩ | ⟨_, he_fst, hu_eq⟩
                · rw [he_fst]; exact ⟨Finset.mem_insert_of_mem hu_mem, Finset.mem_insert_self _ _⟩
                · rw [he_fst, hu_eq]
                  exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu_mem⟩
              · obtain ⟨h1, h2⟩ := T.edge_endpoints e' he_old
                exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
            edge_word := fun e' he' ↦ by
              rcases Set.mem_insert_iff.mp he' with rfl | he_old
              · rcases hstep with ⟨rfl, he_fst, rfl⟩ | ⟨rfl, he_fst, hu_eq⟩
                · rw [he_fst, ite_eq_right hu_ne_w, ite_eq_left rfl]; dsimp [newWord]; group
                · rw [he_fst, hu_eq, ite_eq_left rfl, ite_eq_right hu_ne_w]; dsimp [newWord]; group
              · obtain ⟨h1, h2⟩ := T.edge_endpoints e' he_old
                have hne1 : e'.1.1 ≠ w := fun h ↦ hw_not (h ▸ h1)
                have hne2 : e'.1.1 + (n e'.1.2 : ℤ) ≠ w := fun h ↦ hw_not (h ▸ h2)
                rw [ite_eq_right hne1, ite_eq_right hne2]; exact T.edge_word e' he_old }
        have hcard_T : T.verts.card < box.card := Finset.card_lt_card ⟨T.verts_subset, hfull⟩
        have hcard_T' : T'.verts.card = T.verts.card + 1 := Finset.card_insert_of_notMem hw_not
        exact ihr ⟨T', by omega⟩
  obtain ⟨T, hT⟩ := hgrow box.card ⟨hinit, Nat.sub_le _ _⟩
  have hsub_eq : T.verts = box := Finset.eq_of_subset_of_card_le T.verts_subset (by omega)
  exact ⟨{
    edges := T.edges
    edges_finite := T.edges_finite
    word := T.word
    word_zero := T.word_zero
    charLift_word := fun hlo hhi ↦
      T.charLift_word _ (by rw [hsub_eq]; exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
    rewrite_word := fun hlo hhi ↦
      T.rewrite_word _ (by rw [hsub_eq]; exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
    edge_word := T.edge_word }⟩

end GreedyAndBaseTree

/-! ### 3. Extended infinite spanning tree and infinite-slab presentation of `φ.ker` -/

section ExtendedTreeAndInfPresentation
variable {V : Type*}

/-- Extended spanning tree edges in `SlabEdge n a b` (for `a ≤ 0` and `3 * maxWeight n ≤ b`):
the base tree `T.edges` on `[0, 3 * M]`, upward shifts `(k - n u₀, u₀)` for `3 * M < k ≤ b`, and
downward shifts `(k, u₀)` for `a ≤ k < 0`. -/
@[expose] def slabTreeEdges [Fintype V] {n : V → ℕ} (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀)
    (a b : ℤ) (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) : Set (SlabEdge n a b) :=
  (slabEdgeIncl ha hb '' T.edges) ∪
    (Set.range fun k : { k : ℤ // 3 * (maxWeight n : ℤ) < k ∧ k ≤ b } ↦
      mkSlabEdge (k.1 - (n u₀ : ℤ)) u₀
        (by have := natCast_le_maxWeight n u₀; have := k.2.1; omega)
        (by have := k.2.2; omega)) ∪
    (Set.range fun k : { k : ℤ // a ≤ k ∧ k < 0 } ↦
      mkSlabEdge k.1 u₀ k.2.1 (by have := natCast_le_maxWeight n u₀; have := k.2.2; omega))

/-- Slab relators in `FreeGroup (SlabEdge n a b)` (for `a ≤ 0` and `3 * M ≤ b`):
chosen tree edges `slabTreeEdges` together with all commutator squares `slabSquareWord` for
adjacent vertices `Γ.Adj u v` fitting in `[a, b]`. -/
@[expose] def slabRelators [Fintype V] (Γ : SimpleGraph V) {n : V → ℕ} (T : BaseSlabTree n)
    (u₀ : V) (hu₀ : 0 < n u₀) (a b : ℤ) (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) :
    Set (FreeGroup (SlabEdge n a b)) :=
  (FreeGroup.of '' slabTreeEdges T u₀ hu₀ a b ha hb) ∪
    { w | ∃ (m : ℤ) (u v : V) (hlo : a ≤ m) (hhi : m + (n u : ℤ) + (n v : ℤ) ≤ b),
      Γ.Adj u v ∧ w = slabSquareWord m u v hlo hhi }

/-- Finiteness of `slabRelators` on any bounded slab `[a, b]`. -/
theorem finite_slabRelators [Fintype V] (Γ : SimpleGraph V) {n : V → ℕ} (T : BaseSlabTree n)
    (u₀ : V) (hu₀ : 0 < n u₀) (a b : ℤ) (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) :
    (slabRelators Γ T u₀ hu₀ a b ha hb).Finite := by
  classical
  refine Set.Finite.union (Set.toFinite _) ?_
  let idx := { q : Finset.Icc a b × V × V //
    Γ.Adj q.2.1 q.2.2 ∧ (q.1 : ℤ) + (n q.2.1 : ℤ) + (n q.2.2 : ℤ) ≤ b }
  refine Set.Finite.subset (Set.toFinite (Set.range fun q : idx ↦
    slabSquareWord (n := n) (a := a) (b := b)
      q.1.1 q.1.2.1 q.1.2.2 (Finset.mem_Icc.mp q.1.1.2).1 q.2.2)) ?_
  rintro w ⟨m, u, v, hlo, hhi, hadj, rfl⟩
  exact ⟨⟨(⟨m, Finset.mem_Icc.mpr ⟨hlo, by omega⟩⟩, u, v), hadj, hhi⟩, rfl⟩

/-- Inclusion of bounded slabs maps `slabTreeEdges` into `slabTreeEdges`. -/
theorem slabEdgeIncl_mem_slabTreeEdges [Fintype V] {n : V → ℕ} (T : BaseSlabTree n) (u₀ : V)
    (hu₀ : 0 < n u₀) {a b a' b' : ℤ} (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b)
    (ha' : a' ≤ a) (hb' : b ≤ b') {e : SlabEdge n a b}
    (he : e ∈ slabTreeEdges T u₀ hu₀ a b ha hb) :
    slabEdgeIncl ha' hb' e ∈
      slabTreeEdges T u₀ hu₀ a' b' (le_trans ha' ha) (le_trans hb hb') := by
  rcases he with (⟨e₀, he₀, rfl⟩ | ⟨⟨k, hk1, hk2⟩, rfl⟩) | ⟨⟨k, hk1, hk2⟩, rfl⟩
  · exact Or.inl (Or.inl ⟨e₀, he₀, Subtype.ext (by simp)⟩)
  · exact Or.inl (Or.inr ⟨⟨k, hk1, le_trans hk2 hb'⟩, Subtype.ext (by simp)⟩)
  · exact Or.inr ⟨⟨k, le_trans ha' hk1, hk2⟩, Subtype.ext (by simp)⟩

/-- Inclusion of bounded slabs maps `slabRelators` into `slabRelators`. -/
theorem slabInclFG_mem_slabRelators [Fintype V] (Γ : SimpleGraph V) {n : V → ℕ}
    (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀) {a b a' b' : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) (ha' : a' ≤ a) (hb' : b ≤ b')
    {r : FreeGroup (SlabEdge n a b)} (hr : r ∈ slabRelators Γ T u₀ hu₀ a b ha hb) :
    slabInclFG ha' hb' r ∈
      slabRelators Γ T u₀ hu₀ a' b' (le_trans ha' ha) (le_trans hb hb') := by
  rcases hr with ⟨e, he, rfl⟩ | ⟨m, u, v, hlo, hhi, hadj, rfl⟩
  · exact Or.inl ⟨slabEdgeIncl ha' hb' e,
      slabEdgeIncl_mem_slabTreeEdges T u₀ hu₀ ha hb ha' hb' he, (slabInclFG_of ha' hb' e).symm⟩
  · exact Or.inr ⟨m, u, v, le_trans ha' hlo, le_trans hhi hb', hadj,
      slabInclFG_slabSquareWord ha' hb' m u v hlo hhi⟩

/-- Bi-infinite spanning tree edges in `ℤ × V`: the base tree edges on `[0, 3 * M]` together with
all upward shifts `(k - n u₀, u₀)` (`k > 3 * M`) and downward shifts `(k, u₀)` (`k < 0`). -/
@[expose] def infTreeEdges [Fintype V] {n : V → ℕ} (T : BaseSlabTree n) (u₀ : V) :
    Set (ℤ × V) :=
  (Subtype.val '' T.edges) ∪
    { p | ∃ k : ℤ, 3 * (maxWeight n : ℤ) < k ∧ p = (k - (n u₀ : ℤ), u₀) } ∪
    { p | ∃ k : ℤ, k < 0 ∧ p = (k, u₀) }

/-- Infinite-slab relators in `FreeGroup (ℤ × V)`: `infTreeEdges` together with all commutator
squares `infSquareWord n m u v` for `Γ.Adj u v`. -/
@[expose] def infRelators [Fintype V] (Γ : SimpleGraph V) {n : V → ℕ} (T : BaseSlabTree n)
    (u₀ : V) : Set (FreeGroup (ℤ × V)) :=
  (FreeGroup.of '' infTreeEdges T u₀) ∪
    { w | ∃ (m : ℤ) (u v : V), Γ.Adj u v ∧ w = infSquareWord n m u v }

/-- Forgetful map `slabToInfFG` sends `slabRelators` into `infRelators`. -/
theorem slabToInfFG_mem_infRelators [Fintype V] (Γ : SimpleGraph V) {n : V → ℕ}
    (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀) {a b : ℤ} (ha : a ≤ 0)
    (hb : 3 * (maxWeight n : ℤ) ≤ b) {r : FreeGroup (SlabEdge n a b)}
    (hr : r ∈ slabRelators Γ T u₀ hu₀ a b ha hb) : slabToInfFG r ∈ infRelators Γ T u₀ := by
  rcases hr with ⟨e, he, rfl⟩ | ⟨m, u, v, hlo, hhi, hadj, rfl⟩
  · rw [slabToInfFG_of]; refine Or.inl ⟨e.1, ?_, rfl⟩
    rcases he with (⟨e₀, he₀, rfl⟩ | ⟨⟨k, hk1, _⟩, rfl⟩) | ⟨⟨k, _, hk2⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨e₀, he₀, rfl⟩)
    · exact Or.inl (Or.inr ⟨k, hk1, rfl⟩)
    · exact Or.inr ⟨k, hk2, rfl⟩
  · rw [slabToInfFG_slabSquareWord]; exact Or.inr ⟨m, u, v, hadj, rfl⟩

/-- Every relator in `infRelators` comes from `slabRelators` on some finite slab
`[-k₁, 3 * M + k₂]`. -/
theorem exists_slabRelator_of_mem_infRelators [Fintype V] (Γ : SimpleGraph V) {n : V → ℕ}
    (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀) {r : FreeGroup (ℤ × V)}
    (hr : r ∈ infRelators Γ T u₀) :
    ∃ (k₁ k₂ : ℕ) (r₀ : FreeGroup (SlabEdge n (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k₂))),
      r₀ ∈ slabRelators Γ T u₀ hu₀ (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k₂)
        (by omega) (by omega) ∧ slabToInfFG r₀ = r := by
  set M : ℤ := (maxWeight n : ℤ)
  rcases hr with ⟨p, hp, rfl⟩ | ⟨m, u, v, hadj, rfl⟩
  · rcases hp with (⟨e₀, he₀, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
    · exact ⟨0, 0, FreeGroup.of (slabEdgeIncl (by omega) (by omega) e₀),
        Or.inl ⟨_, Or.inl (Or.inl ⟨e₀, he₀, rfl⟩), rfl⟩, by simp⟩
    · let k₂ : ℕ := (k - 3 * M).toNat
      let e : SlabEdge n (-(0 : ℤ)) (3 * M + k₂) :=
        mkSlabEdge (k - (n u₀ : ℤ)) u₀ (by have := natCast_le_maxWeight n u₀; omega)
          (by dsimp [k₂]; omega)
      exact ⟨0, k₂, FreeGroup.of e,
        Or.inl ⟨e, Or.inl (Or.inr ⟨⟨k, hk, by dsimp [k₂]; omega⟩, rfl⟩), rfl⟩, by simp [e]⟩
    · let k₁ : ℕ := (-k).toNat
      let e : SlabEdge n (-(k₁ : ℤ)) (3 * M + (0 : ℕ)) :=
        mkSlabEdge k u₀ (by dsimp [k₁]; omega) (by have := natCast_le_maxWeight n u₀; omega)
      exact ⟨k₁, 0, FreeGroup.of e,
        Or.inl ⟨e, Or.inr ⟨⟨k, by dsimp [k₁]; omega, hk⟩, rfl⟩, rfl⟩, by simp [e]⟩
  · let k₁ : ℕ := (-m).toNat; let k₂ : ℕ := (m + (n u : ℤ) + (n v : ℤ) - 3 * M).toNat
    have hlo : -(k₁ : ℤ) ≤ m := by dsimp [k₁]; omega
    have hhi : m + (n u : ℤ) + (n v : ℤ) ≤ 3 * M + (k₂ : ℤ) := by dsimp [k₂]; omega
    exact ⟨k₁, k₂, slabSquareWord m u v hlo hhi, Or.inr ⟨m, u, v, hlo, hhi, hadj, rfl⟩, by simp⟩

/-- Inclusion of bounded slabs preserves `Subgroup.normalClosure (slabRelators ...)`. -/
theorem slabInclFG_mem_normalClosure_slabRelators [Fintype V] (Γ : SimpleGraph V)
    {n : V → ℕ} (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀) {a b a' b' : ℤ}
    (ha : a ≤ 0) (hb : 3 * (maxWeight n : ℤ) ≤ b) (ha' : a' ≤ a) (hb' : b ≤ b')
    {x : FreeGroup (SlabEdge n a b)}
    (hx : x ∈ Subgroup.normalClosure (slabRelators Γ T u₀ hu₀ a b ha hb)) :
    slabInclFG ha' hb' x ∈
      Subgroup.normalClosure
        (slabRelators Γ T u₀ hu₀ a' b' (le_trans ha' ha) (le_trans hb hb')) := by
  let f := slabInclFG (n := n) ha' hb'
  let R₁ := slabRelators Γ T u₀ hu₀ a b ha hb
  have hsub : f '' R₁ ⊆ slabRelators Γ T u₀ hu₀ a' b' (le_trans ha' ha) (le_trans hb hb') := by
    rintro _ ⟨r, hr, rfl⟩; exact slabInclFG_mem_slabRelators Γ T u₀ hu₀ ha hb ha' hb' hr
  exact Subgroup.normalClosure_mono hsub (Subgroup.comap_normalClosure_image_ge R₁ f hx)

/-- Every word in `FreeGroup (ℤ × V)` lifts to `FreeGroup (SlabEdge n (-k₁) (3 * M + k₂))` on some
finite slab. -/
theorem exists_slab_word [Fintype V] (n : V → ℕ) (g : FreeGroup (ℤ × V)) :
    ∃ (k₁ k₂ : ℕ) (g₀ : FreeGroup (SlabEdge n (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k₂))),
      slabToInfFG g₀ = g := by
  set M : ℤ := (maxWeight n : ℤ)
  induction g using FreeGroup.induction_on with
  | one => exact ⟨0, 0, 1, rfl⟩
  | of p =>
    let k₁ : ℕ := (-p.1).toNat; let k₂ : ℕ := (p.1 + (n p.2 : ℤ) - 3 * M).toNat
    exact ⟨k₁, k₂, FreeGroup.of (mkSlabEdge p.1 p.2 (by dsimp [k₁]; omega)
      (by dsimp [k₂]; omega)), by simp⟩
  | inv_of p ih => obtain ⟨k₁, k₂, g₀, hg₀⟩ := ih; exact ⟨k₁, k₂, g₀⁻¹, by simp [hg₀]⟩
  | mul g₁ g₂ ih₁ ih₂ =>
    obtain ⟨k₁, k₂, g₁₀, hg₁₀⟩ := ih₁; obtain ⟨l₁, l₂, g₂₀, hg₂₀⟩ := ih₂
    exact ⟨max k₁ l₁, max k₂ l₂,
      slabInclFG (by omega) (by omega) g₁₀ * slabInclFG (by omega) (by omega) g₂₀,
      by simp [hg₁₀, hg₂₀]⟩

/-- Every element in `Subgroup.normalClosure (infRelators Γ T u₀)` lifts to an element in
`Subgroup.normalClosure (slabRelators ...)` on some finite slab `[-k₁, 3 * M + k₂]`. -/
theorem exists_slab_normalClosure_of_mem_inf_normalClosure [Fintype V] (Γ : SimpleGraph V)
    {n : V → ℕ} (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀) {x : FreeGroup (ℤ × V)}
    (hx : x ∈ Subgroup.normalClosure (infRelators Γ T u₀)) :
    ∃ (k₁ k₂ : ℕ) (x₀ : FreeGroup (SlabEdge n (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k₂))),
      x₀ ∈ Subgroup.normalClosure
        (slabRelators Γ T u₀ hu₀ (-(k₁ : ℤ)) (3 * (maxWeight n : ℤ) + k₂)
          (by omega) (by omega)) ∧ slabToInfFG x₀ = x := by
  set M : ℤ := (maxWeight n : ℤ)
  let S : Subgroup (FreeGroup (ℤ × V)) :=
    { carrier := { z | ∃ (k₁ k₂ : ℕ) (z₀ : FreeGroup (SlabEdge n (-(k₁ : ℤ)) (3 * M + k₂))),
        z₀ ∈ Subgroup.normalClosure
          (slabRelators Γ T u₀ hu₀ (-(k₁ : ℤ)) (3 * M + k₂) (by omega) (by omega)) ∧
          slabToInfFG z₀ = z }
      one_mem' := ⟨0, 0, 1, one_mem _, rfl⟩
      mul_mem' := fun {a b} ⟨k₁, k₂, x₀, hx₀, hxeq⟩ ⟨l₁, l₂, y₀, hy₀, hyeq⟩ ↦ by
        let m₁ := max k₁ l₁; let m₂ := max k₂ l₂
        exact ⟨m₁, m₂, slabInclFG (by omega) (by omega) x₀ * slabInclFG (by omega) (by omega) y₀,
          mul_mem
            (slabInclFG_mem_normalClosure_slabRelators Γ T u₀ hu₀ (a' := -(m₁ : ℤ))
              (b' := 3 * M + m₂) (by omega) (by omega) (by omega) (by omega) hx₀)
            (slabInclFG_mem_normalClosure_slabRelators Γ T u₀ hu₀ (a' := -(m₁ : ℤ))
              (b' := 3 * M + m₂) (by omega) (by omega) (by omega) (by omega) hy₀),
          by simp [hxeq, hyeq]⟩
      inv_mem' := fun {a} ⟨k₁, k₂, x₀, hx₀, hxeq⟩ ↦ ⟨k₁, k₂, x₀⁻¹, inv_mem hx₀, by simp [hxeq]⟩ }
  have hS_norm : S.Normal := ⟨fun z ⟨k₁, k₂, x₀, hx₀, hxeq⟩ g ↦ by
    obtain ⟨l₁, l₂, g₀, hgeq⟩ := exists_slab_word n g
    let m₁ := max k₁ l₁; let m₂ := max k₂ l₂
    have hx' := slabInclFG_mem_normalClosure_slabRelators Γ T u₀ hu₀
      (a' := -(m₁ : ℤ)) (b' := 3 * M + m₂) (by omega) (by omega) (by omega) (by omega) hx₀
    let g₀' := slabInclFG (a' := -(m₁ : ℤ)) (b' := 3 * M + m₂) (by omega) (by omega) g₀
    exact ⟨m₁, m₂, g₀' * slabInclFG (by omega) (by omega) x₀ * g₀'⁻¹,
      Subgroup.normalClosure_normal.conj_mem _ hx' g₀', by simp [g₀', hxeq, hgeq]⟩⟩
  exact (@Subgroup.normalClosure_le_normal _ _ _ S hS_norm fun r hr ↦ by
    obtain ⟨k₁, k₂, r₀, hr₀, heq⟩ := exists_slabRelator_of_mem_infRelators Γ T u₀ hu₀ hr
    exact ⟨k₁, k₂, r₀, Subgroup.subset_normalClosure hr₀, heq⟩) hx

/-- Extended tree word `treeWord T u₀ hu₀ m : FreeGroup V` reaching every integer height `m : ℤ`. -/
def treeWord [Fintype V] {n : V → ℕ} (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀)
    (m : ℤ) : FreeGroup V :=
  if 3 * (maxWeight n : ℤ) < m then treeWord T u₀ hu₀ (m - (n u₀ : ℤ)) * FreeGroup.of u₀
  else if m < 0 then treeWord T u₀ hu₀ (m + (n u₀ : ℤ)) * (FreeGroup.of u₀)⁻¹
  else T.word m
termination_by
  if 3 * (maxWeight n : ℤ) < m then (m - 3 * (maxWeight n : ℤ)).toNat
  else if m < 0 then (-m).toNat else 0
decreasing_by
  · have := natCast_le_maxWeight n u₀; split_ifs <;> omega
  · have := natCast_le_maxWeight n u₀; split_ifs <;> omega

theorem treeWord_of_mem_base [Fintype V] {n : V → ℕ} (T : BaseSlabTree n) (u₀ : V)
    (hu₀ : 0 < n u₀) {m : ℤ} (hlo : 0 ≤ m) (hhi : m ≤ 3 * (maxWeight n : ℤ)) :
    treeWord T u₀ hu₀ m = T.word m := by
  have _ := T.word m
  rw [treeWord]
  split_ifs
  · omega
  · omega
  · rfl

theorem treeWord_zero [Fintype V] {n : V → ℕ} (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀) :
    treeWord T u₀ hu₀ 0 = 1 := by
  rw [treeWord_of_mem_base T u₀ hu₀ (le_refl 0) (by positivity), T.word_zero]

theorem treeWord_of_gt [Fintype V] {n : V → ℕ} (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀)
    {m : ℤ} (hm : 3 * (maxWeight n : ℤ) < m) :
    treeWord T u₀ hu₀ m = treeWord T u₀ hu₀ (m - (n u₀ : ℤ)) * FreeGroup.of u₀ := by
  have _ := T.word m
  rw [treeWord]
  split_ifs
  rfl

theorem treeWord_of_lt_zero [Fintype V] {n : V → ℕ} (T : BaseSlabTree n) (u₀ : V)
    (hu₀ : 0 < n u₀) {m : ℤ} (hm : m < 0) :
    treeWord T u₀ hu₀ m = treeWord T u₀ hu₀ (m + (n u₀ : ℤ)) * (FreeGroup.of u₀)⁻¹ := by
  have _ := T.word m
  rw [treeWord]
  split_ifs
  · omega
  · rfl

/-- Character height of `treeWord T u₀ hu₀ m` equals `m` for every `m : ℤ`. -/
theorem charLift_treeWord [Fintype V] {n : V → ℕ} (T : BaseSlabTree n) (u₀ : V)
    (hu₀ : 0 < n u₀) (m : ℤ) :
    charLift (fun v ↦ (n v : ℤ)) (treeWord T u₀ hu₀ m) = Multiplicative.ofAdd m := by
  set M : ℤ := (maxWeight n : ℤ)
  by_cases hgt : 3 * M < m
  · suffices ∀ k : ℕ, ∀ m : ℤ, 3 * M < m → (m - 3 * M).toNat ≤ k →
        charLift (fun v ↦ (n v : ℤ)) (treeWord T u₀ hu₀ m) = Multiplicative.ofAdd m from
      this (m - 3 * M).toNat m hgt le_rfl
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m hm hle; rw [treeWord_of_gt T u₀ hu₀ hm, map_mul, charLift_of]
      by_cases hm' : 3 * M < m - (n u₀ : ℤ)
      · rw [ih (m - (n u₀ : ℤ) - 3 * M).toNat (by omega) _ hm' le_rfl, ← ofAdd_add]; congr 1; omega
      · have h0 : 0 ≤ m - (n u₀ : ℤ) := by have := natCast_le_maxWeight n u₀; omega
        rw [treeWord_of_mem_base T u₀ hu₀ h0 (by omega), T.charLift_word h0 (by omega),
          ← ofAdd_add]; congr 1; omega
  · by_cases hlt : m < 0
    · suffices ∀ k : ℕ, ∀ m : ℤ, m < 0 → (-m).toNat ≤ k →
          charLift (fun v ↦ (n v : ℤ)) (treeWord T u₀ hu₀ m) = Multiplicative.ofAdd m from
        this (-m).toNat m hlt le_rfl
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro m hm hle; rw [treeWord_of_lt_zero T u₀ hu₀ hm, map_mul, map_inv, charLift_of,
          ← ofAdd_neg]
        by_cases hm' : m + (n u₀ : ℤ) < 0
        · rw [ih (-(m + (n u₀ : ℤ))).toNat (by omega) _ hm' le_rfl, ← ofAdd_add]; congr 1; omega
        · have hhi : m + (n u₀ : ℤ) ≤ 3 * M := by have := natCast_le_maxWeight n u₀; omega
          rw [treeWord_of_mem_base T u₀ hu₀ (by omega) hhi, T.charLift_word (by omega) hhi,
            ← ofAdd_add]; congr 1; omega
    · rw [treeWord_of_mem_base T u₀ hu₀ (by omega) (by omega)]
      exact T.charLift_word (by omega) (by omega)

/-- Rewriting `treeWord T u₀ hu₀ m` lies in `Subgroup.closure (FreeGroup.of '' infTreeEdges T u₀)`
for every `m : ℤ`. -/
theorem reidemeisterRewriteFG_treeWord_mem_closure [Fintype V] {n : V → ℕ} (T : BaseSlabTree n)
    (u₀ : V) (hu₀ : 0 < n u₀) (m : ℤ) :
    reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) (treeWord T u₀ hu₀ m) ∈
      Subgroup.closure (FreeGroup.of '' infTreeEdges T u₀) := by
  set M : ℤ := (maxWeight n : ℤ)
  have hmap_base : ∀ z : FreeGroup (SlabEdge n 0 (3 * M)),
      z ∈ Subgroup.closure (FreeGroup.of '' T.edges) →
        slabToInfFG z ∈ Subgroup.closure (FreeGroup.of '' infTreeEdges T u₀) := fun z hz ↦ by
    induction hz using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨e, he, rfl⟩ := hy; rw [slabToInfFG_of]
      exact Subgroup.subset_closure ⟨e.1, Or.inl (Or.inl ⟨e, he, rfl⟩), rfl⟩
    | one => simp
    | mul a b _ _ iha ihb => simpa [map_mul] using mul_mem iha ihb
    | inv a _ iha => simpa [map_inv] using inv_mem iha
  have hbase : ∀ {x : ℤ}, 0 ≤ x → x ≤ 3 * M →
      reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) (treeWord T u₀ hu₀ x) ∈
        Subgroup.closure (FreeGroup.of '' infTreeEdges T u₀) := fun {x} hlo hhi ↦ by
    rw [treeWord_of_mem_base T u₀ hu₀ hlo hhi]
    obtain ⟨w, hw_mem, hw_eq⟩ := T.rewrite_word hlo hhi; rw [← hw_eq]
    exact hmap_base w hw_mem
  by_cases hgt : 3 * M < m
  · suffices ∀ k : ℕ, ∀ m : ℤ, 3 * M < m → (m - 3 * M).toNat ≤ k →
        reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) (treeWord T u₀ hu₀ m) ∈
          Subgroup.closure (FreeGroup.of '' infTreeEdges T u₀) from
      this (m - 3 * M).toNat m hgt le_rfl
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m hm hle
      rw [treeWord_of_gt T u₀ hu₀ hm,
        reidemeisterRewriteFG_mul_of n (charLift_treeWord T u₀ hu₀ (m - (n u₀ : ℤ))) u₀]
      have hedge : FreeGroup.of (m - (n u₀ : ℤ), u₀) ∈
          Subgroup.closure (FreeGroup.of '' infTreeEdges T u₀) :=
        Subgroup.subset_closure ⟨_, Or.inl (Or.inr ⟨m, hm, rfl⟩), rfl⟩
      by_cases hm' : 3 * M < m - (n u₀ : ℤ)
      · exact mul_mem (ih (m - (n u₀ : ℤ) - 3 * M).toNat (by omega) _ hm' le_rfl) hedge
      · have h0 : 0 ≤ m - (n u₀ : ℤ) := by have := natCast_le_maxWeight n u₀; omega
        exact mul_mem (hbase h0 (by omega)) hedge
  · by_cases hlt : m < 0
    · suffices ∀ k : ℕ, ∀ m : ℤ, m < 0 → (-m).toNat ≤ k →
          reidemeisterRewriteFG (fun v ↦ (n v : ℤ)) (treeWord T u₀ hu₀ m) ∈
            Subgroup.closure (FreeGroup.of '' infTreeEdges T u₀) from
        this (-m).toNat m hlt le_rfl
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro m hm hle
        rw [treeWord_of_lt_zero T u₀ hu₀ hm,
          reidemeisterRewriteFG_mul_inv_of n (charLift_treeWord T u₀ hu₀ (m + (n u₀ : ℤ))) u₀,
          show m + (n u₀ : ℤ) - (n u₀ : ℤ) = m by omega]
        have hedge : (FreeGroup.of (m, u₀))⁻¹ ∈
            Subgroup.closure (FreeGroup.of '' infTreeEdges T u₀) :=
          inv_mem (Subgroup.subset_closure ⟨_, Or.inr ⟨m, hm, rfl⟩, rfl⟩)
        by_cases hm' : m + (n u₀ : ℤ) < 0
        · exact mul_mem (ih (-(m + (n u₀ : ℤ))).toNat (by omega) _ hm' le_rfl) hedge
        · have hhi : m + (n u₀ : ℤ) ≤ 3 * M := by have := natCast_le_maxWeight n u₀; omega
          exact mul_mem (hbase (by omega) hhi) hedge
    · exact hbase (by omega) (by omega)

/-- Generator element in `Γ.RightAngledArtinGroup` associated to `(m, v) : ℤ × V` and the extended
tree `treeWord T u₀ hu₀`. -/
noncomputable def infTreeGen [Fintype V] (Γ : SimpleGraph V) {n : V → ℕ} (T : BaseSlabTree n)
    (u₀ : V) (hu₀ : 0 < n u₀) (p : ℤ × V) : Γ.RightAngledArtinGroup :=
  FreeGroup.lift Γ.raagGen
    (treeWord T u₀ hu₀ p.1 * FreeGroup.of p.2 * (treeWord T u₀ hu₀ (p.1 + (n p.2 : ℤ)))⁻¹)

/-- Every `infTreeGen` lies in `φ.ker` when `φ (Γ.raagGen v) = ofAdd (n v)`. -/
theorem infTreeGen_mem_ker [Fintype V] (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) {n : V → ℕ}
    (hn : ∀ v, vertexWeight Γ φ v = (n v : ℤ)) (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀)
    (p : ℤ × V) : infTreeGen Γ T u₀ hu₀ p ∈ φ.ker := by
  have hc : φ.comp (FreeGroup.lift Γ.raagGen) = charLift (fun v ↦ (n v : ℤ)) := by
    apply FreeGroup.ext_hom; intro v; simp [← ofAdd_vertexWeight, hn v]
  rw [MonoidHom.mem_ker, infTreeGen, ← MonoidHom.comp_apply, hc, map_mul, map_mul, map_inv,
    charLift_treeWord T, charLift_of, charLift_treeWord T, ← ofAdd_add, mul_inv_cancel]

/-- Every relator in `infRelators Γ T u₀` maps to `1` in `φ.ker` under `infTreeGen`. -/
lemma infTreeGen_kill_relator [Fintype V] (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) {n : V → ℕ}
    (hn : ∀ v, vertexWeight Γ φ v = (n v : ℤ)) (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀)
    (r : FreeGroup (ℤ × V)) (hr : r ∈ infRelators Γ T u₀) :
    FreeGroup.lift (fun p ↦ (⟨infTreeGen Γ T u₀ hu₀ p,
      infTreeGen_mem_ker Γ φ hn T u₀ hu₀ p⟩ : φ.ker)) r = 1 := by
  apply Subtype.ext
  have hc : φ.ker.subtype.comp (FreeGroup.lift (fun p ↦ (⟨infTreeGen Γ T u₀ hu₀ p,
      infTreeGen_mem_ker Γ φ hn T u₀ hu₀ p⟩ : φ.ker))) =
      FreeGroup.lift (infTreeGen Γ T u₀ hu₀) := by
    apply FreeGroup.ext_hom; intro p; rfl
  have hval : ((FreeGroup.lift (fun p ↦ (⟨infTreeGen Γ T u₀ hu₀ p,
      infTreeGen_mem_ker Γ φ hn T u₀ hu₀ p⟩ : φ.ker)) r : φ.ker) : Γ.RightAngledArtinGroup) =
      FreeGroup.lift (infTreeGen Γ T u₀ hu₀) r := DFunLike.congr_fun hc r
  rw [hval]
  change FreeGroup.lift (infTreeGen Γ T u₀ hu₀) r = 1
  rcases hr with ⟨p, hp, rfl⟩ | ⟨m, u, v, hadj, rfl⟩
  · rw [FreeGroup.lift_apply_of, infTreeGen]
    rcases hp with (⟨e₀, he₀, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
    · rw [treeWord_of_mem_base T u₀ hu₀ e₀.2.1 (by have := e₀.2.2; omega),
        treeWord_of_mem_base T u₀ hu₀ (by have := e₀.2.1; omega) e₀.2.2,
        T.edge_word e₀ he₀, map_one]
    · dsimp only
      rw [show k - (n u₀ : ℤ) + (n u₀ : ℤ) = k by omega, treeWord_of_gt T u₀ hu₀ hk,
        ← map_one (FreeGroup.lift Γ.raagGen)]; congr 1; group
    · dsimp only
      rw [treeWord_of_lt_zero T u₀ hu₀ hk, ← map_one (FreeGroup.lift Γ.raagGen)]; congr 1; group
  · rw [infSquareWord_def]; simp only [map_mul, map_inv, FreeGroup.lift_apply_of, infTreeGen]
    rw [show m + (n u : ℤ) + (n v : ℤ) = m + (n v : ℤ) + (n u : ℤ) by omega]
    set wm := FreeGroup.lift Γ.raagGen (treeWord T u₀ hu₀ m)
    set wmu := FreeGroup.lift Γ.raagGen (treeWord T u₀ hu₀ (m + (n u : ℤ)))
    set wmv := FreeGroup.lift Γ.raagGen (treeWord T u₀ hu₀ (m + (n v : ℤ)))
    set wmuv := FreeGroup.lift Γ.raagGen (treeWord T u₀ hu₀ (m + (n v : ℤ) + (n u : ℤ)))
    calc wm * Γ.raagGen u * wmu⁻¹ * (wmu * Γ.raagGen v * wmuv⁻¹) *
          (wmv * Γ.raagGen u * wmuv⁻¹)⁻¹ * (wm * Γ.raagGen v * wmv⁻¹)⁻¹
      _ = wm * (Γ.raagGen u * Γ.raagGen v) * (Γ.raagGen u)⁻¹ * (Γ.raagGen v)⁻¹ * wm⁻¹ := by group
      _ = wm * (Γ.raagGen v * Γ.raagGen u) * (Γ.raagGen u)⁻¹ * (Γ.raagGen v)⁻¹ * wm⁻¹ := by
        rw [Γ.commute_raagGen_of_adj hadj]
      _ = 1 := by group

/-- Evaluation of `infTreeGen` on a Reidemeister-rewritten word. -/
lemma lift_infTreeGen_rewrite [Fintype V] (Γ : SimpleGraph V) {n : V → ℕ}
    (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀) (k : ℤ) (w : TauCeti.PresentationWord V) :
    FreeGroup.lift (infTreeGen Γ T u₀ hu₀)
        (FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm (fun v ↦ (n v : ℤ))) k w)) =
      FreeGroup.lift Γ.raagGen (treeWord T u₀ hu₀ k) * FreeGroup.lift Γ.raagGen (FreeGroup.mk w) *
        (FreeGroup.lift Γ.raagGen
          (treeWord T u₀ hu₀ (TauCeti.Schreier.trace (charPerm (fun v ↦ (n v : ℤ))) k w)))⁻¹ := by
  have hgen : infTreeGen Γ T u₀ hu₀ =
      TauCeti.Schreier.generator (charPerm (fun v ↦ (n v : ℤ))) Γ.raagGen
        (fun m ↦ FreeGroup.lift Γ.raagGen (treeWord T u₀ hu₀ m)) := by
    funext ⟨m, v⟩
    rw [infTreeGen, TauCeti.Schreier.generator_apply, charPerm_apply]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [hgen]
  rw [TauCeti.Schreier.lift_rewrite]

/-- Reidemeister rewriting of the tree-conjugated generator equals `PresentedGroup.of (m, v)`. -/
lemma mk_infRelators_reidemeisterRewrite_gen [Fintype V] (Γ : SimpleGraph V) {n : V → ℕ}
    (T : BaseSlabTree n) (u₀ : V) (hu₀ : 0 < n u₀) (m : ℤ) (v : V) :
    PresentedGroup.mk (infRelators Γ T u₀)
        (reidemeisterRewriteFG (fun x ↦ (n x : ℤ))
          (treeWord T u₀ hu₀ m * FreeGroup.of v * (treeWord T u₀ hu₀ (m + (n v : ℤ)))⁻¹)) =
      PresentedGroup.of (m, v) := by
  classical
  set nZ : V → ℤ := fun x ↦ (n x : ℤ)
  set tw₁ := (treeWord T u₀ hu₀ m).toWord; set tw₂ := (treeWord T u₀ hu₀ (m + (n v : ℤ))).toWord
  have hword : FreeGroup.mk (tw₁ ++ [(v, true)] ++ FreeGroup.invRev tw₂) =
      treeWord T u₀ hu₀ m * FreeGroup.of v * (treeWord T u₀ hu₀ (m + (n v : ℤ)))⁻¹ := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord,
      FreeGroup.mk_toWord]; rfl
  have htr1 : TauCeti.Schreier.trace (charPerm nZ) 0 tw₁ = m := by
    rw [trace_charPerm, zero_add, FreeGroup.mk_toWord, charLift_treeWord, toAdd_ofAdd]
  have htr_mid : TauCeti.Schreier.trace (charPerm nZ) 0 (tw₁ ++ [(v, true)]) = m + (n v : ℤ) := by
    rw [TauCeti.Schreier.trace_append, htr1]; simp [nZ]
  have htr2 : TauCeti.Schreier.trace (charPerm nZ) 0 tw₂ = m + (n v : ℤ) := by
    rw [trace_charPerm, zero_add, FreeGroup.mk_toWord, charLift_treeWord, toAdd_ofAdd]
  have hrev := TauCeti.Schreier.rewrite_invRev (charPerm nZ) 0 tw₂; rw [htr2] at hrev
  rw [← hword, reidemeisterRewriteFG_mk, reidemeisterRewrite_def,
    TauCeti.Schreier.rewrite_append, TauCeti.Schreier.rewrite_append,
    ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, htr1, htr_mid, hrev, ← FreeGroup.inv_mk,
    map_mul, map_mul, map_inv]
  have htree : ∀ x : ℤ, PresentedGroup.mk (infRelators Γ T u₀)
      (reidemeisterRewriteFG nZ (treeWord T u₀ hu₀ x)) = 1 := fun x ↦
    (QuotientGroup.eq_one_iff _).mpr ((Subgroup.closure_le _).mpr
      (fun y hy ↦ Subgroup.subset_normalClosure (Or.inl hy))
      (reidemeisterRewriteFG_treeWord_mem_closure T u₀ hu₀ x))
  have hc1 : PresentedGroup.mk (infRelators Γ T u₀)
      (FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm nZ) 0 tw₁)) = 1 := by
    rw [← reidemeisterRewrite_def, ← reidemeisterRewriteFG_mk, FreeGroup.mk_toWord]; exact htree m
  have hc2 : PresentedGroup.mk (infRelators Γ T u₀)
      (FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm nZ) 0 tw₂)) = 1 := by
    rw [← reidemeisterRewrite_def, ← reidemeisterRewriteFG_mk, FreeGroup.mk_toWord]
    exact htree (m + (n v : ℤ))
  have hv_rew : FreeGroup.mk (TauCeti.Schreier.rewrite (charPerm nZ) m [(v, true)]) =
      FreeGroup.of (m, v) := by simp [FreeGroup.of]
  rw [hc1, hc2, hv_rew, one_mul, inv_one, mul_one]; rfl

/-- Naturality of `presentedGroupEquiv` on `FreeGroup.lift Γ.raagGen`. -/
lemma presentedGroupEquiv_lift_raagGen (Γ : SimpleGraph V) (w : FreeGroup V) :
    presentedGroupEquiv Γ (FreeGroup.lift Γ.raagGen w) =
      PresentedGroup.mk (commutatorRelators Γ) w := by
  have hc : (presentedGroupEquiv Γ).toMonoidHom.comp (FreeGroup.lift Γ.raagGen) =
      PresentedGroup.mk (commutatorRelators Γ) := by
    apply FreeGroup.ext_hom; intro v
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.lift_apply_of,
      presentedGroupEquiv_raagGen]; rfl
  exact DFunLike.congr_fun hc w

/-- **Infinite-slab presentation equivalence**: `PresentedGroup (infRelators Γ T u₀)` is
canonically isomorphic to `φ.ker` via `PresentedGroup.of p ↦ infTreeGen Γ T u₀ hu₀ p`. -/
noncomputable def infSlabPresentationEquiv [Fintype V] (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) {n : V → ℕ}
    (hn : ∀ v, vertexWeight Γ φ v = (n v : ℤ)) (T : BaseSlabTree n) (u₀ : V)
    (hu₀ : 0 < n u₀) : PresentedGroup (infRelators Γ T u₀) ≃* φ.ker := by
  classical
  set nZ : V → ℤ := fun v ↦ (n v : ℤ)
  let fwd : PresentedGroup (infRelators Γ T u₀) →* φ.ker :=
    PresentedGroup.toGroup (infTreeGen_kill_relator Γ φ hn T u₀ hu₀)
  have hcomp_char : φ.comp (FreeGroup.lift Γ.raagGen) = charLift nZ := by
    apply FreeGroup.ext_hom; intro v; simp [nZ, ← ofAdd_vertexWeight, hn v]
  have hrew_kill_comm : Subgroup.normalClosure (commutatorRelators Γ) ≤ (charLift nZ).ker := by
    apply Subgroup.normalClosure_le_normal; intro r hr
    obtain ⟨u, v, _, rfl⟩ := mem_commutatorRelators_iff.mp hr
    change charLift nZ (FreeGroup.of u * FreeGroup.of v *
      (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, charLift_of, charLift_of,
      mul_comm (Multiplicative.ofAdd (nZ u)) (Multiplicative.ofAdd (nZ v))]; group
  have hconj_ker : ∀ {a : FreeGroup V} (ha : a ∈ (charLift nZ).ker) (g : FreeGroup V),
      g * a * g⁻¹ ∈ (charLift nZ).ker := fun ha g ↦ by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp ha, mul_one,
      mul_inv_cancel]
  let N_comm : Subgroup (FreeGroup V) :=
    { carrier := { x | x ∈ (charLift nZ).ker ∧ ∀ g : FreeGroup V,
        PresentedGroup.mk (infRelators Γ T u₀) (reidemeisterRewriteFG nZ (g * x * g⁻¹)) = 1 }
      one_mem' := ⟨one_mem _, fun _ ↦ by simp⟩
      mul_mem' := fun {a b} ⟨ha_k, ha_c⟩ ⟨hb_k, hb_c⟩ ↦ ⟨mul_mem ha_k hb_k, fun g ↦ by
        rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group,
          reidemeisterRewriteFG_mul nZ (hconj_ker ha_k g), map_mul, ha_c g, hb_c g, one_mul]⟩
      inv_mem' := fun {a} ⟨ha_k, ha_c⟩ ↦ ⟨inv_mem ha_k, fun g ↦ by
        rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group,
          reidemeisterRewriteFG_inv nZ (hconj_ker ha_k g), map_inv, ha_c g, inv_one]⟩ }
  have hN_norm : N_comm.Normal := ⟨fun a ⟨ha_k, ha_c⟩ h ↦ ⟨hconj_ker ha_k h, fun g ↦ by
    rw [show g * (h * a * h⁻¹) * g⁻¹ = (g * h) * a * (g * h)⁻¹ by group]; exact ha_c (g * h)⟩⟩
  have hle_N : Subgroup.normalClosure (commutatorRelators Γ) ≤ N_comm :=
    @Subgroup.normalClosure_le_normal _ _ _ N_comm hN_norm fun r hr ↦ by
      have hr' := hr; obtain ⟨u, v, hadj, rfl⟩ := mem_commutatorRelators_iff.mp hr
      exact ⟨hrew_kill_comm (Subgroup.subset_normalClosure hr'), fun g ↦ by
        let m := Multiplicative.toAdd (charLift nZ g)
        have hgm : charLift nZ g = Multiplicative.ofAdd m := (ofAdd_toAdd _).symm
        have hsq : PresentedGroup.mk (infRelators Γ T u₀) (infSquareWord n m u v) = 1 :=
          PresentedGroup.one_of_mem (Or.inr ⟨m, u, v, hadj, rfl⟩)
        rw [reidemeisterRewriteFG_commutator_shift n hgm u v, map_mul, map_mul, map_inv,
          hsq, mul_one, mul_inv_cancel]⟩
  let bwdQ : PresentedGroup (commutatorRelators Γ) → PresentedGroup (infRelators Γ T u₀) :=
    fun q ↦ Quotient.liftOn' q
      (fun w ↦ if _ : w ∈ (charLift nZ).ker then
        PresentedGroup.mk (infRelators Γ T u₀) (reidemeisterRewriteFG nZ w) else 1)
      (fun w₁ w₂ hrel ↦ by
        have hmk : PresentedGroup.mk (commutatorRelators Γ) w₁ =
            PresentedGroup.mk (commutatorRelators Γ) w₂ := Quotient.sound' hrel
        have hd : w₁⁻¹ * w₂ ∈ Subgroup.normalClosure (commutatorRelators Γ) :=
          QuotientGroup.eq.mp hmk
        have hd_ker : w₁⁻¹ * w₂ ∈ (charLift nZ).ker := hrew_kill_comm hd
        have hiff : w₁ ∈ (charLift nZ).ker ↔ w₂ ∈ (charLift nZ).ker :=
          ⟨fun h1 ↦ by rw [show w₂ = w₁ * (w₁⁻¹ * w₂) by group]; exact mul_mem h1 hd_ker,
           fun h2 ↦ by
            rw [show w₁ = w₂ * (w₁⁻¹ * w₂)⁻¹ by group]; exact mul_mem h2 (inv_mem hd_ker)⟩
        by_cases hw₁ : w₁ ∈ (charLift nZ).ker
        · rw [dite_eq_left hw₁, dite_eq_left (hiff.mp hw₁),
            show w₂ = w₁ * (1 * (w₁⁻¹ * w₂) * 1⁻¹) by group,
            reidemeisterRewriteFG_mul nZ hw₁, map_mul, (hle_N hd).2 1, mul_one]
        · rw [dite_eq_right hw₁, dite_eq_right (fun h2 ↦ hw₁ (hiff.mpr h2))])
  have hbwdQ_mk : ∀ {w : FreeGroup V} (hw : w ∈ (charLift nZ).ker),
      bwdQ (PresentedGroup.mk (commutatorRelators Γ) w) =
        PresentedGroup.mk (infRelators Γ T u₀) (reidemeisterRewriteFG nZ w) :=
    fun hw ↦ dite_eq_left hw
  have hsurj_lift : ∀ g : Γ.RightAngledArtinGroup, ∃ w : FreeGroup V,
      FreeGroup.lift Γ.raagGen w = g := fun g ↦ by
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective (commutatorRelators Γ) (presentedGroupEquiv Γ g)
    exact ⟨w, (presentedGroupEquiv Γ).injective (by rw [presentedGroupEquiv_lift_raagGen, hw])⟩
  let bwd : φ.ker →* PresentedGroup (infRelators Γ T u₀) :=
    { toFun := fun g ↦ bwdQ ((presentedGroupEquiv Γ) g.1)
      map_one' := by
        change bwdQ ((presentedGroupEquiv Γ) 1) = 1; rw [map_one]
        change bwdQ (PresentedGroup.mk (commutatorRelators Γ) 1) = 1
        rw [hbwdQ_mk (one_mem _), reidemeisterRewriteFG_one, map_one]
      map_mul' := fun x y ↦ by
        obtain ⟨wx, hwx⟩ := hsurj_lift x.1; obtain ⟨wy, hwy⟩ := hsurj_lift y.1
        have hkx : wx ∈ (charLift nZ).ker := by
          rw [MonoidHom.mem_ker, ← hcomp_char, MonoidHom.comp_apply, hwx]; exact x.2
        have hky : wy ∈ (charLift nZ).ker := by
          rw [MonoidHom.mem_ker, ← hcomp_char, MonoidHom.comp_apply, hwy]; exact y.2
        change bwdQ ((presentedGroupEquiv Γ) (x.1 * y.1)) =
          bwdQ ((presentedGroupEquiv Γ) x.1) * bwdQ ((presentedGroupEquiv Γ) y.1)
        rw [← hwx, ← hwy, ← map_mul (FreeGroup.lift Γ.raagGen),
          presentedGroupEquiv_lift_raagGen, presentedGroupEquiv_lift_raagGen,
          presentedGroupEquiv_lift_raagGen, hbwdQ_mk (mul_mem hkx hky),
          hbwdQ_mk hkx, hbwdQ_mk hky, reidemeisterRewriteFG_mul nZ hkx, map_mul] }
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · apply PresentedGroup.ext; intro ⟨m, v⟩
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, PresentedGroup.toGroup.of]
    change bwdQ ((presentedGroupEquiv Γ) (infTreeGen Γ T u₀ hu₀ (m, v))) =
      PresentedGroup.of (m, v)
    have hk : treeWord T u₀ hu₀ m * FreeGroup.of v *
        (treeWord T u₀ hu₀ (m + (n v : ℤ)))⁻¹ ∈ (charLift nZ).ker := by
      rw [MonoidHom.mem_ker, ← hcomp_char, MonoidHom.comp_apply]
      exact infTreeGen_mem_ker Γ φ hn T u₀ hu₀ (m, v)
    rw [infTreeGen, presentedGroupEquiv_lift_raagGen, hbwdQ_mk hk]
    exact mk_infRelators_reidemeisterRewrite_gen Γ T u₀ hu₀ m v
  · ext x; obtain ⟨w, hw⟩ := hsurj_lift x.1
    have hwk : w ∈ (charLift nZ).ker := by
      rw [MonoidHom.mem_ker, ← hcomp_char, MonoidHom.comp_apply, hw]; exact x.2
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    change (fwd (bwdQ ((presentedGroupEquiv Γ) x.1))).1 = x.1
    rw [← hw, presentedGroupEquiv_lift_raagGen, hbwdQ_mk hwk]
    have hc : φ.ker.subtype.comp (fwd.comp (PresentedGroup.mk (infRelators Γ T u₀))) =
        FreeGroup.lift (infTreeGen Γ T u₀ hu₀) := by
      apply FreeGroup.ext_hom; intro p
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
        FreeGroup.lift_apply_of]
      exact congrArg Subtype.val (PresentedGroup.toGroup.of
        (infTreeGen_kill_relator Γ φ hn T u₀ hu₀) (x := p))
    have hval : (fwd (PresentedGroup.mk (infRelators Γ T u₀)
        (reidemeisterRewriteFG nZ w))).1 =
        FreeGroup.lift (infTreeGen Γ T u₀ hu₀) (reidemeisterRewriteFG nZ w) :=
      DFunLike.congr_fun hc (reidemeisterRewriteFG nZ w)
    rw [hval]
    have hww : FreeGroup.mk w.toWord = w := FreeGroup.mk_toWord
    conv_lhs => rw [← hww]
    rw [reidemeisterRewriteFG_mk, reidemeisterRewrite_def,
      lift_infTreeGen_rewrite Γ T u₀ hu₀ 0 w.toWord, treeWord_zero, map_one, one_mul,
      trace_charPerm, zero_add, hww, MonoidHom.mem_ker.mp hwk, toAdd_one,
      treeWord_zero, map_one, inv_one, mul_one]

@[simp, grind =] theorem infSlabPresentationEquiv_of [Fintype V] (Γ : SimpleGraph V)
    (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ) {n : V → ℕ}
    (hn : ∀ v, vertexWeight Γ φ v = (n v : ℤ)) (T : BaseSlabTree n) (u₀ : V)
    (hu₀ : 0 < n u₀) (p : ℤ × V) :
    infSlabPresentationEquiv Γ φ hn T u₀ hu₀ (PresentedGroup.of p) =
      ⟨infTreeGen Γ T u₀ hu₀ p, infTreeGen_mem_ker Γ φ hn T u₀ hu₀ p⟩ := by
  simp [infSlabPresentationEquiv]

end ExtendedTreeAndInfPresentation

end Papers.arxiv_2409_06315
