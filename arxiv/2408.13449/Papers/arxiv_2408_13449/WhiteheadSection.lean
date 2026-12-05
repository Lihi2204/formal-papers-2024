module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongxiao Zhao, Qiang Zhang, "A note on test
   elements for monomorphisms of free groups", arXiv:2408.13449 (v5),
   https://arxiv.org/abs/2408.13449. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FreeGroup.FreeFactor
public import PaperLib.GroupTheory.FreeGroup.TakahasiTurner
public import PaperLib.GroupTheory.FreeGroup.WhiteheadGraph
public import PaperLib.GroupTheory.FreeGroup.ZieschangTestWord
public import Papers.arxiv_2408_13449.WhiteheadCutVertex

import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Sections 1 and 2: Test Elements, Simple Words, and Whitehead Graphs

This module formalizes Sections 1 and 2 of Dongxiao Zhao and Qiang Zhang,
*A note on test elements for monomorphisms of free groups* (`arXiv:2408.13449v5`), on canonical
`FreeGroup`, `FreeGroupBasis`, `SimpleGraph`, and `BaumslagSolitar` carriers.

## Main declarations

- `Papers.«arxiv-2408.13449».isTestElement_map_mulEquiv`,
  `Papers.«arxiv-2408.13449».isMonoTestElement_map_mulEquiv`: automorphism invariance of test
  elements and test elements for monomorphisms.
- `Papers.«arxiv-2408.13449».isTestElement_powerProduct`,
  `Papers.«arxiv-2408.13449».isTestElement_commutatorProduct`: Zieschang's power-product and
  commutator-product test elements in finite-rank free groups.
- `Papers.«arxiv-2408.13449».isTurnerGroup_of_freeGroupBasis`,
  `Papers.«arxiv-2408.13449».not_isTurnerGroup_baumslagSolitar_one_two`: Turner group property for
  finite-rank free groups and O'Neill's counterexample $\mathrm{BS}(1, 2)$.
- `Papers.«arxiv-2408.13449».isSimpleElement_of_isPrimitive`,
  `Papers.«arxiv-2408.13449».isPrimitive_and_not_isSimpleElement_rank_one`,
  `Papers.«arxiv-2408.13449».isSimpleElement_zpow`: permanence and rank-`1` sharpness of simple
  and primitive elements.
- `Papers.«arxiv-2408.13449».minimizesLength_iff_forall_mulAut`,
  `Papers.«arxiv-2408.13449».isCyclicallyReduced_of_minimizesLength`: automorphism characterization
  and cyclic reducedness of length-minimizing bases.
- `Papers.«arxiv-2408.13449».squareCommutator_characteristic`,
  `Papers.«arxiv-2408.13449».minimizesLength_powerProduct_two`,
  `Papers.«arxiv-2408.13449».minimizesLength_commutatorProduct`: characteristic square-commutator
  subgroup and minimal reduced word length of $x_1^2 \cdots x_r^2$ and
  $[x_1, x_2]\cdots [x_{2n-1}, x_{2n}]$.
- `Papers.«arxiv-2408.13449».whiteheadGraph_conj_and_inv`,
  `Papers.«arxiv-2408.13449».whiteheadGraph_le_of_rotated_infix`: conjugacy/inversion invariance
  and subword monotonicity of cyclic Whitehead graphs.
- `Papers.«arxiv-2408.13449».hasDisconnectingVertex_whiteheadGraph_of_isSimpleElement`,
  `Papers.«arxiv-2408.13449».isDisconnectingVertex_whiteheadGraph_of_le`,
  `Papers.«arxiv-2408.13449».not_hasDisconnectingVertex_whiteheadGraph_of_le`,
  `Papers.«arxiv-2408.13449».not_hasDisconnectingVertex_whiteheadGraph_of_forall_mulAut`,
  `Papers.«arxiv-2408.13449».not_hasDisconnectingVertex_whiteheadGraph_of_minimizesLength`:
  Whitehead's Cut-Vertex Lemma, downward cut-vertex monotonicity, and the Bestvina–Bridson–Wade
  cut-vertex-free theorem.

## Source correspondence

Corresponds to `26-10-3.tex` (`arXiv:2408.13449v5`), Sections 1 and 2:
- Section 1 prose & `Example 1.1` (`\label{commutator is test element}`):
  `isTestElement_map_mulEquiv`, `isMonoTestElement_map_mulEquiv`, `isTestElement_powerProduct`,
  `isTestElement_commutatorProduct`, `isTurnerGroup_of_freeGroupBasis`,
  `not_isTurnerGroup_baumslagSolitar_one_two`.
- Section 2.1 (`\label{sect 2}`), `Lemma 2.1` (`\label{def of minimizes length}`), `Lemma 2.2`
  (`\label{min length lem}`), and `Proposition 2.3` (`\label{commutator is minimal}`):
  `isSimpleElement_of_isPrimitive`, `isPrimitive_and_not_isSimpleElement_rank_one`,
  `isSimpleElement_zpow`, `minimizesLength_iff_forall_mulAut`,
  `isCyclicallyReduced_of_minimizesLength`, `squareCommutator_characteristic`,
  `minimizesLength_powerProduct_two`, `minimizesLength_commutatorProduct`.
- Section 2.2, `Lemma 2.4` (`\label{Basic property of Wh graph}`):
  `whiteheadGraph_conj_and_inv`, `whiteheadGraph_le_of_rotated_infix`.
- Section 2.3, `Lemma 2.5` (`\label{Whitehead}`, in `WhiteheadCutVertex`), `Lemma 2.6`
  (`\label{cut vertex}`), `Lemma 2.7` (`\label{Bestvina0}`), and `Lemma 2.8` (`\label{Bestvina}`):
  `hasDisconnectingVertex_whiteheadGraph_of_isSimpleElement`,
  `isDisconnectingVertex_whiteheadGraph_of_le`, `not_hasDisconnectingVertex_whiteheadGraph_of_le`,
  `not_hasDisconnectingVertex_whiteheadGraph_of_forall_mulAut`,
  `not_hasDisconnectingVertex_whiteheadGraph_of_minimizesLength`.
-/

public section

namespace Papers.arxiv_2408_13449

/-! ### Section 1: Test Elements, Turner Groups, and Zieschang's Examples -/

/-- Automorphism invariance of Shpilrain test elements: if `w : G` is a test element and
`φ : MulAut G`, then `φ w` is again a test element. -/
theorem isTestElement_map_mulEquiv {G : Type*} [Group G] {w : G}
    (hw : Group.IsTestElement w) (φ : MulAut G) :
    Group.IsTestElement (φ w) :=
  hw.map_mulEquiv φ

/-- Automorphism invariance of test elements for monomorphisms: if `w : G` is a test element for
monomorphisms and `φ : MulAut G`, then `φ w` is again a test element for monomorphisms. -/
theorem isMonoTestElement_map_mulEquiv {G : Type*} [Group G] {w : G}
    (hw : Group.IsMonoTestElement w) (φ : MulAut G) :
    Group.IsMonoTestElement (φ w) :=
  hw.map_mulEquiv φ

/-- In a group `G` equipped with a finite free basis `b : FreeGroupBasis (Fin r) G`, the power
product $b_0^k b_1^k \cdots b_{r-1}^k$ ($k \ge 2$) is a test element. -/
theorem isTestElement_powerProduct {G : Type*} [Group G] {r : ℕ}
    (b : FreeGroupBasis (Fin r) G) {k : ℕ} (hk : 2 ≤ k) :
    Group.IsTestElement (b.powerProduct k) :=
  b.isTestElement_powerProduct hk

/-- In a group `G` equipped with an even-rank free basis `b : FreeGroupBasis (Fin (2 * n)) G`, the
commutator product $[b_0, b_1][b_2, b_3]\cdots [b_{2n-2}, b_{2n-1}]$ is a test element. -/
theorem isTestElement_commutatorProduct {G : Type*} [Group G] {n : ℕ}
    (b : FreeGroupBasis (Fin (2 * n)) G) :
    Group.IsTestElement b.commutatorProduct :=
  b.isTestElement_commutatorProduct

/-- Every group `G` admitting a finite free basis `b : FreeGroupBasis (Fin r) G` is a Turner group:
an element `w : G` is a test element if and only if `w` belongs to no proper retract of `G`. -/
theorem isTurnerGroup_of_freeGroupBasis {G : Type*} [Group G] {r : ℕ}
    (b : FreeGroupBasis (Fin r) G) :
    Group.IsTurnerGroup G := by
  rw [Group.isTurnerGroup_iff]
  intro w
  rw [← b.repr.isTestElement_map_iff, FreeGroup.isTestElement_iff_forall_not_mem_isProperRetract]
  refine ⟨fun h R hR hwR ↦ h (R.map b.repr.toMonoidHom)
      ((MulEquiv.isProperRetract_map_iff b.repr).mpr hR) (Subgroup.mem_map_of_mem _ hwR),
    fun h R' hR' hwR' ↦ h (R'.map b.repr.symm.toMonoidHom)
      ((MulEquiv.isProperRetract_map_iff b.repr.symm).mpr hR')
      ⟨b.repr w, hwR', b.repr.symm_apply_apply w⟩⟩

/-- The solvable Baumslag–Solitar group $\mathrm{BS}(1, 2) = \langle a, t \mid t a t^{-1} = a^2
\rangle$ is not a Turner group. -/
theorem not_isTurnerGroup_baumslagSolitar_one_two :
    ¬ Group.IsTurnerGroup (BaumslagSolitar 1 2) :=
  BaumslagSolitar.not_isTurnerGroup_one_two

/-! ### Section 2.1: Free Factors, Simple Words, and Basis Length Minimization -/

/-- In a group `G` admitting a free basis `b₀ : FreeGroupBasis (Fin r) G` of rank `r ≥ 2`, every
primitive element `x : G` is simple (belongs to some proper free factor of `G`). -/
theorem isSimpleElement_of_isPrimitive {G : Type*} [Group G] {r : ℕ} (hr : 2 ≤ r)
    (b₀ : FreeGroupBasis (Fin r) G) {x : G} (hx : Group.IsPrimitive x) :
    Group.IsSimpleElement x := by
  have : Nontrivial (Fin r) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact b₀.isSimpleElement_of_isPrimitive hx

/-- In rank `1`, the standard generator of `FreeGroup (Fin 1)` is primitive yet not simple. -/
theorem isPrimitive_and_not_isSimpleElement_rank_one :
    Group.IsPrimitive (FreeGroup.of (0 : Fin 1)) ∧
      ¬ Group.IsSimpleElement (FreeGroup.of (0 : Fin 1)) :=
  FreeGroup.isPrimitive_and_not_isSimpleElement_fin_one

/-- Every integer power `w ^ k` (`k : ℤ`) of a simple element `w : G` is again simple. -/
theorem isSimpleElement_zpow {G : Type*} [Group G] {w : G}
    (hw : Group.IsSimpleElement w) (k : ℤ) :
    Group.IsSimpleElement (w ^ k) :=
  hw.zpow k

/-- A free basis `b : FreeGroupBasis ι G` minimizes `b.wordLength u` among all free bases of `G`
if and only if `b.wordLength u ≤ b.wordLength (φ u)` for every automorphism `φ : MulAut G`. -/
theorem minimizesLength_iff_forall_mulAut {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (u : G) :
    b.MinimizesLength u ↔ ∀ φ : MulAut G, b.wordLength u ≤ b.wordLength (φ u) :=
  b.minimizesLength_iff_forall_mulAut

/-- If a free basis `b : FreeGroupBasis ι G` minimizes `b.wordLength u`, then `u` is cyclically
reduced with respect to `b`. -/
theorem isCyclicallyReduced_of_minimizesLength {G : Type*} [Group G] {ι : Type*}
    {b : FreeGroupBasis ι G} {u : G} (h : b.MinimizesLength u) :
    b.IsCyclicallyReduced u :=
  FreeGroupBasis.IsCyclicallyReduced.of_minimizesLength h

/-- For any group `G`, the square-commutator subgroup $\{x^2 y \mid x \in G,\, y \in [G, G]\}$ is
characteristic in `G`. -/
theorem squareCommutator_characteristic (G : Type*) [Group G] :
    (Group.squareCommutator G).Characteristic :=
  Group.squareCommutator_characteristic G

/-- Any finite free basis `b : FreeGroupBasis (Fin r) G` minimizes the reduced word length of the
square product $b_0^2 b_1^2 \cdots b_{r-1}^2$. -/
theorem minimizesLength_powerProduct_two {G : Type*} [Group G] {r : ℕ}
    (b : FreeGroupBasis (Fin r) G) :
    b.MinimizesLength (b.powerProduct 2) :=
  b.minimizesLength_powerProduct_two

/-- Any even-rank free basis `b : FreeGroupBasis (Fin (2 * n)) G` minimizes the reduced word
length of the commutator product $[b_0, b_1][b_2, b_3]\cdots [b_{2n-2}, b_{2n-1}]$. -/
theorem minimizesLength_commutatorProduct {G : Type*} [Group G] {n : ℕ}
    (b : FreeGroupBasis (Fin (2 * n)) G) :
    b.MinimizesLength b.commutatorProduct :=
  b.minimizesLength_commutatorProduct

/-! ### Sections 2.2 and 2.3: Whitehead Graphs and Cut Vertices -/

/-- With respect to any free basis `b : FreeGroupBasis ι G`, conjugating `w` or `w⁻¹` by any
`g : G` and inverting `w` leave `b.whiteheadGraph w` unchanged. -/
theorem whiteheadGraph_conj_and_inv {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (g w : G) :
    b.whiteheadGraph (g * w * g⁻¹) = b.whiteheadGraph w ∧
      b.whiteheadGraph (g * w⁻¹ * g⁻¹) = b.whiteheadGraph w ∧
      b.whiteheadGraph w⁻¹ = b.whiteheadGraph w := by
  classical
  exact ⟨b.whiteheadGraph_conj g w,
    by rw [b.whiteheadGraph_conj g w⁻¹, b.whiteheadGraph_inv w],
    b.whiteheadGraph_inv w⟩

/-- If `u, v : G` are cyclically reduced with respect to `b : FreeGroupBasis ι G` and every cyclic
adjacent letter pair of some cyclic rotation `L₁` of `(b.repr u).toWord` appears as a contiguous
two-letter subword of some cyclic rotation `L₂` of `(b.repr v).toWord` or `(b.repr v⁻¹).toWord`,
then `b.whiteheadGraph u ≤ b.whiteheadGraph v`. -/
theorem whiteheadGraph_le_of_rotated_infix {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]
    (b : FreeGroupBasis ι G) {u v : G}
    (hu : b.IsCyclicallyReduced u) (hv : b.IsCyclicallyReduced v)
    {L₁ : List (ι × Bool)} (hL₁ : L₁ ~r (b.repr u).toWord)
    (hsub : ∀ p ∈ FreeGroup.cyclicAdjPairs L₁,
      ∃ L₂ : List (ι × Bool),
        (L₂ ~r (b.repr v).toWord ∨ L₂ ~r (b.repr v⁻¹).toWord) ∧ [p.1, p.2] <:+: L₂) :
    b.whiteheadGraph u ≤ b.whiteheadGraph v :=
  b.whiteheadGraph_le_of_rotated_infix hu hv hL₁ hsub

/-- If `b.whiteheadGraph w₁ ≤ b.whiteheadGraph w₂`, then every disconnecting vertex of
`b.whiteheadGraph w₂` is also a disconnecting vertex of `b.whiteheadGraph w₁`. -/
theorem isDisconnectingVertex_whiteheadGraph_of_le {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) {w₁ w₂ : G}
    (hle : b.whiteheadGraph w₁ ≤ b.whiteheadGraph w₂) {v : ι × Bool}
    (hv : (b.whiteheadGraph w₂).IsDisconnectingVertex v) :
    (b.whiteheadGraph w₁).IsDisconnectingVertex v :=
  b.isDisconnectingVertex_whiteheadGraph_of_le hle hv

/-- If `b.whiteheadGraph w₁ ≤ b.whiteheadGraph w₂` and `b.whiteheadGraph w₁` has no disconnecting
vertex, then `b.whiteheadGraph w₂` also has no disconnecting vertex. -/
theorem not_hasDisconnectingVertex_whiteheadGraph_of_le {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) {w₁ w₂ : G}
    (hle : b.whiteheadGraph w₁ ≤ b.whiteheadGraph w₂)
    (hno : ¬ (b.whiteheadGraph w₁).HasDisconnectingVertex) :
    ¬ (b.whiteheadGraph w₂).HasDisconnectingVertex :=
  fun h2 ↦ hno (b.hasDisconnectingVertex_whiteheadGraph_of_le hle h2)

/-- For any finite free basis `b : FreeGroupBasis (Fin r) G`, if `w : G` is not simple and
`b.wordLength w ≤ b.wordLength (φ w)` for all `φ : MulAut G`, then `b.whiteheadGraph w` has no
disconnecting vertex. -/
theorem not_hasDisconnectingVertex_whiteheadGraph_of_forall_mulAut {G : Type*} [Group G] {r : ℕ}
    (b : FreeGroupBasis (Fin r) G) {w : G}
    (hnsimp : ¬ Group.IsSimpleElement w)
    (hmin : ∀ φ : MulAut G, b.wordLength w ≤ b.wordLength (φ w)) :
    ¬ (b.whiteheadGraph w).HasDisconnectingVertex :=
  b.not_hasDisconnectingVertex_whiteheadGraph_of_forall_mulAut hnsimp hmin

/-- For any finite free basis `b : FreeGroupBasis (Fin r) G`, if `w : G` is not simple and `b`
minimizes `b.wordLength w`, then `b.whiteheadGraph w` has no disconnecting vertex. -/
theorem not_hasDisconnectingVertex_whiteheadGraph_of_minimizesLength {G : Type*} [Group G] {r : ℕ}
    (b : FreeGroupBasis (Fin r) G) {w : G}
    (hnsimp : ¬ Group.IsSimpleElement w) (hmin : b.MinimizesLength w) :
    ¬ (b.whiteheadGraph w).HasDisconnectingVertex :=
  b.not_hasDisconnectingVertex_whiteheadGraph_of_minimizesLength hnsimp hmin

end Papers.arxiv_2408_13449
