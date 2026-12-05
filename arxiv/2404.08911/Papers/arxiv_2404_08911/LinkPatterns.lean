module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Weber, "Link patterns and elliptic
   Hecke algebra", arXiv:2404.08911, https://arxiv.org/abs/2404.08911, DOI:
   https://doi.org/10.1112/jlms.70648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Link Patterns, 2-Nilpotent Orbits, Node Weights, and Minimal-Length Representatives

Combinatorial foundations for Andrzej Weber's *Link patterns and elliptic Hecke algebra*
(`arXiv:2404.08911`): labelled and unlabelled link patterns, commuting actions of `S_r × S_m`,
2-nilpotent matrices and `B_m`-orbits, paired-permutation stabilizers, additive node weights and
the six moves, minimal-length representatives, inversion-weight multiset invariance, and the
extension map to balanced patterns `(2(m - r), m - r)`. All results use standard Lean axioms.
-/

namespace Papers.arxiv_2404_08911

open Matrix TauCeti

public section

/-! ### 1. Link patterns and labelled link patterns -/

/-- A labelled link pattern of size `m` and rank `r`: `r` arcs `(source k, target k)` with
pairwise distinct endpoints in `Fin m`. -/
@[ext]
structure LabelledLinkPattern (m r : ℕ) where
  /-- Source node of each arc. -/
  source : Fin r → Fin m
  /-- Target node of each arc. -/
  target : Fin r → Fin m
  /-- Distinct arcs have distinct sources. -/
  source_injective : Function.Injective source
  /-- Distinct arcs have distinct targets. -/
  target_injective : Function.Injective target
  /-- No node is both a source and a target. -/
  disjoint_source_target : ∀ i j : Fin r, source i ≠ target j

namespace LabelledLinkPattern

variable {m r : ℕ}

/-- Every labelled link pattern of size `m` and rank `r` satisfies `2 * r ≤ m`. -/
theorem two_mul_le (P : LabelledLinkPattern m r) : 2 * r ≤ m := by
  have hinj : Function.Injective (Sum.elim P.source P.target) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (P.source_injective h)
    · exact absurd h (P.disjoint_source_target i j)
    · exact absurd h.symm (P.disjoint_source_target j i)
    · exact congrArg Sum.inr (P.target_injective h)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega

/-- Underlying unlabelled link pattern (set of source-target pairs). -/
def toLinkPattern (P : LabelledLinkPattern m r) : Finset (Fin m × Fin m) :=
  Finset.univ.image fun k ↦ (P.source k, P.target k)

theorem toLinkPattern_def (P : LabelledLinkPattern m r) :
    P.toLinkPattern = Finset.univ.image fun k ↦ (P.source k, P.target k) := by rfl

@[simp]
theorem mem_toLinkPattern (P : LabelledLinkPattern m r) (p : Fin m × Fin m) :
    p ∈ P.toLinkPattern ↔ ∃ k : Fin r, P.source k = p.1 ∧ P.target k = p.2 := by
  simp [toLinkPattern_def, Prod.ext_iff]

@[simp]
theorem card_toLinkPattern (P : LabelledLinkPattern m r) : P.toLinkPattern.card = r := by
  rw [toLinkPattern_def, Finset.card_image_of_injective _
    (fun _ _ h ↦ P.source_injective (congrArg Prod.fst h))]; simp

/-- Nodes in `Fin m` that are neither a source nor a target of any arc. -/
def looseNodes (P : LabelledLinkPattern m r) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ (∀ k : Fin r, P.source k ≠ i) ∧ (∀ k : Fin r, P.target k ≠ i)

theorem looseNodes_def (P : LabelledLinkPattern m r) :
    P.looseNodes = Finset.univ.filter fun i ↦
      (∀ k : Fin r, P.source k ≠ i) ∧ (∀ k : Fin r, P.target k ≠ i) := by rfl

@[simp]
theorem mem_looseNodes (P : LabelledLinkPattern m r) (i : Fin m) :
    i ∈ P.looseNodes ↔ (∀ k : Fin r, P.source k ≠ i) ∧ (∀ k : Fin r, P.target k ≠ i) := by
  simp [looseNodes_def]

@[simp]
theorem card_looseNodes (P : LabelledLinkPattern m r) : P.looseNodes.card = m - 2 * r := by
  have h2r : 2 * r ≤ m := P.two_mul_le
  have hdisj : Disjoint (Finset.univ.image P.source) (Finset.univ.image P.target) := by
    rw [Finset.disjoint_left]; intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, hj⟩
    exact P.disjoint_source_target i j hj.symm
  have hcompl : P.looseNodes = (Finset.univ.image P.source ∪ Finset.univ.image P.target)ᶜ := by
    ext i; simp
  rw [hcompl, Finset.card_compl, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ P.source_injective,
    Finset.card_image_of_injective _ P.target_injective]
  simp only [Finset.card_univ, Fintype.card_fin]; omega

end LabelledLinkPattern

/-- A finset of pairs in `Fin m × Fin m` is an unlabelled link pattern of rank `r` if it arises
from some `LabelledLinkPattern m r`. -/
def IsLinkPattern (m r : ℕ) (S : Finset (Fin m × Fin m)) : Prop :=
  ∃ P : LabelledLinkPattern m r, P.toLinkPattern = S

theorem isLinkPattern_def (m r : ℕ) (S : Finset (Fin m × Fin m)) :
    IsLinkPattern m r S = ∃ P : LabelledLinkPattern m r, P.toLinkPattern = S := by rfl

theorem isLinkPattern_iff (m r : ℕ) (S : Finset (Fin m × Fin m)) :
    IsLinkPattern m r S ↔
      S.card = r ∧ (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) ∧
      (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p = q) ∧ (∀ p ∈ S, ∀ q ∈ S, p.1 ≠ q.2) := by
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨P.card_toLinkPattern, fun p hp q hq h1 ↦ ?_, fun p hp q hq h2 ↦ ?_,
      fun p hp q hq ↦ ?_⟩
    · rcases (P.mem_toLinkPattern p).mp hp with ⟨i, hi1, hi2⟩
      rcases (P.mem_toLinkPattern q).mp hq with ⟨j, hj1, hj2⟩
      have hij := P.source_injective (hi1.trans (h1.trans hj1.symm))
      exact Prod.ext h1 (hi2.symm.trans (hij ▸ hj2))
    · rcases (P.mem_toLinkPattern p).mp hp with ⟨i, hi1, hi2⟩
      rcases (P.mem_toLinkPattern q).mp hq with ⟨j, hj1, hj2⟩
      have hij := P.target_injective (hi2.trans (h2.trans hj2.symm))
      exact Prod.ext (hi1.symm.trans (hij ▸ hj1)) h2
    · rcases (P.mem_toLinkPattern p).mp hp with ⟨i, hi1, _⟩
      rcases (P.mem_toLinkPattern q).mp hq with ⟨j, _, hj2⟩
      rw [← hi1, ← hj2]; exact P.disjoint_source_target i j
  · rintro ⟨hcard, hsrc, htgt, hdisj⟩
    let e : Fin r ≃ {p // p ∈ S} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    refine ⟨⟨fun k ↦ (e k).1.1, fun k ↦ (e k).1.2,
      fun i j h ↦ e.injective (Subtype.ext (hsrc _ (e i).2 _ (e j).2 h)),
      fun i j h ↦ e.injective (Subtype.ext (htgt _ (e i).2 _ (e j).2 h)),
      fun i j ↦ hdisj _ (e i).2 _ (e j).2⟩, ?_⟩
    ext p; simp only [LabelledLinkPattern.mem_toLinkPattern]
    exact ⟨fun ⟨k, h1, h2⟩ ↦ (Prod.ext h1.symm h2.symm : p = (e k).1) ▸ (e k).2,
      fun hp ↦ ⟨e.symm ⟨p, hp⟩, by simp, by simp⟩⟩

/-- Minimal labelled link pattern `P_{m, r}^{min}`: targets `0 .. r-1`, sources `m-r .. m-1`. -/
def minLinkPattern (m r : ℕ) (h : 2 * r ≤ m) : LabelledLinkPattern m r where
  source k := ⟨m - r + k.1, by omega⟩
  target k := ⟨k.1, by omega⟩
  source_injective _ _ hij := Fin.ext (by simp only [Fin.mk.injEq] at hij; omega)
  target_injective _ _ hij := Fin.ext (by simpa only [Fin.mk.injEq] using hij)
  disjoint_source_target _ _ hij := by simp only [Fin.mk.injEq] at hij; omega

@[simp]
theorem minLinkPattern_source (m r : ℕ) (h : 2 * r ≤ m) (k : Fin r) :
    (minLinkPattern m r h).source k = ⟨m - r + k.1, by omega⟩ := by rfl

@[simp]
theorem minLinkPattern_target (m r : ℕ) (h : 2 * r ≤ m) (k : Fin r) :
    (minLinkPattern m r h).target k = ⟨k.1, by omega⟩ := by rfl

theorem mem_looseNodes_minLinkPattern (m r : ℕ) (h : 2 * r ≤ m) (i : Fin m) :
    i ∈ (minLinkPattern m r h).looseNodes ↔ r ≤ i.1 ∧ i.1 < m - r := by
  simp only [LabelledLinkPattern.mem_looseNodes, minLinkPattern_source, minLinkPattern_target]
  refine ⟨fun ⟨hs, ht⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
  · by_contra hlt; exact ht ⟨i.1, by omega⟩ (Fin.ext rfl)
  · by_contra hge; exact hs ⟨i.1 - (m - r), by omega⟩ (Fin.ext (by dsimp; omega))
  · have := congrArg Fin.val hk; dsimp at this; omega
  · have := congrArg Fin.val hk; dsimp at this; omega

/-! ### 2. Actions of `Equiv.Perm (Fin m)` and `Equiv.Perm (Fin r)` -/

/-- Left action of `Equiv.Perm (Fin m)` relabelling nodes. -/
instance instMulActionPermNodes (m r : ℕ) :
    MulAction (Equiv.Perm (Fin m)) (LabelledLinkPattern m r) where
  smul w P := ⟨fun k ↦ w (P.source k), fun k ↦ w (P.target k),
    w.injective.comp P.source_injective, w.injective.comp P.target_injective,
    fun i j h ↦ P.disjoint_source_target i j (w.injective h)⟩
  one_smul _ := by ext k <;> rfl
  mul_smul _ _ _ := by ext k <;> rfl

/-- Left action of `Equiv.Perm (Fin r)` permuting arc labels. -/
instance instMulActionPermLabels (m r : ℕ) :
    MulAction (Equiv.Perm (Fin r)) (LabelledLinkPattern m r) where
  smul σ P := ⟨fun k ↦ P.source (σ⁻¹ k), fun k ↦ P.target (σ⁻¹ k),
    P.source_injective.comp σ⁻¹.injective, P.target_injective.comp σ⁻¹.injective,
    fun i j ↦ P.disjoint_source_target (σ⁻¹ i) (σ⁻¹ j)⟩
  one_smul _ := by ext k <;> rfl
  mul_smul σ₁ σ₂ P := LabelledLinkPattern.ext
    (funext fun k ↦ congrArg P.source (by simp [_root_.mul_inv_rev]))
    (funext fun k ↦ congrArg P.target (by simp [_root_.mul_inv_rev]))

@[simp]
theorem perm_smul_source {m r : ℕ} (w : Equiv.Perm (Fin m)) (P : LabelledLinkPattern m r)
    (k : Fin r) : (w • P).source k = w (P.source k) := by rfl

@[simp]
theorem perm_smul_target {m r : ℕ} (w : Equiv.Perm (Fin m)) (P : LabelledLinkPattern m r)
    (k : Fin r) : (w • P).target k = w (P.target k) := by rfl

@[simp]
theorem label_smul_source {m r : ℕ} (σ : Equiv.Perm (Fin r)) (P : LabelledLinkPattern m r)
    (k : Fin r) : (σ • P).source k = P.source (σ⁻¹ k) := by rfl

@[simp]
theorem label_smul_target {m r : ℕ} (σ : Equiv.Perm (Fin r)) (P : LabelledLinkPattern m r)
    (k : Fin r) : (σ • P).target k = P.target (σ⁻¹ k) := by rfl

/-- The label-permutation action and node-permutation action commute. -/
instance instSMulCommClassLabelNode (m r : ℕ) :
    SMulCommClass (Equiv.Perm (Fin r)) (Equiv.Perm (Fin m)) (LabelledLinkPattern m r) where
  smul_comm _ _ _ := by ext k <;> rfl

/-- Combined left action of `Equiv.Perm (Fin r) × Equiv.Perm (Fin m)`. -/
instance instMulActionProdPerm (m r : ℕ) :
    MulAction (Equiv.Perm (Fin r) × Equiv.Perm (Fin m)) (LabelledLinkPattern m r) where
  smul g P := g.1 • (g.2 • P)
  one_smul P := by change (1 : Equiv.Perm (Fin r)) • ((1 : Equiv.Perm (Fin m)) • P) = P; simp
  mul_smul g₁ g₂ P := by
    change (g₁.1 * g₂.1) • ((g₁.2 * g₂.2) • P) = g₁.1 • (g₁.2 • (g₂.1 • (g₂.2 • P)))
    rw [mul_smul, mul_smul, smul_comm g₂.1 g₁.2]

@[simp]
theorem prod_smul_eq {m r : ℕ} (σ : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin m))
    (P : LabelledLinkPattern m r) : (σ, w) • P = σ • (w • P) := by rfl

@[simp]
theorem label_smul_toLinkPattern {m r : ℕ} (σ : Equiv.Perm (Fin r))
    (P : LabelledLinkPattern m r) : (σ • P).toLinkPattern = P.toLinkPattern := by
  ext p; simp only [LabelledLinkPattern.mem_toLinkPattern, label_smul_source, label_smul_target]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ⁻¹ k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨σ k, by simpa using hk⟩⟩

theorem mem_looseNodes_perm_smul {m r : ℕ} (w : Equiv.Perm (Fin m))
    (P : LabelledLinkPattern m r) (i : Fin m) :
    i ∈ (w • P).looseNodes ↔ w⁻¹ i ∈ P.looseNodes := by
  simp only [LabelledLinkPattern.mem_looseNodes, perm_smul_source, perm_smul_target]
  exact ⟨fun ⟨hs, ht⟩ ↦ ⟨fun k h ↦ hs k (by simpa using congrArg w h),
      fun k h ↦ ht k (by simpa using congrArg w h)⟩,
    fun ⟨hs, ht⟩ ↦ ⟨fun k h ↦ hs k (by simpa using congrArg (w⁻¹ : Equiv.Perm (Fin m)) h),
      fun k h ↦ ht k (by simpa using congrArg (w⁻¹ : Equiv.Perm (Fin m)) h)⟩⟩

@[simp]
theorem looseNodes_label_smul {m r : ℕ} (σ : Equiv.Perm (Fin r))
    (P : LabelledLinkPattern m r) : (σ • P).looseNodes = P.looseNodes := by
  ext i; simp only [LabelledLinkPattern.mem_looseNodes, label_smul_source, label_smul_target]
  exact ⟨fun ⟨hs, ht⟩ ↦ ⟨fun k ↦ by simpa using hs (σ k), fun k ↦ by simpa using ht (σ k)⟩,
         fun ⟨hs, ht⟩ ↦ ⟨fun k ↦ hs (σ⁻¹ k), fun k ↦ ht (σ⁻¹ k)⟩⟩

/-- `w ∈ S_m` preserves the order of loose nodes `{r, ..., m - r - 1}`. -/
def PreservesLooseOrder (m r : ℕ) (w : Equiv.Perm (Fin m)) : Prop :=
  ∀ i j : Fin m, r ≤ i.1 → i < j → j.1 < m - r → w i < w j

theorem preservesLooseOrder_def (m r : ℕ) (w : Equiv.Perm (Fin m)) :
    PreservesLooseOrder m r w =
      ∀ i j : Fin m, r ≤ i.1 → i < j → j.1 < m - r → w i < w j := by rfl

/-- `w ∈ S_m` fixes every loose node `{r, ..., m - r - 1}`. -/
def FixesLooseNodes (m r : ℕ) (w : Equiv.Perm (Fin m)) : Prop :=
  ∀ i : Fin m, r ≤ i.1 → i.1 < m - r → w i = i

theorem fixesLooseNodes_def (m r : ℕ) (w : Equiv.Perm (Fin m)) :
    FixesLooseNodes m r w = ∀ i : Fin m, r ≤ i.1 → i.1 < m - r → w i = i := by rfl

theorem FixesLooseNodes.preservesLooseOrder {m r : ℕ} {w : Equiv.Perm (Fin m)}
    (hw : FixesLooseNodes m r w) : PreservesLooseOrder m r w := fun i j hi hij hj ↦ by
  rw [hw i hi (lt_trans hij hj), hw j (le_trans hi (le_of_lt hij)) hj]; exact hij

/-- Transitivity: every labelled link pattern `P` is `w • minLinkPattern` for a loose-order
preserving permutation `w ∈ S_m`. -/
theorem exists_perm_smul_minLinkPattern {m r : ℕ} (P : LabelledLinkPattern m r) :
    ∃ w : Equiv.Perm (Fin m),
      w • minLinkPattern m r P.two_mul_le = P ∧ PreservesLooseOrder m r w := by
  have h2r : 2 * r ≤ m := P.two_mul_le
  let eL : Fin (m - 2 * r) ≃o {x : Fin m // x ∈ P.looseNodes} :=
    P.looseNodes.orderIsoOfFin P.card_looseNodes
  let f : Fin m → Fin m := fun i ↦
    if hi : i.1 < r then P.target ⟨i.1, hi⟩
    else if _ : i.1 < m - r then (eL ⟨i.1 - r, by omega⟩).1
    else P.source ⟨i.1 - (m - r), by omega⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    dsimp only [f] at hij; split_ifs at hij with hi1 hj1 hj2 hi2 hj3 hj4 hi3 hj5
    · exact Fin.ext (by simpa using congrArg Fin.val (P.target_injective hij))
    · exact absurd hij (((P.mem_looseNodes _).mp (eL _).2).2 _)
    · exact absurd hij.symm (P.disjoint_source_target _ _)
    · exact absurd hij.symm (((P.mem_looseNodes _).mp (eL _).2).2 _)
    · have := congrArg Fin.val (eL.injective (Subtype.ext hij)); dsimp at this
      exact Fin.ext (by omega)
    · exact absurd hij.symm (((P.mem_looseNodes _).mp (eL _).2).1 _)
    · exact absurd hij (P.disjoint_source_target _ _)
    · exact absurd hij (((P.mem_looseNodes _).mp (eL _).2).1 _)
    · have := congrArg Fin.val (P.source_injective hij); dsimp at this; exact Fin.ext (by omega)
  let w : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨w, ?_, ?_⟩
  · apply LabelledLinkPattern.ext <;> funext k
    · change f ⟨m - r + k.1, by omega⟩ = P.source k
      simp only [f, show ¬ (m - r + k.1 < r) by omega, show ¬ (m - r + k.1 < m - r) by omega,
        ↓reduceDIte]; congr 1; exact Fin.ext (by simp)
    · change f ⟨k.1, by omega⟩ = P.target k; simp only [f, k.2, ↓reduceDIte]
  · intro i j hi hij hj; change f i < f j
    have hi2 : i.1 < m - r := lt_trans hij hj
    simp only [f, show ¬ i.1 < r by omega, hi2, show ¬ j.1 < r by omega, hj, ↓reduceDIte]
    exact eL.strictMono (Fin.mk_lt_mk.mpr (by omega))

/-! ### 3. 2-nilpotent matrices, block embeddings, and `B_m`-orbits -/

private def finTwoMulEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

private theorem finTwoMulEquiv_symm_lt {n : ℕ} (i : Fin (2 * n)) (hi : i.1 < n) :
    (finTwoMulEquiv n).symm i = Sum.inl ⟨i.1, hi⟩ :=
  (finTwoMulEquiv n).injective (by simp [finTwoMulEquiv])

private theorem finTwoMulEquiv_symm_ge {n : ℕ} (i : Fin (2 * n)) (hi : n ≤ i.1) :
    (finTwoMulEquiv n).symm i = Sum.inr ⟨i.1 - n, by omega⟩ :=
  (finTwoMulEquiv n).injective (by simp [finTwoMulEquiv, Fin.ext_iff]; omega)

/-- Block embedding `A ↦ [[0, A], [0, 0]]` of `n × n` matrices into `2n × 2n` matrices. -/
def blockEmbed {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  (Matrix.fromBlocks 0 A 0 0).reindex (finTwoMulEquiv n) (finTwoMulEquiv n)

theorem blockEmbed_def {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    blockEmbed A = fun i j ↦
      if hi : i.1 < n then
        if hj : n ≤ j.1 then A ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩ else 0
      else 0 := by
  ext i j
  change Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) A 0 0
    ((finTwoMulEquiv n).symm i) ((finTwoMulEquiv n).symm j) = _
  split_ifs with hi hj
  · rw [finTwoMulEquiv_symm_lt i hi, finTwoMulEquiv_symm_ge j hj]; rfl
  · rw [finTwoMulEquiv_symm_lt i hi, finTwoMulEquiv_symm_lt j (by omega)]; rfl
  · by_cases hj' : j.1 < n
    · rw [finTwoMulEquiv_symm_ge i (by omega), finTwoMulEquiv_symm_lt j hj']; rfl
    · rw [finTwoMulEquiv_symm_ge i (by omega), finTwoMulEquiv_symm_ge j (by omega)]; rfl

@[simp]
theorem blockEmbed_apply {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin (2 * n)) :
    blockEmbed A i j =
      if hi : i.1 < n then
        if hj : n ≤ j.1 then A ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩ else 0
      else 0 := by rw [blockEmbed_def]

/-- Every block-embedded matrix is 2-nilpotent: `ι(A)^2 = 0`. -/
theorem blockEmbed_sq_eq_zero {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin n) (Fin n) R) : blockEmbed A * blockEmbed A = 0 := by
  change (Matrix.fromBlocks 0 A 0 0).submatrix (finTwoMulEquiv n).symm (finTwoMulEquiv n).symm *
    (Matrix.fromBlocks 0 A 0 0).submatrix (finTwoMulEquiv n).symm (finTwoMulEquiv n).symm = 0
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_zero]

/-- The 2-nilpotent matrix `N_P` with entry `1` at `(P.target k, P.source k)` and `0` elsewhere.
-/
def patternMatrix {m r : ℕ} {R : Type*} [Zero R] [One R] (P : LabelledLinkPattern m r) :
    Matrix (Fin m) (Fin m) R :=
  fun i j ↦ if ∃ k : Fin r, P.target k = i ∧ P.source k = j then 1 else 0

theorem patternMatrix_def {m r : ℕ} {R : Type*} [Zero R] [One R] (P : LabelledLinkPattern m r) :
    patternMatrix (R := R) P =
      fun i j ↦ if ∃ k : Fin r, P.target k = i ∧ P.source k = j then 1 else 0 := by rfl

@[simp]
theorem patternMatrix_apply {m r : ℕ} {R : Type*} [Zero R] [One R]
    (P : LabelledLinkPattern m r) (i j : Fin m) :
    patternMatrix (R := R) P i j =
      if ∃ k : Fin r, P.target k = i ∧ P.source k = j then 1 else 0 := by rfl

theorem patternMatrix_target_source {m r : ℕ} {R : Type*} [Zero R] [One R]
    (P : LabelledLinkPattern m r) (k : Fin r) :
    patternMatrix (R := R) P (P.target k) (P.source k) = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl, rfl⟩ h

/-- Every link pattern matrix is 2-nilpotent: `N_P^2 = 0`. -/
theorem patternMatrix_sq_eq_zero {m r : ℕ} {R : Type*} [Semiring R]
    (P : LabelledLinkPattern m r) :
    patternMatrix (R := R) P * patternMatrix (R := R) P = 0 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases h1 : ∃ k₁ : Fin r, P.target k₁ = i ∧ P.source k₁ = l
  · rcases h1 with ⟨k₁, _, hs⟩
    have h2 : ¬ ∃ k₂ : Fin r, P.target k₂ = l ∧ P.source k₂ = j :=
      fun ⟨k₂, ht, _⟩ ↦ P.disjoint_source_target k₁ k₂ (hs.trans ht.symm)
    simp [patternMatrix_apply, h2]
  · simp [patternMatrix_apply, h1]

/-- Conjugation by `M_w = w⁻¹.toPEquiv.toMatrix = Matrix.permMatrixHom w` acts as `w • P`. -/
theorem patternMatrix_perm_smul {m r : ℕ} {R : Type*} [Semiring R]
    (w : Equiv.Perm (Fin m)) (P : LabelledLinkPattern m r) :
    patternMatrix (R := R) (w • P) =
      w⁻¹.toPEquiv.toMatrix * patternMatrix (R := R) P * w.toPEquiv.toMatrix := by
  ext i j
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.submatrix_apply, id_eq, patternMatrix_apply,
    perm_smul_target, perm_smul_source]
  congr 1
  exact propext ⟨fun ⟨k, ht, hs⟩ ↦ ⟨k, by simp [← ht], by simp [← hs]⟩,
    fun ⟨k, ht, hs⟩ ↦ ⟨k, by simpa using congrArg w ht, by simpa using congrArg w hs⟩⟩

theorem patternMatrix_perm_smul_hom {m r : ℕ} {R : Type*} [Semiring R]
    (w : Equiv.Perm (Fin m)) (P : LabelledLinkPattern m r) :
    patternMatrix (R := R) (w • P) =
      Matrix.permMatrixHom w * patternMatrix (R := R) P * Matrix.permMatrixHom w⁻¹ := by
  rw [patternMatrix_perm_smul]; rfl

/-- Relabelling arcs leaves the pattern matrix unchanged. -/
theorem patternMatrix_label_smul {m r : ℕ} {R : Type*} [Zero R] [One R]
    (σ : Equiv.Perm (Fin r)) (P : LabelledLinkPattern m r) :
    patternMatrix (R := R) (σ • P) = patternMatrix (R := R) P := by
  ext i j; simp only [patternMatrix_apply, label_smul_target, label_smul_source]
  congr 1
  exact propext ⟨fun ⟨k, h⟩ ↦ ⟨σ⁻¹ k, h⟩, fun ⟨k, h⟩ ↦ ⟨σ k, by simpa using h⟩⟩

/-- Closure `X_{m, r}^{min}` of the minimal `B_m`-orbit:
`{A | ∀ i j, j < m - r + i → A i j = 0}`. -/
def minOrbitClosure (m r : ℕ) (_h : 2 * r ≤ m) (R : Type*) [Zero R] :
    Set (Matrix (Fin m) (Fin m) R) :=
  {A | ∀ i j : Fin m, j.1 < m - r + i.1 → A i j = 0}

theorem minOrbitClosure_def (m r : ℕ) (h : 2 * r ≤ m) (R : Type*) [Zero R] :
    minOrbitClosure m r h R = {A | ∀ i j : Fin m, j.1 < m - r + i.1 → A i j = 0} := by rfl

@[simp]
theorem mem_minOrbitClosure {m r : ℕ} {h : 2 * r ≤ m} {R : Type*} [Zero R]
    {A : Matrix (Fin m) (Fin m) R} :
    A ∈ minOrbitClosure m r h R ↔ ∀ i j : Fin m, j.1 < m - r + i.1 → A i j = 0 := by exact Iff.rfl

theorem patternMatrix_minLinkPattern_mem_minOrbitClosure (m r : ℕ) (h : 2 * r ≤ m)
    (R : Type*) [Zero R] [One R] :
    patternMatrix (R := R) (minLinkPattern m r h) ∈ minOrbitClosure m r h R := by
  intro i j hij; simp only [patternMatrix_apply, minLinkPattern_target, minLinkPattern_source]
  refine ite_eq_right_iff.mpr fun ⟨k, h1, h2⟩ ↦ ?_
  have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega

/-- Every matrix in `minOrbitClosure m r h R` is 2-nilpotent. -/
theorem minOrbitClosure_sq_eq_zero {m r : ℕ} {h : 2 * r ≤ m} {R : Type*}
    [NonUnitalNonAssocSemiring R] {A : Matrix (Fin m) (Fin m) R}
    (hA : A ∈ minOrbitClosure m r h R) : A * A = 0 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.1 < m - r + i.1
  · rw [hA i k hk, zero_mul]
  · rw [hA k j (by omega), mul_zero]

/-- Conjugation by `TauCeti.upperTriangularGroup (Fin m) K` preserves `minOrbitClosure`. -/
theorem conj_mem_minOrbitClosure {m r : ℕ} {h : 2 * r ≤ m} {K : Type*} [CommRing K]
    (g : upperTriangularGroup (Fin m) K) {A : Matrix (Fin m) (Fin m) K}
    (hA : A ∈ minOrbitClosure m r h K) :
    ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * A *
      (((g : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) ∈
      minOrbitClosure m r h K := by
  have hg := UpperTriangularGroup.isUpperTriangular g
  have hginv :
      (((g : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).IsUpperTriangular := by
    rw [← Subgroup.coe_inv]; exact UpperTriangularGroup.isUpperTriangular g⁻¹
  intro i j hij; simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hlj : j < l
  · rw [hginv hlj, mul_zero]
  · rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · rw [hg hki, zero_mul, zero_mul]
    · have : i.1 ≤ k.1 := Fin.le_def.mp (not_lt.mp hki)
      have : l.1 ≤ j.1 := Fin.le_def.mp (not_lt.mp hlj)
      rw [hA k l (by omega), mul_zero, zero_mul]

/-- Conjugation by `GL (Fin m) K` preserves 2-nilpotency. -/
theorem conj_sq_eq_zero {m : ℕ} {K : Type*} [CommRing K]
    (g : GL (Fin m) K) {A : Matrix (Fin m) (Fin m) K} (hA : A * A = 0) :
    ((g : Matrix (Fin m) (Fin m) K) * A * ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) *
      ((g : Matrix (Fin m) (Fin m) K) * A *
        ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) = 0 := by
  have hinv : ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      (g : Matrix (Fin m) (Fin m) K) = 1 := by simp
  calc
    _ = (g : Matrix (Fin m) (Fin m) K) * A *
          (((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (g : Matrix (Fin m) (Fin m) K)) *
          A * (g⁻¹ : GL (Fin m) K) := by simp only [Matrix.mul_assoc]
    _ = (g : Matrix (Fin m) (Fin m) K) * (A * A) * (g⁻¹ : GL (Fin m) K) := by
          rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.mul_zero, Matrix.zero_mul]

private def blockDiagMat {n : ℕ} {R : Type*} [Zero R] (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  (Matrix.fromBlocks M₁ 0 0 M₂).reindex (finTwoMulEquiv n) (finTwoMulEquiv n)

/-- Under `blockEmbed`, the `(B_n × B_n)`-orbit of `A` lies in the `B_{2n}`-conjugation orbit of
`blockEmbed A`. -/
theorem blockEmbed_borel_orbit_subset {n : ℕ} {K : Type*} [CommRing K]
    (g₁ g₂ : upperTriangularGroup (Fin n) K) (A : Matrix (Fin n) (Fin n) K) :
    ∃ g : upperTriangularGroup (Fin (2 * n)) K,
      blockEmbed (((g₁ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * A *
        (((g₂ : GL (Fin n) K)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) =
      ((g : GL (Fin (2 * n)) K) : Matrix (Fin (2 * n)) (Fin (2 * n)) K) * blockEmbed A *
        (((g : GL (Fin (2 * n)) K)⁻¹ : GL (Fin (2 * n)) K) :
          Matrix (Fin (2 * n)) (Fin (2 * n)) K) := by
  let M₁ : Matrix (Fin n) (Fin n) K := (g₁ : GL (Fin n) K)
  let M₂ : Matrix (Fin n) (Fin n) K := (g₂ : GL (Fin n) K)
  let M₁i : Matrix (Fin n) (Fin n) K := ((g₁ : GL (Fin n) K)⁻¹ : GL (Fin n) K)
  let M₂i : Matrix (Fin n) (Fin n) K := ((g₂ : GL (Fin n) K)⁻¹ : GL (Fin n) K)
  have h1m : M₁ * M₁i = 1 := by simp [M₁, M₁i]
  have h1i : M₁i * M₁ = 1 := by simp [M₁, M₁i]
  have h2m : M₂ * M₂i = 1 := by simp [M₂, M₂i]
  have h2i : M₂i * M₂ = 1 := by simp [M₂, M₂i]
  let gGL : GL (Fin (2 * n)) K := ⟨blockDiagMat M₁ M₂, blockDiagMat M₁i M₂i,
    by change (Matrix.fromBlocks M₁ 0 0 M₂).submatrix _ _ *
        (Matrix.fromBlocks M₁i 0 0 M₂i).submatrix _ _ = 1
       rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
       simp [h1m, h2m, Matrix.fromBlocks_one],
    by change (Matrix.fromBlocks M₁i 0 0 M₂i).submatrix _ _ *
        (Matrix.fromBlocks M₁ 0 0 M₂).submatrix _ _ = 1
       rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
       simp [h1i, h2i, Matrix.fromBlocks_one]⟩
  have hgmem : gGL ∈ upperTriangularGroup (Fin (2 * n)) K := by
    rw [UpperTriangularGroup.mem_iff]; intro i j hij
    have hlt : j.1 < i.1 := hij
    change Matrix.fromBlocks M₁ (0 : Matrix (Fin n) (Fin n) K) 0 M₂
      ((finTwoMulEquiv n).symm i) ((finTwoMulEquiv n).symm j) = 0
    by_cases hi : i.1 < n
    · rw [finTwoMulEquiv_symm_lt i hi, finTwoMulEquiv_symm_lt j (by omega)]
      exact UpperTriangularGroup.isUpperTriangular g₁ (Fin.mk_lt_mk.mpr hlt)
    · by_cases hj : j.1 < n
      · rw [finTwoMulEquiv_symm_ge i (by omega), finTwoMulEquiv_symm_lt j hj]; rfl
      · rw [finTwoMulEquiv_symm_ge i (by omega), finTwoMulEquiv_symm_ge j (by omega)]
        exact UpperTriangularGroup.isUpperTriangular g₂ (Fin.mk_lt_mk.mpr (by omega))
  refine ⟨⟨gGL, hgmem⟩, ?_⟩
  change (Matrix.fromBlocks 0 (M₁ * A * M₂i) 0 0).submatrix _ _ =
    (Matrix.fromBlocks M₁ 0 0 M₂).submatrix _ _ *
      (Matrix.fromBlocks 0 A 0 0).submatrix _ _ *
      (Matrix.fromBlocks M₁i 0 0 M₂i).submatrix _ _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp

/-! ### 4. Stabilizer characterization, paired permutations, and node weights -/

private def pairedPermFun (m r : ℕ) (h : 2 * r ≤ m) (σ : Equiv.Perm (Fin r)) (i : Fin m) :
    Fin m :=
  if hi : i.1 < r then ⟨(σ ⟨i.1, hi⟩).1, by omega⟩
  else if _ : i.1 < m - r then i
  else ⟨m - r + (σ ⟨i.1 - (m - r), by omega⟩).1, by omega⟩

private theorem pairedPermFun_mul (m r : ℕ) (h : 2 * r ≤ m) (σ₁ σ₂ : Equiv.Perm (Fin r))
    (i : Fin m) :
    pairedPermFun m r h (σ₁ * σ₂) i = pairedPermFun m r h σ₁ (pairedPermFun m r h σ₂ i) := by
  by_cases hi1 : i.1 < r
  · simp only [pairedPermFun, hi1, ↓reduceDIte, Fin.is_lt, Equiv.Perm.mul_apply, Fin.eta]
  · by_cases hi2 : i.1 < m - r
    · simp only [pairedPermFun, hi1, hi2, ↓reduceDIte]
    · simp only [pairedPermFun, hi1, hi2, ↓reduceDIte]
      simp only [show ¬ m - r + (σ₂ ⟨i.1 - (m - r), by omega⟩).1 < r by omega,
        show ¬ m - r + (σ₂ ⟨i.1 - (m - r), by omega⟩).1 < m - r by omega, ↓reduceDIte]
      apply Fin.ext; dsimp; congr 2; exact Fin.ext (by simp)

private theorem pairedPermFun_one (m r : ℕ) (h : 2 * r ≤ m) (i : Fin m) :
    pairedPermFun m r h 1 i = i := by
  dsimp only [pairedPermFun]
  split_ifs <;> [exact Fin.ext rfl; rfl; exact Fin.ext (by dsimp; omega)]

/-- Group homomorphism `S_r →* S_m` acting as `σ` on targets and sources, fixing loose nodes. -/
def pairedPerm (m r : ℕ) (h : 2 * r ≤ m) : Equiv.Perm (Fin r) →* Equiv.Perm (Fin m) where
  toFun σ := ⟨pairedPermFun m r h σ, pairedPermFun m r h σ⁻¹,
    fun i ↦ by rw [← pairedPermFun_mul, inv_mul_cancel, pairedPermFun_one],
    fun i ↦ by rw [← pairedPermFun_mul, mul_inv_cancel, pairedPermFun_one]⟩
  map_one' := by ext i; exact congrArg Fin.val (pairedPermFun_one m r h i)
  map_mul' σ₁ σ₂ := by ext i; exact congrArg Fin.val (pairedPermFun_mul m r h σ₁ σ₂ i)

@[simp]
theorem pairedPerm_apply_target (m r : ℕ) (h : 2 * r ≤ m) (σ : Equiv.Perm (Fin r)) (k : Fin r) :
    pairedPerm m r h σ ⟨k.1, by omega⟩ = ⟨(σ k).1, by omega⟩ := by
  change pairedPermFun m r h σ ⟨k.1, by omega⟩ = _; simp [pairedPermFun, k.2]

@[simp]
theorem pairedPerm_apply_loose (m r : ℕ) (h : 2 * r ≤ m) (σ : Equiv.Perm (Fin r)) (i : Fin m)
    (hi₁ : r ≤ i.1) (hi₂ : i.1 < m - r) : pairedPerm m r h σ i = i := by
  change pairedPermFun m r h σ i = i; simp [pairedPermFun, Nat.not_lt.mpr hi₁, hi₂]

@[simp]
theorem pairedPerm_apply_source (m r : ℕ) (h : 2 * r ≤ m) (σ : Equiv.Perm (Fin r)) (k : Fin r) :
    pairedPerm m r h σ ⟨m - r + k.1, by omega⟩ = ⟨m - r + (σ k).1, by omega⟩ := by
  change pairedPermFun m r h σ ⟨m - r + k.1, by omega⟩ = _
  simp only [pairedPermFun, show ¬ (m - r + k.1 < r) by omega,
    show ¬ (m - r + k.1 < m - r) by omega, ↓reduceDIte]
  apply Fin.ext; dsimp; congr 2; exact Fin.ext (by simp)

theorem pairedPerm_fixesLooseNodes (m r : ℕ) (h : 2 * r ≤ m) (σ : Equiv.Perm (Fin r)) :
    FixesLooseNodes m r (pairedPerm m r h σ) :=
  fun i hi₁ hi₂ ↦ pairedPerm_apply_loose m r h σ i hi₁ hi₂

theorem pairedPerm_stabilizes (m r : ℕ) (h : 2 * r ≤ m) (σ : Equiv.Perm (Fin r)) :
    σ • (pairedPerm m r h σ • minLinkPattern m r h) = minLinkPattern m r h := by
  ext k <;> simp

/-- For an adjacent transposition `s_k` in `S_r`, `pairedPerm` gives `s_k * s_{m - r + k}`. -/
theorem pairedPerm_transposition (m r : ℕ) (h : 2 * r ≤ m) (k : Fin (r - 1)) :
    pairedPerm m r h (BraidGroup.transposition k) =
      BraidGroup.transposition (n := m) ⟨k.1, by omega⟩ *
      BraidGroup.transposition (n := m) ⟨m - r + k.1, by omega⟩ := by
  ext i; change (pairedPermFun m r h (BraidGroup.transposition k) i : ℕ) = _
  rw [Equiv.Perm.mul_apply, BraidGroup.val_transposition_apply,
    BraidGroup.val_transposition_apply]
  by_cases hi1 : i.1 < r
  · simp only [pairedPermFun, hi1, ↓reduceDIte, BraidGroup.val_transposition_apply]
    split_ifs <;> omega
  · by_cases hi2 : i.1 < m - r
    · simp only [pairedPermFun, hi1, hi2, ↓reduceDIte]; split_ifs <;> omega
    · simp only [pairedPermFun, hi1, hi2, ↓reduceDIte, BraidGroup.val_transposition_apply]
      split_ifs <;> omega

/-- Stabilizer characterization: if `(σ, w)` fixes `minLinkPattern m r h` and `w` preserves
loose order, then `w` fixes loose nodes and equals `pairedPerm m r h σ`. -/
theorem eq_pairedPerm_of_stabilizes {m r : ℕ} {h : 2 * r ≤ m} {σ : Equiv.Perm (Fin r)}
    {w : Equiv.Perm (Fin m)} (hstab : σ • (w • minLinkPattern m r h) = minLinkPattern m r h)
    (hloose : PreservesLooseOrder m r w) :
    FixesLooseNodes m r w ∧ w = pairedPerm m r h σ := by
  have htarget : ∀ j : Fin r, w ⟨j.1, by omega⟩ = ⟨(σ j).1, by omega⟩ := fun j ↦ by
    simpa using congrArg (fun P ↦ P.target (σ j)) hstab
  have hsource : ∀ j : Fin r, w ⟨m - r + j.1, by omega⟩ = ⟨m - r + (σ j).1, by omega⟩ :=
    fun j ↦ by simpa using congrArg (fun P ↦ P.source (σ j)) hstab
  have hmemL : ∀ i : Fin m, r ≤ i.1 → i.1 < m - r → r ≤ (w i).1 ∧ (w i).1 < m - r :=
    fun i h1 h2 ↦ by
    have hL : w i ∈ (minLinkPattern m r h).looseNodes := by
      rw [← hstab, looseNodes_label_smul, mem_looseNodes_perm_smul]
      simpa using (mem_looseNodes_minLinkPattern m r h i).mpr ⟨h1, h2⟩
    exact (mem_looseNodes_minLinkPattern m r h (w i)).mp hL
  have hmemLinv : ∀ i : Fin m, r ≤ i.1 → i.1 < m - r → r ≤ (w⁻¹ i).1 ∧ (w⁻¹ i).1 < m - r :=
    fun i h1 h2 ↦ by
      have hL : i ∈ (σ • (w • minLinkPattern m r h)).looseNodes := by
        rw [hstab]; exact (mem_looseNodes_minLinkPattern m r h i).mpr ⟨h1, h2⟩
      rw [looseNodes_label_smul, mem_looseNodes_perm_smul] at hL
      exact (mem_looseNodes_minLinkPattern m r h (w⁻¹ i)).mp hL
  have hfix : FixesLooseNodes m r w := fun i hi1 hi2 ↦ by
    induction hn : i.1 using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      subst hn; obtain ⟨hinv1, hinv2⟩ := hmemLinv i hi1 hi2
      by_cases hlt : (w⁻¹ i).1 < i.1
      · have h1 : i = w⁻¹ i := by simpa using ih (w⁻¹ i).1 hlt (w⁻¹ i) hinv1 hinv2 rfl
        have := congrArg w h1; simpa using this
      · by_cases hgt : i.1 < (w⁻¹ i).1
        · have hwi_lt : w i < i := by simpa using hloose i (w⁻¹ i) hi1 hgt hinv2
          obtain ⟨hwi1, hwi2⟩ := hmemL i hi1 hi2
          exact w.injective (ih (w i).1 hwi_lt (w i) hwi1 hwi2 rfl)
        · have h1 : i = w⁻¹ i := Fin.ext (by omega)
          have := congrArg w h1; simpa using this
  refine ⟨hfix, ?_⟩
  ext i
  by_cases hi1 : i.1 < r
  · rw [pairedPerm_apply_target m r h σ ⟨i.1, hi1⟩]; exact congrArg Fin.val (htarget ⟨i.1, hi1⟩)
  · by_cases hi2 : i.1 < m - r
    · rw [hfix i (by omega) hi2, pairedPerm_apply_loose m r h σ i (by omega) hi2]
    · have harg : i = ⟨m - r + (i.1 - (m - r)), by omega⟩ := Fin.ext (by dsimp; omega)
      have hs := hsource ⟨i.1 - (m - r), by omega⟩
      have hp := pairedPerm_apply_source m r h σ ⟨i.1 - (m - r), by omega⟩
      rw [← harg] at hs hp; exact congrArg Fin.val (hs.trans hp.symm)

/-- Two loose-order-preserving presentations of the same pattern differ by `pairedPerm`. -/
theorem inv_mul_eq_pairedPerm_of_smul_eq {m r : ℕ} {h : 2 * r ≤ m}
    {σ₁ σ₂ : Equiv.Perm (Fin r)} {w₁ w₂ : Equiv.Perm (Fin m)}
    (heq : σ₁ • (w₁ • minLinkPattern m r h) = σ₂ • (w₂ • minLinkPattern m r h))
    (h1 : PreservesLooseOrder m r w₁) (h2 : PreservesLooseOrder m r w₂) :
    PreservesLooseOrder m r (w₁⁻¹ * w₂) ∧
    FixesLooseNodes m r (w₁⁻¹ * w₂) ∧
    w₁⁻¹ * w₂ = pairedPerm m r h (σ₁⁻¹ * σ₂) := by
  have hstab : (σ₁⁻¹ * σ₂) • ((w₁⁻¹ * w₂) • minLinkPattern m r h) = minLinkPattern m r h := by
    rw [mul_smul, mul_smul, smul_comm σ₂ w₁⁻¹, ← heq, smul_comm σ₁⁻¹ w₁⁻¹,
      inv_smul_smul, inv_smul_smul]
  have hmemL : ∀ i : Fin m, r ≤ i.1 → i.1 < m - r →
      r ≤ ((w₁⁻¹ * w₂) i).1 ∧ ((w₁⁻¹ * w₂) i).1 < m - r := fun i hi1 hi2 ↦ by
    have hL2 : w₂ i ∈ (σ₂ • (w₂ • minLinkPattern m r h)).looseNodes := by
      rw [looseNodes_label_smul, mem_looseNodes_perm_smul]
      simpa using (mem_looseNodes_minLinkPattern m r h i).mpr ⟨hi1, hi2⟩
    rw [← heq, looseNodes_label_smul, mem_looseNodes_perm_smul] at hL2
    exact (mem_looseNodes_minLinkPattern m r h _).mp hL2
  have hord : PreservesLooseOrder m r (w₁⁻¹ * w₂) := fun i j hi hij hj ↦ by
    obtain ⟨ha1, ha2⟩ := hmemL i hi (lt_trans hij hj)
    obtain ⟨hb1, hb2⟩ := hmemL j (le_trans hi (le_of_lt hij)) hj
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | hsame
    · have hw := h1 _ _ hb1 hlt ha2
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hw
      exact not_lt_of_gt hw (h2 i j hi hij hj)
    · exact ne_of_lt hij ((w₁⁻¹ * w₂).injective hsame.symm)
  obtain ⟨hfix, hpair⟩ := eq_pairedPerm_of_stabilizes hstab hord
  exact ⟨hord, hfix, hpair⟩

/-- Additive node weights `v(i)` for `minLinkPattern m r`: `r h + μ_i` on targets, `(i + 1) h`
on loose nodes, and `(m - r + 1) h - μ_{i - (m - r)}` on sources. -/
def minNodeWeight {K : Type*} [Ring K] (m r : ℕ) (h : K) (μ : Fin r → K) (i : Fin m) : K :=
  if hi : i.1 < r then (r : K) * h + μ ⟨i.1, hi⟩
  else if _ : i.1 < m - r then ((i.1 + 1 : ℕ) : K) * h
  else ((m - r + 1 : ℕ) : K) * h - μ ⟨i.1 - (m - r), by omega⟩

theorem minNodeWeight_def {K : Type*} [Ring K] (m r : ℕ) (h : K) (μ : Fin r → K) (i : Fin m) :
    minNodeWeight m r h μ i =
      if hi : i.1 < r then (r : K) * h + μ ⟨i.1, hi⟩
      else if _ : i.1 < m - r then ((i.1 + 1 : ℕ) : K) * h
      else ((m - r + 1 : ℕ) : K) * h - μ ⟨i.1 - (m - r), by omega⟩ := by rfl

@[simp]
theorem minNodeWeight_of_lt {K : Type*} [Ring K] (m r : ℕ) (h : K) (μ : Fin r → K)
    (i : Fin m) (hi : i.1 < r) : minNodeWeight m r h μ i = (r : K) * h + μ ⟨i.1, hi⟩ := by
  simp [minNodeWeight_def, hi]

@[simp]
theorem minNodeWeight_of_loose {K : Type*} [Ring K] (m r : ℕ) (h : K) (μ : Fin r → K)
    (i : Fin m) (hi₁ : r ≤ i.1) (hi₂ : i.1 < m - r) :
    minNodeWeight m r h μ i = ((i.1 + 1 : ℕ) : K) * h := by
  simp [minNodeWeight_def, Nat.not_lt.mpr hi₁, hi₂]

@[simp]
theorem minNodeWeight_of_ge {K : Type*} [Ring K] (m r : ℕ) (h : K) (μ : Fin r → K)
    (hrm : 2 * r ≤ m) (i : Fin m) (hi : m - r ≤ i.1) :
    minNodeWeight m r h μ i = ((m - r + 1 : ℕ) : K) * h - μ ⟨i.1 - (m - r), by omega⟩ := by
  simp [minNodeWeight_def, show ¬ i.1 < r by omega, show ¬ i.1 < m - r by omega]

theorem minNodeWeight_target {K : Type*} [Ring K] (m r : ℕ) (hrm : 2 * r ≤ m)
    (h : K) (μ : Fin r → K) (k : Fin r) :
    minNodeWeight m r h μ ((minLinkPattern m r hrm).target k) = (r : K) * h + μ k := by
  simp [minNodeWeight_of_lt, k.2]

theorem minNodeWeight_source {K : Type*} [Ring K] (m r : ℕ) (hrm : 2 * r ≤ m)
    (h : K) (μ : Fin r → K) (k : Fin r) :
    minNodeWeight m r h μ ((minLinkPattern m r hrm).source k) =
      ((m - r + 1 : ℕ) : K) * h - μ k := by
  rw [minNodeWeight_of_ge m r h μ hrm _ (by simp)]; congr 2; exact Fin.ext (by simp)

/-! #### Six moves weight differences -/

section SixMoves

variable {K : Type*} [Ring K] {m r : ℕ} {hrm : 2 * r ≤ m} {h : K} {μ : Fin r → K}
variable {w : Equiv.Perm (Fin m)} {P : LabelledLinkPattern m r}

/-- Move 1 (target–target): weight difference `μ a - μ b`. -/
theorem nodeWeight_sub_target_target (hw : w • minLinkPattern m r hrm = P)
    {i j : Fin m} {a b : Fin r} (hi : P.target a = i) (hj : P.target b = j) :
    minNodeWeight m r h μ (w⁻¹ i) - minNodeWeight m r h μ (w⁻¹ j) = μ a - μ b := by
  rw [show w⁻¹ i = (minLinkPattern m r hrm).target a by rw [← hi, ← hw]; simp,
      show w⁻¹ j = (minLinkPattern m r hrm).target b by rw [← hj, ← hw]; simp,
      minNodeWeight_target, minNodeWeight_target]; abel

/-- Move 2 (source–source): weight difference `μ b - μ a`. -/
theorem nodeWeight_sub_source_source (hw : w • minLinkPattern m r hrm = P)
    {i j : Fin m} {a b : Fin r} (hi : P.source a = i) (hj : P.source b = j) :
    minNodeWeight m r h μ (w⁻¹ i) - minNodeWeight m r h μ (w⁻¹ j) = μ b - μ a := by
  rw [show w⁻¹ i = (minLinkPattern m r hrm).source a by rw [← hi, ← hw]; simp,
      show w⁻¹ j = (minLinkPattern m r hrm).source b by rw [← hj, ← hw]; simp,
      minNodeWeight_source, minNodeWeight_source]; abel

/-- Move 3 (target–source): weight difference `μ a + μ b - (m - 2r + 1)h`. -/
theorem nodeWeight_sub_target_source (hw : w • minLinkPattern m r hrm = P)
    {i j : Fin m} {a b : Fin r} (hi : P.target a = i) (hj : P.source b = j) :
    minNodeWeight m r h μ (w⁻¹ i) - minNodeWeight m r h μ (w⁻¹ j) =
      μ a + μ b - ((m - 2 * r + 1 : ℕ) : K) * h := by
  rw [show w⁻¹ i = (minLinkPattern m r hrm).target a by rw [← hi, ← hw]; simp,
      show w⁻¹ j = (minLinkPattern m r hrm).source b by rw [← hj, ← hw]; simp,
      minNodeWeight_target, minNodeWeight_source]
  have hc : ((m - r + 1 : ℕ) : K) = (r : K) + ((m - 2 * r + 1 : ℕ) : K) := by
    rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
  rw [hc, add_mul]; abel

/-- Move 4 (target–source, same arc): weight difference `2 μ a - (m - 2r + 1)h`. -/
theorem nodeWeight_sub_target_source_same (hw : w • minLinkPattern m r hrm = P)
    {i j : Fin m} {a : Fin r} (hi : P.target a = i) (hj : P.source a = j) :
    minNodeWeight m r h μ (w⁻¹ i) - minNodeWeight m r h μ (w⁻¹ j) =
      2 * μ a - ((m - 2 * r + 1 : ℕ) : K) * h := by
  rw [nodeWeight_sub_target_source hw hi hj, ← two_mul (μ a)]

/-- Move 5 (target–loose): weight difference `μ a - (ℓ + 1 - r)h`. -/
theorem nodeWeight_sub_target_loose (hw : w • minLinkPattern m r hrm = P)
    {i j ℓ : Fin m} {a : Fin r} (hi : P.target a = i) (hj : w⁻¹ j = ℓ)
    (hℓ₁ : r ≤ ℓ.1) (hℓ₂ : ℓ.1 < m - r) :
    minNodeWeight m r h μ (w⁻¹ i) - minNodeWeight m r h μ (w⁻¹ j) =
      μ a - ((ℓ.1 + 1 - r : ℕ) : K) * h := by
  rw [show w⁻¹ i = (minLinkPattern m r hrm).target a by rw [← hi, ← hw]; simp,
      hj, minNodeWeight_target, minNodeWeight_of_loose m r h μ ℓ hℓ₁ hℓ₂]
  have hc : ((ℓ.1 + 1 : ℕ) : K) = (r : K) + ((ℓ.1 + 1 - r : ℕ) : K) := by
    rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
  rw [hc, add_mul]; abel

/-- Move 6 (loose–source): weight difference `μ a - (m - r - ℓ)h`. -/
theorem nodeWeight_sub_loose_source (hw : w • minLinkPattern m r hrm = P)
    {i j ℓ : Fin m} {a : Fin r} (hi : w⁻¹ i = ℓ) (hj : P.source a = j)
    (hℓ₁ : r ≤ ℓ.1) (hℓ₂ : ℓ.1 < m - r) :
    minNodeWeight m r h μ (w⁻¹ i) - minNodeWeight m r h μ (w⁻¹ j) =
      μ a - ((m - r - ℓ.1 : ℕ) : K) * h := by
  rw [hi, show w⁻¹ j = (minLinkPattern m r hrm).source a by rw [← hj, ← hw]; simp,
      minNodeWeight_of_loose m r h μ ℓ hℓ₁ hℓ₂, minNodeWeight_source]
  have hc : ((m - r + 1 : ℕ) : K) = ((ℓ.1 + 1 : ℕ) : K) + ((m - r - ℓ.1 : ℕ) : K) := by
    rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
  rw [hc, add_mul]; abel

/-- Consecutive loose nodes have weight difference `-h`. -/
theorem nodeWeight_sub_loose_loose_succ {ℓ₁ ℓ₂ : Fin m}
    (h₁ : r ≤ ℓ₁.1) (h₂ : ℓ₂.1 < m - r) (hsucc : ℓ₂.1 = ℓ₁.1 + 1) :
    minNodeWeight m r h μ ℓ₁ - minNodeWeight m r h μ ℓ₂ = -h := by
  rw [minNodeWeight_of_loose m r h μ ℓ₁ h₁ (by omega),
      minNodeWeight_of_loose m r h μ ℓ₂ (by omega) h₂, hsucc]
  have hc : ((ℓ₁.1 + 1 + 1 : ℕ) : K) = ((ℓ₁.1 + 1 : ℕ) : K) + 1 := by push_cast; rfl
  rw [hc, add_mul, one_mul]; abel

end SixMoves

/-! ### 5. Minimal-length representatives, inversion-weight invariance, and extension -/

/-- `(σ, w)` is a minimal-length representative of `P` if `σ • w • P_{m, r}^{min} = P` and `w`
minimizes Coxeter length among all such pairs. -/
def IsMinLengthRep (m r : ℕ) (h : 2 * r ≤ m) (P : LabelledLinkPattern m r)
    (σ : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin m)) : Prop :=
  σ • (w • minLinkPattern m r h) = P ∧
  ∀ (σ' : Equiv.Perm (Fin r)) (w' : Equiv.Perm (Fin m)),
    σ' • (w' • minLinkPattern m r h) = P →
    (permCoxeterSystem m).length w ≤ (permCoxeterSystem m).length w'

theorem isMinLengthRep_def (m r : ℕ) (h : 2 * r ≤ m) (P : LabelledLinkPattern m r)
    (σ : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin m)) :
    IsMinLengthRep m r h P σ w =
      (σ • (w • minLinkPattern m r h) = P ∧
        ∀ (σ' : Equiv.Perm (Fin r)) (w' : Equiv.Perm (Fin m)),
          σ' • (w' • minLinkPattern m r h) = P →
          (permCoxeterSystem m).length w ≤ (permCoxeterSystem m).length w') := by rfl

/-- Multiset of inversion weights associated to a presentation `(σ, w)`. -/
def invWeightMultiset {K : Type*} [CommRing K] (m r : ℕ) (h : K) (μ : Fin r → K)
    (σ : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin m)) : Multiset K :=
  ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ w p.2 < w p.1).val).map
    fun p ↦ minNodeWeight m r h (μ ∘ σ) p.1 - minNodeWeight m r h (μ ∘ σ) p.2

theorem invWeightMultiset_def {K : Type*} [CommRing K] (m r : ℕ) (h : K) (μ : Fin r → K)
    (σ : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin m)) :
    invWeightMultiset m r h μ σ w =
      ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ w p.2 < w p.1).val).map
        fun p ↦ minNodeWeight m r h (μ ∘ σ) p.1 - minNodeWeight m r h (μ ∘ σ) p.2 := by rfl

private def invSet {m : ℕ} (w : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ w p.2 < w p.1

private def oppPairs {m r : ℕ} (P : LabelledLinkPattern m r) : Finset (Fin r × Fin r) :=
  Finset.univ.filter fun p ↦ P.target p.1 < P.target p.2 ∧ P.source p.2 < P.source p.1

private def tlPairs {m r : ℕ} (P : LabelledLinkPattern m r) :
    Finset (Fin r × {x : Fin m // x ∈ P.looseNodes}) :=
  Finset.univ.filter fun p ↦ p.2.1 < P.target p.1

private def lsPairs {m r : ℕ} (P : LabelledLinkPattern m r) :
    Finset ({x : Fin m // x ∈ P.looseNodes} × Fin r) :=
  Finset.univ.filter fun p ↦ P.source p.2 < p.1.1

private def tsPairs {m r : ℕ} (P : LabelledLinkPattern m r) : Finset (Fin r × Fin r) :=
  Finset.univ.filter fun p ↦ P.source p.2 < P.target p.1

private def fTL {m r : ℕ} (h : 2 * r ≤ m) (P : LabelledLinkPattern m r)
    (σ : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin m))
    (q : Fin r × {x : Fin m // x ∈ P.looseNodes}) : Fin m × Fin m :=
  (⟨(σ.symm q.1).1, by omega⟩, w.symm q.2.1)

private def fLS {m r : ℕ} (h : 2 * r ≤ m) (P : LabelledLinkPattern m r)
    (σ : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin m))
    (q : {x : Fin m // x ∈ P.looseNodes} × Fin r) : Fin m × Fin m :=
  (w.symm q.1.1, ⟨m - r + (σ.symm q.2).1, by omega⟩)

private def fTS {m r : ℕ} (h : 2 * r ≤ m) (σ : Equiv.Perm (Fin r)) (q : Fin r × Fin r) :
    Fin m × Fin m :=
  (⟨(σ.symm q.1).1, by omega⟩, ⟨m - r + (σ.symm q.2).1, by omega⟩)

private def fOpp {m r : ℕ} (h : 2 * r ≤ m) (σ : Equiv.Perm (Fin r)) (q : Fin r × Fin r) :
    Fin m × Fin m :=
  if σ.symm q.1 < σ.symm q.2 then
    (⟨m - r + (σ.symm q.1).1, by omega⟩, ⟨m - r + (σ.symm q.2).1, by omega⟩)
  else (⟨(σ.symm q.2).1, by omega⟩, ⟨(σ.symm q.1).1, by omega⟩)

/-- 5-block image decomposition of `invSet w` for any representative `(σ, w)` of `P`. -/
private theorem invSet_blocks {m r : ℕ} {h : 2 * r ≤ m} {P : LabelledLinkPattern m r}
    {σ : Equiv.Perm (Fin r)} {w : Equiv.Perm (Fin m)}
    (hrep : σ • (w • minLinkPattern m r h) = P) :
    let invTL := (invSet w).filter fun p ↦ p.1.1 < r ∧ r ≤ p.2.1 ∧ p.2.1 < m - r
    let invLS := (invSet w).filter fun p ↦ r ≤ p.1.1 ∧ p.1.1 < m - r ∧ m - r ≤ p.2.1
    let invTS := (invSet w).filter fun p ↦ p.1.1 < r ∧ m - r ≤ p.2.1
    let invLL := (invSet w).filter fun p ↦ r ≤ p.1.1 ∧ p.2.1 < m - r
    let invTTSS := (invSet w).filter fun p ↦
      (p.1.1 < r ∧ p.2.1 < r) ∨ (m - r ≤ p.1.1 ∧ m - r ≤ p.2.1)
    invTL = (tlPairs P).image (fTL h P σ w) ∧
    invLS = (lsPairs P).image (fLS h P σ w) ∧
    invTS = (tsPairs P).image (fTS h σ) ∧
    (oppPairs P).image (fOpp h σ) ⊆ invTTSS ∧
    Function.Injective (fTL h P σ w) ∧ Function.Injective (fLS h P σ w) ∧
    Function.Injective (fTS h σ) ∧ Function.Injective (fOpp h σ) ∧
    (invSet w).val = invTL.val + invLS.val + invTS.val + invLL.val + invTTSS.val ∧
    (invTTSS = (oppPairs P).image (fOpp h σ) ↔
      ∀ a b : Fin r, P.target a < P.target b → P.source a < P.source b →
        σ.symm a < σ.symm b) := by
  have hwt : ∀ j : Fin r, w ⟨j.1, by omega⟩ = P.target (σ j) := fun j ↦ by
    simpa using congrArg (fun Q ↦ Q.target (σ j)) hrep
  have hws : ∀ j : Fin r, w ⟨m - r + j.1, by omega⟩ = P.source (σ j) := fun j ↦ by
    simpa using congrArg (fun Q ↦ Q.source (σ j)) hrep
  have hwL : ∀ i : Fin m, r ≤ i.1 → i.1 < m - r → w i ∈ P.looseNodes := fun i h1 h2 ↦ by
    rw [← hrep, looseNodes_label_smul, mem_looseNodes_perm_smul]
    simpa using (mem_looseNodes_minLinkPattern m r h i).mpr ⟨h1, h2⟩
  have hwLinv : ∀ x : Fin m, x ∈ P.looseNodes → r ≤ (w.symm x).1 ∧ (w.symm x).1 < m - r :=
    fun x hx ↦ by
      rw [← hrep, looseNodes_label_smul, mem_looseNodes_perm_smul] at hx
      exact (mem_looseNodes_minLinkPattern m r h _).mp hx
  intro invTL invLS invTS invLL invTTSS
  have hi1 : Function.Injective (fTL h P σ w) := fun a b hab ↦
    Prod.ext (σ.symm.injective (Fin.ext (congrArg (fun x ↦ x.1.1) hab)))
      (Subtype.ext (w.symm.injective (congrArg Prod.snd hab)))
  have hi2 : Function.Injective (fLS h P σ w) := fun a b hab ↦ by
    have h2 := congrArg (fun x ↦ x.2.1) hab; dsimp [fLS] at h2
    exact Prod.ext (Subtype.ext (w.symm.injective (congrArg Prod.fst hab)))
      (σ.symm.injective (Fin.ext (by omega)))
  have hi3 : Function.Injective (fTS h σ) := fun a b hab ↦ by
    have h1 := congrArg (fun x ↦ x.1.1) hab; have h2 := congrArg (fun x ↦ x.2.1) hab
    dsimp [fTS] at h1 h2
    exact Prod.ext (σ.symm.injective (Fin.ext h1)) (σ.symm.injective (Fin.ext (by omega)))
  have hi4 : Function.Injective (fOpp h σ) := fun a b hab ↦ by
    dsimp [fOpp] at hab; split_ifs at hab with h1 h2 h2
    · have hf := congrArg (fun x ↦ x.1.1) hab; have hs := congrArg (fun x ↦ x.2.1) hab
      dsimp at hf hs
      exact Prod.ext (σ.symm.injective (Fin.ext (by omega)))
        (σ.symm.injective (Fin.ext (by omega)))
    · have := congrArg (fun x ↦ x.1.1) hab; dsimp at this; omega
    · have := congrArg (fun x ↦ x.1.1) hab; dsimp at this; omega
    · have hf := congrArg (fun x ↦ x.1.1) hab; have hs := congrArg (fun x ↦ x.2.1) hab
      dsimp at hf hs
      exact Prod.ext (σ.symm.injective (Fin.ext hs)) (σ.symm.injective (Fin.ext hf))
  have hTL : invTL = (tlPairs P).image (fTL h P σ w) := by
    ext p; simp only [invTL, invSet, tlPairs, fTL, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨_, hwlt⟩, h1, h2, h3⟩ ↦ ?_, fun ⟨⟨k, x⟩, hlt, hp⟩ ↦ ?_⟩
    · refine ⟨(σ ⟨p.1.1, h1⟩, ⟨w p.2, hwL p.2 h2 h3⟩), ?_,
        Prod.ext (Fin.ext (by simp)) (by simp)⟩
      have : w p.1 = P.target (σ ⟨p.1.1, h1⟩) := hwt ⟨p.1.1, h1⟩
      rwa [← this]
    · subst hp; obtain ⟨hx1, hx2⟩ := hwLinv x.1 x.2
      refine ⟨⟨Fin.mk_lt_mk.mpr (by dsimp; omega), ?_⟩, (σ.symm k).2, hx1, hx2⟩
      rw [hwt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hlt
  have hLS : invLS = (lsPairs P).image (fLS h P σ w) := by
    ext p; simp only [invLS, invSet, lsPairs, fLS, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨_, hwlt⟩, h1, h2, h3⟩ ↦ ?_, fun ⟨⟨x, k⟩, hlt, hp⟩ ↦ ?_⟩
    · let j : Fin r := ⟨p.2.1 - (m - r), by omega⟩
      have hp2 : p.2 = ⟨m - r + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      refine ⟨(⟨w p.1, hwL p.1 h1 h2⟩, σ j), by rw [hp2, hws] at hwlt; exact hwlt,
        Prod.ext (by simp) (by rw [hp2]; simp)⟩
    · subst hp; obtain ⟨hx1, hx2⟩ := hwLinv x.1 x.2
      refine ⟨⟨Fin.mk_lt_mk.mpr (by dsimp; omega), ?_⟩, hx1, hx2, by dsimp; omega⟩
      rw [hws, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hlt
  have hTS : invTS = (tsPairs P).image (fTS h σ) := by
    ext p; simp only [invTS, invSet, tsPairs, fTS, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨_, hwlt⟩, h1, h2⟩ ↦ ?_, fun ⟨⟨k₁, k₂⟩, hlt, hp⟩ ↦ ?_⟩
    · let j : Fin r := ⟨p.2.1 - (m - r), by omega⟩
      have hp2 : p.2 = ⟨m - r + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have h1' : w p.1 = P.target (σ ⟨p.1.1, h1⟩) := hwt ⟨p.1.1, h1⟩
      refine ⟨(σ ⟨p.1.1, h1⟩, σ j), by rw [hp2, hws, h1'] at hwlt; exact hwlt,
        Prod.ext (Fin.ext (by simp)) (by rw [hp2]; simp)⟩
    · subst hp
      refine ⟨⟨Fin.mk_lt_mk.mpr (by dsimp; omega), ?_⟩, (σ.symm k₁).2, by dsimp; omega⟩
      rw [hwt, hws, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hlt
  have hOpp_sub : (oppPairs P).image (fOpp h σ) ⊆ invTTSS := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨_, ht, hs⟩
    have hne : q.1 ≠ q.2 := fun h ↦ ne_of_lt ht (h ▸ rfl)
    dsimp only [fOpp]; split_ifs with hlt
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.mk_lt_mk.mpr (by omega), ?_⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩
      rw [hws, hws, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hs
    · have hgt : σ.symm q.2 < σ.symm q.1 :=
        lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (σ.symm.injective h.symm))
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.mk_lt_mk.mpr hgt, ?_⟩, Or.inl ⟨(σ.symm q.2).2, (σ.symm q.1).2⟩⟩
      rw [hwt, hwt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ht
  have hval : (invSet w).val = invTL.val + invLS.val + invTS.val + invLL.val + invTTSS.val := by
    have hunion : invSet w = invTL ∪ invLS ∪ invTS ∪ invLL ∪ invTTSS := by
      ext p; simp only [Finset.mem_union, invTL, invLS, invTS, invLL, invTTSS, Finset.mem_filter]
      refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2.1
        by_cases h1 : p.1.1 < r
        · by_cases h2 : p.2.1 < r
          · exact Or.inr ⟨hp, Or.inl ⟨h1, h2⟩⟩
          · by_cases h3 : p.2.1 < m - r
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, h1, by omega, h3⟩)))
            · exact Or.inl (Or.inl (Or.inr ⟨hp, h1, by omega⟩))
        · by_cases h2 : p.1.1 < m - r
          · by_cases h3 : p.2.1 < m - r
            · exact Or.inl (Or.inr ⟨hp, by omega, h3⟩)
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, by omega, h2, by omega⟩)))
          · exact Or.inr ⟨hp, Or.inr ⟨by omega, by omega⟩⟩
      · rcases hp with (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩ <;> exact hp
    have hd1 : Disjoint invTL invLS := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [invTL, invLS, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (invTL ∪ invLS) invTS := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_union, invTL, invLS, invTS, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hd3 : Disjoint (invTL ∪ invLS ∪ invTS) invLL := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_union, invTL, invLS, invTS, invLL, Finset.mem_filter] at h1 h2
      rcases h1 with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> omega
    have hd4 : Disjoint (invTL ∪ invLS ∪ invTS ∪ invLL) invTTSS :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        simp only [Finset.mem_union, invTL, invLS, invTS, invLL, invTTSS,
          Finset.mem_filter] at h1 h2
        rcases h2 with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;>
          rcases h1 with ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩ <;> omega
    have hadd : ∀ {s t : Finset (Fin m × Fin m)}, Disjoint s t → (s ∪ t).val = s.val + t.val :=
      fun hd ↦ by rw [← Finset.disjUnion_eq_union _ _ hd]; rfl
    rw [hunion, hadd hd4, hadd hd3, hadd hd2, hadd hd1]
  have hOpp_eq : invTTSS = (oppPairs P).image (fOpp h σ) ↔
      ∀ a b : Fin r, P.target a < P.target b → P.source a < P.source b → σ.symm a < σ.symm b := by
    refine ⟨fun hEq a b ht hs ↦ ?_, fun hagree ↦ Finset.Subset.antisymm (fun p hp ↦ ?_) hOpp_sub⟩
    · by_contra hge
      have hne : a ≠ b := fun h ↦ ne_of_lt ht (h ▸ rfl)
      have hgt : σ.symm b < σ.symm a :=
        lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ hne (σ.symm.injective h.symm))
      have hp : (⟨(σ.symm b).1, by omega⟩, ⟨(σ.symm a).1, by omega⟩) ∈ invTTSS :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr hgt,
          by rw [hwt, hwt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ht⟩,
          Or.inl ⟨(σ.symm b).2, (σ.symm a).2⟩⟩
      rw [hEq, Finset.mem_image] at hp; rcases hp with ⟨q, hq, hqp⟩
      rcases Finset.mem_filter.mp hq with ⟨_, _, hqs⟩
      dsimp only [fOpp] at hqp; split_ifs at hqp with hqlt
      · have := congrArg (fun x ↦ x.1.1) hqp; dsimp at this; omega
      · have hf := congrArg (fun x ↦ x.1.1) hqp; have hsn := congrArg (fun x ↦ x.2.1) hqp
        dsimp at hf hsn; rw [σ.symm.injective (Fin.ext hsn), σ.symm.injective (Fin.ext hf)] at hqs
        exact not_lt_of_gt hs hqs
    · rcases Finset.mem_filter.mp hp with ⟨hinv, hcase⟩
      rcases Finset.mem_filter.mp hinv with ⟨_, hlt, hwlt⟩; rw [Finset.mem_image]
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · let j₁ : Fin r := ⟨p.1.1, h1⟩; let j₂ : Fin r := ⟨p.2.1, h2⟩
        have ht : P.target (σ j₂) < P.target (σ j₁) := by
          have e1 : w p.1 = P.target (σ j₁) := hwt j₁
          have e2 : w p.2 = P.target (σ j₂) := hwt j₂
          rwa [← e1, ← e2]
        have hne : σ j₂ ≠ σ j₁ := fun h ↦ ne_of_lt ht (h ▸ rfl)
        have hjlt : j₁ < j₂ := Fin.mk_lt_mk.mpr hlt
        have hs : P.source (σ j₁) < P.source (σ j₂) := by
          rcases lt_or_gt_of_ne (fun h ↦ hne (P.source_injective h)) with hlt' | hgt'
          · exact absurd (hagree (σ j₂) (σ j₁) ht hlt') (by simpa using not_lt_of_gt hjlt)
          · exact hgt'
        refine ⟨(σ j₂, σ j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hs⟩, ?_⟩
        simp only [fOpp, Equiv.symm_apply_apply,
          show ¬ (j₂ < j₁) from not_lt_of_gt hjlt, ↓reduceIte]
        exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      · let j₁ : Fin r := ⟨p.1.1 - (m - r), by omega⟩
        let j₂ : Fin r := ⟨p.2.1 - (m - r), by omega⟩
        have hp1 : p.1 = ⟨m - r + j₁.1, by omega⟩ := Fin.ext (by dsimp [j₁]; omega)
        have hp2 : p.2 = ⟨m - r + j₂.1, by omega⟩ := Fin.ext (by dsimp [j₂]; omega)
        rw [hp1, hp2, hws, hws] at hwlt
        have hne : σ j₂ ≠ σ j₁ := fun h ↦ ne_of_lt hwlt (h ▸ rfl)
        have hjlt : j₁ < j₂ := Fin.mk_lt_mk.mpr (by omega)
        have ht : P.target (σ j₁) < P.target (σ j₂) := by
          rcases lt_or_gt_of_ne (fun h ↦ hne (P.target_injective h)) with hlt' | hgt'
          · exact absurd (hagree (σ j₂) (σ j₁) hlt' hwlt) (by simpa using not_lt_of_gt hjlt)
          · exact hgt'
        refine ⟨(σ j₁, σ j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hwlt⟩, ?_⟩
        simp only [fOpp, Equiv.symm_apply_apply, hjlt, ↓reduceIte]
        exact Prod.ext hp1.symm hp2.symm
  exact ⟨hTL, hLS, hTS, hOpp_sub, hi1, hi2, hi3, hi4, hval, hOpp_eq⟩

private theorem card_invSet_ge {m r : ℕ} {h : 2 * r ≤ m} {P : LabelledLinkPattern m r}
    {σ : Equiv.Perm (Fin r)} {w : Equiv.Perm (Fin m)}
    (hrep : σ • (w • minLinkPattern m r h) = P) :
    (invSet w).card = (tlPairs P).card + (lsPairs P).card + (tsPairs P).card +
      ((invSet w).filter fun p ↦ r ≤ p.1.1 ∧ p.2.1 < m - r).card +
      ((invSet w).filter fun p ↦
        (p.1.1 < r ∧ p.2.1 < r) ∨ (m - r ≤ p.1.1 ∧ m - r ≤ p.2.1)).card ∧
    (oppPairs P).card ≤ ((invSet w).filter fun p ↦
      (p.1.1 < r ∧ p.2.1 < r) ∨ (m - r ≤ p.1.1 ∧ m - r ≤ p.2.1)).card := by
  obtain ⟨hTL, hLS, hTS, hOpp_sub, hi1, hi2, hi3, hi4, hval, _⟩ := invSet_blocks hrep
  have hc : (invSet w).card =
      ((invSet w).filter fun p ↦ p.1.1 < r ∧ r ≤ p.2.1 ∧ p.2.1 < m - r).card +
      ((invSet w).filter fun p ↦ r ≤ p.1.1 ∧ p.1.1 < m - r ∧ m - r ≤ p.2.1).card +
      ((invSet w).filter fun p ↦ p.1.1 < r ∧ m - r ≤ p.2.1).card +
      ((invSet w).filter fun p ↦ r ≤ p.1.1 ∧ p.2.1 < m - r).card +
      ((invSet w).filter fun p ↦
        (p.1.1 < r ∧ p.2.1 < r) ∨ (m - r ≤ p.1.1 ∧ m - r ≤ p.2.1)).card := by
    have := congrArg Multiset.card hval
    simp only [Multiset.card_add] at this
    exact this
  rw [hTL, Finset.card_image_of_injective _ hi1, hLS, Finset.card_image_of_injective _ hi2,
    hTS, Finset.card_image_of_injective _ hi3] at hc
  exact ⟨hc, by
    rw [← Finset.card_image_of_injective (oppPairs P) hi4]
    exact Finset.card_le_card hOpp_sub⟩

private theorem exists_canonical_minRep {m r : ℕ} (P : LabelledLinkPattern m r) :
    ∃ (σ : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin m)),
      σ • (w • minLinkPattern m r P.two_mul_le) = P ∧
      (invSet w).card =
        (tlPairs P).card + (lsPairs P).card + (tsPairs P).card + (oppPairs P).card := by
  have h2r : 2 * r ≤ m := P.two_mul_le
  let tgtSet : Finset (Fin m) := Finset.univ.image P.target
  let eT : Fin r ≃o {x : Fin m // x ∈ tgtSet} :=
    tgtSet.orderIsoOfFin (by rw [Finset.card_image_of_injective _ P.target_injective]; simp)
  let fσ : Fin r → Fin r := fun j ↦ (Finset.mem_image.mp (eT j).2).choose
  have hfσ_tgt : ∀ j, P.target (fσ j) = (eT j).1 := fun j ↦
    (Finset.mem_image.mp (eT j).2).choose_spec.2
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective fσ
    (Finite.injective_iff_bijective.mp fun i j hij ↦
      eT.injective (Subtype.ext (by rw [← hfσ_tgt i, ← hfσ_tgt j, hij])))
  obtain ⟨w, hw_rep, hw_loose⟩ := exists_perm_smul_minLinkPattern (σ⁻¹ • P)
  have hrep : σ • (w • minLinkPattern m r h2r) = P := by rw [hw_rep, smul_inv_smul]
  obtain ⟨_, _, _, _, _, _, _, hi4, _, hOpp_eq⟩ := invSet_blocks hrep
  obtain ⟨hcard_eq, _⟩ := card_invSet_ge hrep
  have hLL : ((invSet w).filter fun p ↦ r ≤ p.1.1 ∧ p.2.1 < m - r).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p hp ⟨h1, h2⟩
    rcases Finset.mem_filter.mp hp with ⟨_, hlt, hwlt⟩
    exact not_lt_of_gt hwlt (hw_loose p.1 p.2 h1 hlt h2)
  have hTTSS_eq : ((invSet w).filter fun p ↦
      (p.1.1 < r ∧ p.2.1 < r) ∨ (m - r ≤ p.1.1 ∧ m - r ≤ p.2.1)) =
      (oppPairs P).image (fOpp h2r σ) := hOpp_eq.mpr fun a b ht _ ↦ by
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
    · have : P.target (σ (σ.symm b)) < P.target (σ (σ.symm a)) := by
        change P.target (fσ (σ.symm b)) < P.target (fσ (σ.symm a))
        rw [hfσ_tgt, hfσ_tgt]; exact eT.strictMono hlt
      simp only [Equiv.apply_symm_apply] at this; exact not_lt_of_gt ht this
    · exact ne_of_lt ht (by rw [σ.symm.injective heq])
  exact ⟨σ, w, hrep, by
    rw [hcard_eq, hLL, hTTSS_eq, Finset.card_image_of_injective _ hi4, add_zero]⟩

/-- Every labelled link pattern `P` admits a minimal-length representative `(σ, w)`. -/
theorem exists_isMinLengthRep {m r : ℕ} (P : LabelledLinkPattern m r) :
    ∃ (σ : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin m)),
      IsMinLengthRep m r P.two_mul_le P σ w := by
  obtain ⟨σ, w, hrep, hcard⟩ := exists_canonical_minRep P
  refine ⟨σ, w, hrep, fun σ' w' hrep' ↦ ?_⟩
  rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion]
  change (invSet w).card ≤ (invSet w').card
  obtain ⟨hcard', hopp'⟩ := card_invSet_ge hrep'; omega

/-- Every minimal-length representative `(σ, w)` preserves the order of loose nodes. -/
theorem IsMinLengthRep.preservesLooseOrder {m r : ℕ} {h : 2 * r ≤ m}
    {P : LabelledLinkPattern m r} {σ : Equiv.Perm (Fin r)} {w : Equiv.Perm (Fin m)}
    (hmin : IsMinLengthRep m r h P σ w) : PreservesLooseOrder m r w := by
  obtain ⟨σ₀, w₀, hrep₀, hcard₀⟩ := exists_canonical_minRep P
  have hle := hmin.2 σ₀ w₀ hrep₀
  rw [permCoxeterSystem_length_eq_card_inversion,
    permCoxeterSystem_length_eq_card_inversion] at hle
  change (invSet w).card ≤ (invSet w₀).card at hle
  obtain ⟨hcard, hopp⟩ := card_invSet_ge hmin.1
  have hLL : ((invSet w).filter fun p ↦ r ≤ p.1.1 ∧ p.2.1 < m - r).card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hLL
  intro i j hi hij hj; by_contra hge
  have hlt : w j < w i :=
    lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ ne_of_lt hij (w.injective h.symm))
  exact hLL (x := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hlt⟩) ⟨hi, hj⟩

private def canonicalInvWeightMultiset {K : Type*} [CommRing K] {m r : ℕ}
    (_hrm : 2 * r ≤ m) (h : K) (μ : Fin r → K) (P : LabelledLinkPattern m r) : Multiset K :=
  let eL : Fin (m - 2 * r) ≃o {x : Fin m // x ∈ P.looseNodes} :=
    P.looseNodes.orderIsoOfFin P.card_looseNodes
  ((tlPairs P).val.map fun p ↦
      ((r : K) * h + μ p.1) - (((r + (eL.symm p.2).1 + 1 : ℕ) : K) * h)) +
  ((lsPairs P).val.map fun p ↦
      (((r + (eL.symm p.1).1 + 1 : ℕ) : K) * h) - (((m - r + 1 : ℕ) : K) * h - μ p.2)) +
  ((tsPairs P).val.map fun p ↦
      ((r : K) * h + μ p.1) - (((m - r + 1 : ℕ) : K) * h - μ p.2)) +
  ((oppPairs P).val.map fun p ↦ μ p.2 - μ p.1)

private theorem invWeightMultiset_eq_canonical {K : Type*} [CommRing K] {m r : ℕ}
    {hrm : 2 * r ≤ m} {h : K} {μ : Fin r → K} {P : LabelledLinkPattern m r}
    {σ : Equiv.Perm (Fin r)} {w : Equiv.Perm (Fin m)}
    (hmin : IsMinLengthRep m r hrm P σ w) :
    invWeightMultiset m r h μ σ w = canonicalInvWeightMultiset hrm h μ P := by
  have hloose := hmin.preservesLooseOrder
  obtain ⟨σ₀, w₀, hrep₀, hcard₀⟩ := exists_canonical_minRep P
  have hle := hmin.2 σ₀ w₀ hrep₀
  rw [permCoxeterSystem_length_eq_card_inversion,
    permCoxeterSystem_length_eq_card_inversion] at hle
  change (invSet w).card ≤ (invSet w₀).card at hle
  obtain ⟨hcard, hopp⟩ := card_invSet_ge hmin.1
  obtain ⟨hTL, hLS, hTS, hOpp_sub, hi1, hi2, hi3, hi4, hval, _⟩ := invSet_blocks hmin.1
  have hLL_empty : ((invSet w).filter fun p ↦ r ≤ p.1.1 ∧ p.2.1 < m - r) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  have hTTSS_eq : ((invSet w).filter fun p ↦
      (p.1.1 < r ∧ p.2.1 < r) ∨ (m - r ≤ p.1.1 ∧ m - r ≤ p.2.1)) =
      (oppPairs P).image (fOpp hrm σ) :=
    (Finset.eq_of_subset_of_card_le hOpp_sub
      (by rw [Finset.card_image_of_injective _ hi4]; omega)).symm
  let eL : Fin (m - 2 * r) ≃o {x : Fin m // x ∈ P.looseNodes} :=
    P.looseNodes.orderIsoOfFin P.card_looseNodes
  have hwL : ∀ i : Fin m, r ≤ i.1 → i.1 < m - r → w i ∈ P.looseNodes := fun i h1 h2 ↦ by
    rw [← hmin.1, looseNodes_label_smul, mem_looseNodes_perm_smul]
    simpa using (mem_looseNodes_minLinkPattern m r hrm i).mpr ⟨h1, h2⟩
  have hw_eL : ∀ k : Fin (m - 2 * r), w ⟨r + k.1, by omega⟩ = (eL k).1 := by
    let g₁ : Fin (m - 2 * r) → Fin m := fun k ↦ w ⟨r + k.1, by omega⟩
    let g₂ : Fin (m - 2 * r) → Fin m := fun k ↦ (eL k).1
    have hg₁ : StrictMono g₁ := fun a b hab ↦
      hloose _ _ (by dsimp; omega) (Fin.mk_lt_mk.mpr (by omega)) (by dsimp; omega)
    have hrng : Set.range g₁ = Set.range g₂ := by
      ext x; simp only [Set.mem_range, g₁, g₂]
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨eL.symm ⟨w ⟨r + k.1, by omega⟩,
          hwL _ (by dsimp; omega) (by dsimp; omega)⟩, by simp [hk]⟩,
        fun ⟨k, hk⟩ ↦ ?_⟩
      subst hk
      have hwLinv : ∀ y : Fin m, y ∈ P.looseNodes → r ≤ (w.symm y).1 ∧ (w.symm y).1 < m - r :=
        fun y hy ↦ by
          rw [← hmin.1, looseNodes_label_smul, mem_looseNodes_perm_smul] at hy
          exact (mem_looseNodes_minLinkPattern m r hrm _).mp hy
      obtain ⟨h1, h2⟩ := hwLinv (eL k).1 (eL k).2
      refine ⟨⟨(w.symm (eL k).1).1 - r, by omega⟩, ?_⟩
      have harg : (⟨r + ((w.symm (eL k).1).1 - r), by omega⟩ : Fin m) = w.symm (eL k).1 :=
        Fin.ext (by dsimp; omega)
      rw [harg, Equiv.apply_symm_apply]
    exact congrFun
      ((StrictMono.range_inj_of_wellFoundedLT hg₁ (fun _ _ h ↦ eL.strictMono h)).mp hrng)
  have hwinv_eL : ∀ x : {x : Fin m // x ∈ P.looseNodes}, (w.symm x.1).1 = r + (eL.symm x).1 :=
    fun x ↦ by
      have hx : x.1 = w ⟨r + (eL.symm x).1, by omega⟩ := by rw [hw_eL, OrderIso.apply_symm_apply]
      simpa using congrArg (fun y ↦ (w.symm y).1) hx
  rw [invWeightMultiset_def]; change (invSet w).val.map _ = _
  rw [hval, hLL_empty, Finset.empty_val, add_zero, hTL, hLS, hTS, hTTSS_eq,
    Finset.image_val_of_injOn hi1.injOn, Finset.image_val_of_injOn hi2.injOn,
    Finset.image_val_of_injOn hi3.injOn, Finset.image_val_of_injOn hi4.injOn,
    Multiset.map_add, Multiset.map_add, Multiset.map_add,
    Multiset.map_map, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  dsimp only [canonicalInvWeightMultiset]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine Multiset.map_congr rfl fun p _ ↦ ?_
    simp only [Function.comp_apply, fTL]
    have hlt := hwinv_eL p.2
    rw [minNodeWeight_of_lt m r h _ ⟨(σ.symm p.1).1, by omega⟩ (σ.symm p.1).2,
      minNodeWeight_of_loose m r h _ (w.symm p.2.1) (by omega) (by omega), hlt]
    simp only [Function.comp_apply, Fin.eta, Equiv.apply_symm_apply]; rfl
  · refine Multiset.map_congr rfl fun p _ ↦ ?_
    simp only [Function.comp_apply, fLS]
    have hlt := hwinv_eL p.1
    rw [minNodeWeight_of_loose m r h _ (w.symm p.1.1) (by omega) (by omega),
      minNodeWeight_of_ge m r h _ hrm ⟨m - r + (σ.symm p.2).1, by omega⟩ (by dsimp; omega), hlt]
    have hs : (⟨m - r + (σ.symm p.2).1 - (m - r), by omega⟩ : Fin r) = σ.symm p.2 :=
      Fin.ext (by simp)
    simp only [Function.comp_apply, hs, Equiv.apply_symm_apply]; rfl
  · refine Multiset.map_congr rfl fun p _ ↦ ?_
    simp only [Function.comp_apply, fTS]
    rw [minNodeWeight_of_lt m r h _ ⟨(σ.symm p.1).1, by omega⟩ (σ.symm p.1).2,
      minNodeWeight_of_ge m r h _ hrm ⟨m - r + (σ.symm p.2).1, by omega⟩ (by dsimp; omega)]
    have hs : (⟨m - r + (σ.symm p.2).1 - (m - r), by omega⟩ : Fin r) = σ.symm p.2 :=
      Fin.ext (by simp)
    simp only [Function.comp_apply, Fin.eta, hs, Equiv.apply_symm_apply]
  · refine Multiset.map_congr rfl fun q _ ↦ ?_
    simp only [Function.comp_apply, fOpp]; split_ifs with hlt
    · rw [minNodeWeight_of_ge m r h _ hrm ⟨m - r + (σ.symm q.1).1, by omega⟩ (by dsimp; omega),
        minNodeWeight_of_ge m r h _ hrm ⟨m - r + (σ.symm q.2).1, by omega⟩ (by dsimp; omega)]
      have hs1 : (⟨m - r + (σ.symm q.1).1 - (m - r), by omega⟩ : Fin r) = σ.symm q.1 :=
        Fin.ext (by simp)
      have hs2 : (⟨m - r + (σ.symm q.2).1 - (m - r), by omega⟩ : Fin r) = σ.symm q.2 :=
        Fin.ext (by simp)
      simp only [Function.comp_apply, hs1, hs2, Equiv.apply_symm_apply]; ring
    · rw [minNodeWeight_of_lt m r h _ ⟨(σ.symm q.2).1, by omega⟩ (σ.symm q.2).2,
        minNodeWeight_of_lt m r h _ ⟨(σ.symm q.1).1, by omega⟩ (σ.symm q.1).2]
      simp only [Function.comp_apply, Fin.eta, Equiv.apply_symm_apply]; ring

/-- Invariance of the inversion-parameter multiset across minimal-length presentations. -/
theorem inversionWeightMultiset_eq_of_isMinLengthRep {K : Type*} [CommRing K] {m r : ℕ}
    {hm : 2 * r ≤ m} {h : K} {μ : Fin r → K} {P : LabelledLinkPattern m r}
    {σ₁ σ₂ : Equiv.Perm (Fin r)} {w₁ w₂ : Equiv.Perm (Fin m)}
    (h1 : IsMinLengthRep m r hm P σ₁ w₁) (h2 : IsMinLengthRep m r hm P σ₂ w₂) :
    invWeightMultiset m r h μ σ₁ w₁ = invWeightMultiset m r h μ σ₂ w₂ := by
  rw [invWeightMultiset_eq_canonical h1, invWeightMultiset_eq_canonical h2]

/-! #### Extension map from `(m, r)` to `(2(m - r), m - r)` -/

/-- Extend a labelled link pattern of size `m` and rank `r` to a balanced pattern of size
`2(m - r)` and rank `m - r` by adding arcs from new nodes `{m, ..., 2(m - r) - 1}` to loose nodes
in increasing order. -/
def extendLinkPattern {m r : ℕ} (P : LabelledLinkPattern m r) :
    LabelledLinkPattern (2 * (m - r)) (m - r) :=
  have h2r : 2 * r ≤ m := P.two_mul_le
  let eL : Fin (m - 2 * r) ≃o {x : Fin m // x ∈ P.looseNodes} :=
    P.looseNodes.orderIsoOfFin P.card_looseNodes
  { source := fun k ↦ if hk : k.1 < r then ⟨(P.source ⟨k.1, hk⟩).1, by omega⟩
      else ⟨m + (k.1 - r), by omega⟩
    target := fun k ↦ if hk : k.1 < r then ⟨(P.target ⟨k.1, hk⟩).1, by omega⟩
      else ⟨(eL ⟨k.1 - r, by omega⟩).1.1, by omega⟩
    source_injective := fun i j hij ↦ by
      dsimp only at hij; split_ifs at hij with hi hj hj
      · have hv : P.source ⟨i.1, hi⟩ = P.source ⟨j.1, hj⟩ :=
          Fin.ext (by simpa using congrArg Fin.val hij)
        exact Fin.ext (by simpa using congrArg Fin.val (P.source_injective hv))
      · have := congrArg Fin.val hij; dsimp at this; omega
      · have := congrArg Fin.val hij; dsimp at this; omega
      · have := congrArg Fin.val hij; dsimp at this; exact Fin.ext (by omega)
    target_injective := fun i j hij ↦ by
      dsimp only at hij; split_ifs at hij with hi hj hj
      · have hv : P.target ⟨i.1, hi⟩ = P.target ⟨j.1, hj⟩ :=
          Fin.ext (by simpa using congrArg Fin.val hij)
        exact Fin.ext (by simpa using congrArg Fin.val (P.target_injective hv))
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val hij))
          (((P.mem_looseNodes _).mp (eL _).2).2 _)
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val hij.symm))
          (((P.mem_looseNodes _).mp (eL _).2).2 _)
      · have hsub := congrArg Fin.val
          (eL.injective (Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hij))))
        exact Fin.ext (by dsimp at hsub; omega)
    disjoint_source_target := fun i j hij ↦ by
      split_ifs at hij with hi hj hj
      · exact P.disjoint_source_target _ _ (Fin.ext (by simpa using congrArg Fin.val hij))
      · exact (((P.mem_looseNodes _).mp (eL _).2).1 _)
          (Fin.ext (by simpa using congrArg Fin.val hij))
      · have := congrArg Fin.val hij; dsimp at this; omega
      · have := congrArg Fin.val hij; dsimp at this; omega }

@[simp]
theorem extendLinkPattern_source_of_lt {m r : ℕ} (P : LabelledLinkPattern m r)
    (k : Fin (m - r)) (hk : k.1 < r) :
    ((extendLinkPattern P).source k).1 = (P.source ⟨k.1, hk⟩).1 := by
  simp [extendLinkPattern, hk]

@[simp]
theorem extendLinkPattern_target_of_lt {m r : ℕ} (P : LabelledLinkPattern m r)
    (k : Fin (m - r)) (hk : k.1 < r) :
    ((extendLinkPattern P).target k).1 = (P.target ⟨k.1, hk⟩).1 := by
  simp [extendLinkPattern, hk]

@[simp]
theorem extendLinkPattern_source_of_ge {m r : ℕ} (P : LabelledLinkPattern m r)
    (k : Fin (m - r)) (hk : r ≤ k.1) :
    ((extendLinkPattern P).source k).1 = m + (k.1 - r) := by
  simp [extendLinkPattern, Nat.not_lt.mpr hk]

/-- Extended weight vector `μ'` on `Fin (m - r)` over a field of characteristic `≠ 2`. -/
def extendWeight {K : Type*} [Field K] (m r : ℕ) (h : K) (μ : Fin r → K) : Fin (m - r) → K :=
  fun k ↦
    if hk : k.1 < r then μ ⟨k.1, hk⟩ - ((m - 2 * r : ℕ) : K) / 2 * h
    else ((k.1 + 1 : ℕ) : K) * h - (m : K) / 2 * h

theorem extendWeight_def {K : Type*} [Field K] (m r : ℕ) (h : K) (μ : Fin r → K) :
    extendWeight m r h μ = fun k ↦
      if hk : k.1 < r then μ ⟨k.1, hk⟩ - ((m - 2 * r : ℕ) : K) / 2 * h
      else ((k.1 + 1 : ℕ) : K) * h - (m : K) / 2 * h := by rfl

@[simp]
theorem extendWeight_of_lt {K : Type*} [Field K] (m r : ℕ) (h : K) (μ : Fin r → K)
    (k : Fin (m - r)) (hk : k.1 < r) :
    extendWeight m r h μ k = μ ⟨k.1, hk⟩ - ((m - 2 * r : ℕ) : K) / 2 * h := by
  simp [extendWeight_def, hk]

@[simp]
theorem extendWeight_of_ge {K : Type*} [Field K] (m r : ℕ) (h : K) (μ : Fin r → K)
    (k : Fin (m - r)) (hk : r ≤ k.1) :
    extendWeight m r h μ k = ((k.1 + 1 : ℕ) : K) * h - (m : K) / 2 * h := by
  simp [extendWeight_def, Nat.not_lt.mpr hk]

/-- Node-weight shift identity under `(m, r) ↦ (2(m - r), m - r)` over a field of char `≠ 2`:
every original node weight shifts by the constant `((m - 2r)/2) h`. -/
theorem minNodeWeight_extendWeight {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m r : ℕ} (hrm : 2 * r ≤ m) (h : K) (μ : Fin r → K) (i : Fin m) :
    minNodeWeight (2 * (m - r)) (m - r) h (extendWeight m r h μ) ⟨i.1, by omega⟩ =
      minNodeWeight m r h μ i + ((m - 2 * r : ℕ) : K) / 2 * h := by
  have hm_cast : (m : K) = 2 * (r : K) + ((m - 2 * r : ℕ) : K) := by
    simpa [Nat.cast_add, Nat.cast_mul] using
      congrArg (Nat.cast : ℕ → K) (by omega : m = 2 * r + (m - 2 * r))
  have hmr_cast : ((m - r : ℕ) : K) = (r : K) + ((m - 2 * r : ℕ) : K) := by
    rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
  by_cases hi1 : i.1 < r
  · rw [minNodeWeight_of_lt (2 * (m - r)) (m - r) h _ ⟨i.1, by omega⟩ (by dsimp; omega),
      extendWeight_of_lt m r h μ ⟨i.1, by omega⟩ hi1,
      minNodeWeight_of_lt m r h μ i hi1, hmr_cast]
    field_simp [h2]; ring
  · by_cases hi2 : i.1 < m - r
    · rw [minNodeWeight_of_lt (2 * (m - r)) (m - r) h _ ⟨i.1, by omega⟩ hi2,
        extendWeight_of_ge m r h μ ⟨i.1, hi2⟩ (by dsimp; omega),
        minNodeWeight_of_loose m r h μ i (by omega) hi2, hm_cast, hmr_cast]
      field_simp [h2]; ring
    · rw [minNodeWeight_of_ge (2 * (m - r)) (m - r) h _ (by omega) ⟨i.1, by omega⟩
          (by dsimp; omega),
        minNodeWeight_of_ge m r h μ hrm i (by omega)]
      have hsub : 2 * (m - r) - (m - r) = m - r := by omega
      have hk_lt : i.1 - (2 * (m - r) - (m - r)) < r := by omega
      rw [extendWeight_of_lt m r h μ _ hk_lt]
      have hidx : (⟨i.1 - (2 * (m - r) - (m - r)), hk_lt⟩ : Fin r) =
          ⟨i.1 - (m - r), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hsub]; ring

/-- Differences of node weights on original nodes are invariant under the extension map. -/
theorem minNodeWeight_extendWeight_sub {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m r : ℕ} (hrm : 2 * r ≤ m) (h : K) (μ : Fin r → K) (i j : Fin m) :
    minNodeWeight (2 * (m - r)) (m - r) h (extendWeight m r h μ) ⟨i.1, by omega⟩ -
      minNodeWeight (2 * (m - r)) (m - r) h (extendWeight m r h μ) ⟨j.1, by omega⟩ =
    minNodeWeight m r h μ i - minNodeWeight m r h μ j := by
  rw [minNodeWeight_extendWeight h2 hrm h μ i, minNodeWeight_extendWeight h2 hrm h μ j]; ring

end

end Papers.arxiv_2404_08911
