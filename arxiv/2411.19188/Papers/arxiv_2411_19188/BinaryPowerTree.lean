module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. A. Alochukwu, Audace A. V.
   Dossou-Olory, Fadekemi J. Osaye, Valisoa R. M. Rakotonarivo, Shashank Ravichandran, Sarah J.
   Selkirk, Hua Wang, Hays Whitlatch, "Characterization of Trees with Maximum Security",
   arXiv:2411.19188, https://arxiv.org/abs/2411.19188, DOI:
   https://doi.org/10.46298/dmtcs.14872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2411_19188.TreeOperations
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Binary-Power Trees (`T_L`), Binary Power Representations, and Partition Vectors (`M`)

Binary-power trees, binary power representations, and complete-subtree partitions for Alochukwu et
al., *Characterization of Trees with Maximum Security* (`arXiv:2411.19188`), under standard axioms.

## Main declarations
- `Papers.arxiv_2411_19188.IsBinaryPowerRep`, `Papers.arxiv_2411_19188.binaryPowerRep`,
  `Papers.arxiv_2411_19188.numBinaryZeros`, `Papers.arxiv_2411_19188.binaryPowerTree`,
  `Papers.arxiv_2411_19188.security_binaryPowerTree_binaryPowerRep`,
  `Papers.arxiv_2411_19188.IsCompleteBinarySubtree`,
  `Papers.arxiv_2411_19188.IsSaturatedVertex`, `Papers.arxiv_2411_19188.partitionVector`,
  `Papers.arxiv_2411_19188.exists_ne_saturated_eq_protectionNumber`

## Source correspondence & errata
Section 2 (`sec:binary-power`, `def:T-L`, Claim in `theo:tl`) and Section 3. Errata: None.
-/

public section
namespace Papers.arxiv_2411_19188
open SimpleGraph

/-! ### 1. Perfect Binary Tree Invariants -/
private def graftRootPerfectBinaryTreeIso (n : ℕ) :
    graftRoot (perfectBinaryTree n) (perfectBinaryTree n) .root .root ≃g
      perfectBinaryTree (n + 1) where
  toFun | none => .root | some (.inl u) => .left u | some (.inr v) => .right v
  invFun | .root => none | .left u => some (.inl u) | .right v => some (.inr v)
  left_inv | none | some (.inl _) | some (.inr _) => rfl
  right_inv | .root | .left _ | .right _ => rfl
  map_rel_iff' {a b} := by rcases a with _ | u | u <;> rcases b with _ | v | v <;>
    simp [graftRoot_def, perfectBinaryTree_adj_root_iff]
/-- Every perfect binary tree `perfectBinaryTree h` is a proper binary tree at `.root`. -/
theorem isProperBinaryTree_perfectBinaryTree (h : ℕ) :
    IsProperBinaryTree (perfectBinaryTree h) .root :=
  Nat.recOn h (isProperBinaryTree_iff.mpr ⟨isTree_perfectBinaryTree 0, fun u ↦ Or.inl
    (Set.ext fun w ↦ ⟨fun hc ↦ by cases u; cases w; exact hc.1.ne rfl, False.elim⟩)⟩)
    fun h ih ↦ (iso_isProperBinaryTree_iff (graftRootPerfectBinaryTreeIso h)).mp
      (isProperBinaryTree_graftRoot ih ih)
/-- Rooted leaves of `perfectBinaryTree h` are precisely the vertices at depth `h`. -/
theorem isRootedLeaf_perfectBinaryTree_iff {h : ℕ} {v : PerfectBinaryTreeVertex h} :
    IsRootedLeaf (isTree_perfectBinaryTree h) .root v ↔ v.depth = h := by
  rcases h with _ | h
  · cases v; exact ⟨fun _ ↦ rfl, fun _ ↦ (isRootedLeaf_iff _).mpr fun w hw ↦ by
      cases w; exact hw.ne rfl⟩
  · by_cases hv : v = .root
    · subst hv; refine ⟨fun h ↦ False.elim ((isRootedLeaf_iff _).mp h (.left .root)
        (((isTree_perfectBinaryTree _).isChild_def _ _ _).mpr
          ⟨by simp, (isTree_perfectBinaryTree _).isAncestor_root _ _⟩)), by simp⟩
    · rw [isRootedLeaf_iff_degree_eq_one_of_ne_root (isTree_perfectBinaryTree _) hv,
        degree_perfectBinaryTree_eq_one_iff (by omega)]
/-- Every perfect binary tree `perfectBinaryTree h` has `2 ^ h` rooted leaves. -/
theorem numRootedLeaves_perfectBinaryTree (h : ℕ) :
    numRootedLeaves (isTree_perfectBinaryTree h) .root = 2 ^ h := by
  have hcard := card_eq_two_mul_numRootedLeaves_sub_one (isProperBinaryTree_perfectBinaryTree h)
  have := one_le_numRootedLeaves (isTree_perfectBinaryTree h) .root; have := @Nat.one_le_two_pow h
  rw [card_perfectBinaryTreeVertex, pow_succ'] at hcard; omega
/-- Every vertex `v` of `perfectBinaryTree h` has protection number `h - v.depth`. -/
theorem protectionNumber_perfectBinaryTree {h : ℕ} (v : PerfectBinaryTreeVertex h) :
    protectionNumber (isTree_perfectBinaryTree h) .root v = h - v.depth := Nat.recOn h (fun w ↦ by
    cases w; rw [(protectionNumber_eq_zero_iff (isTree_perfectBinaryTree 0)).mpr
      (isRootedLeaf_perfectBinaryTree_iff.mpr rfl)]; rfl) (fun h ih w ↦ by
    let ht := isTree_perfectBinaryTree h
    rw [← iso_protectionNumber_eq (graftRootPerfectBinaryTreeIso h).symm
      (isTree_perfectBinaryTree (h + 1)) .root w]; rcases w with _ | u | u
    exacts [(protectionNumber_graftRoot_none ht ht .root .root).trans
        (by simp only [ih, PerfectBinaryTreeVertex.depth_root, Nat.sub_zero, min_self]; omega),
      (protectionNumber_graftRoot_inl ht ht .root .root u).trans (by simp [ih]),
      (protectionNumber_graftRoot_inr ht ht .root .root u).trans (by simp [ih])]) v
/-- Security of the perfect binary tree `perfectBinaryTree h` is `2 ^ (h + 1) - h - 2`. -/
theorem security_perfectBinaryTree (h : ℕ) :
    security (isTree_perfectBinaryTree h) .root = 2 ^ (h + 1) - h - 2 := Nat.recOn h (by
    rw [security_def, Fintype.sum_equiv perfectBinaryTreeVertexZeroEquiv _ (fun _ ↦ 0)
      (fun v ↦ by rw [protectionNumber_perfectBinaryTree]; cases v; simp)]; simp) fun h ih ↦
    (iso_security_eq (graftRootPerfectBinaryTreeIso h).symm (isTree_perfectBinaryTree (h + 1))
      .root).symm.trans ((security_graftRoot (isTree_perfectBinaryTree h)
        (isTree_perfectBinaryTree h) .root .root).trans (by
      rw [ih, protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root, min_self]
      have : h + 2 ≤ 2 ^ (h + 1) := Nat.lt_two_pow_self; rw [pow_succ, pow_succ]; omega))

/-! ### 2. Binary Power Representation and Binary Zeros -/
/-- `IsBinaryPowerRep L ℓ`: `L` is strictly decreasing and `(L.map (2 ^ ·)).sum = ℓ`. -/
def IsBinaryPowerRep (L : List ℕ) (ℓ : ℕ) : Prop := L.Pairwise (· > ·) ∧ (L.map (2 ^ ·)).sum = ℓ
theorem isBinaryPowerRep_def (L : List ℕ) (ℓ : ℕ) :
    IsBinaryPowerRep L ℓ ↔ L.Pairwise (· > ·) ∧ (L.map (2 ^ ·)).sum = ℓ := by rfl
@[simp, grind =] theorem isBinaryPowerRep_iff {L : List ℕ} {ℓ : ℕ} :
    IsBinaryPowerRep L ℓ ↔ L.Pairwise (· > ·) ∧ (L.map (2 ^ ·)).sum = ℓ := by rfl
/-- Canonical strictly decreasing binary power representation `(n₁, ..., nₖ)` of `ℓ`. -/
def binaryPowerRep (ℓ : ℕ) : List ℕ := (Nat.bitIndices ℓ).reverse
theorem binaryPowerRep_def (ℓ : ℕ) : binaryPowerRep ℓ = (Nat.bitIndices ℓ).reverse := by rfl
@[simp] theorem binaryPowerRep_zero : binaryPowerRep 0 = [] := by simp [binaryPowerRep]
/-- `binaryPowerRep ℓ` is a valid binary power representation of `ℓ`. -/
theorem isBinaryPowerRep_binaryPowerRep (ℓ : ℕ) : IsBinaryPowerRep (binaryPowerRep ℓ) ℓ := by
  rw [isBinaryPowerRep_iff, binaryPowerRep_def, List.pairwise_reverse, List.map_reverse,
    List.sum_reverse, Nat.sum_map_two_pow_bitIndices]
  exact ⟨(Nat.bitIndices_sorted (n := ℓ)).pairwise, rfl⟩
/-- Uniqueness of the strictly decreasing binary power representation of `ℓ`. -/
theorem eq_binaryPowerRep_of_isBinaryPowerRep {L : List ℕ} {ℓ : ℕ} (h : IsBinaryPowerRep L ℓ) :
    L = binaryPowerRep ℓ := by
  have hs := List.sortedLT_iff_pairwise.mpr (List.pairwise_reverse.mpr h.1)
  rw [binaryPowerRep_def, ← h.2, ← List.sum_reverse, ← List.map_reverse,
    Nat.bitIndices_sum_map_two_pow hs, List.reverse_reverse]
@[simp] theorem binaryPowerRep_eq_nil_iff {ℓ : ℕ} : binaryPowerRep ℓ = [] ↔ ℓ = 0 :=
  ⟨fun h ↦ by simpa [h, eq_comm] using (isBinaryPowerRep_binaryPowerRep ℓ).2,
    fun h ↦ h ▸ binaryPowerRep_zero⟩
/-- `binaryPowerRep ℓ` is nonempty iff `1 ≤ ℓ`. -/
theorem binaryPowerRep_ne_nil_iff {ℓ : ℕ} : binaryPowerRep ℓ ≠ [] ↔ 1 ≤ ℓ := by
  rw [ne_eq, binaryPowerRep_eq_nil_iff]; omega
private theorem sum_map_two_pow_lt_of_pairwise :
    ∀ {L : List ℕ} {n : ℕ}, L.Pairwise (· > ·) → (∀ x ∈ L, x < n) → (L.map (2 ^ ·)).sum < 2 ^ n
  | [], _, _, _ => by simp
  | a :: M, n, hdec, hlt => by
    obtain ⟨haM, hM⟩ := List.pairwise_cons.mp hdec; have := sum_map_two_pow_lt_of_pairwise hM haM
    have hle : 2 ^ (a + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (hlt a List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons]; rw [pow_succ] at hle; omega
/-- Leading exponent of `binaryPowerRep ℓ` for `1 ≤ ℓ` equals `Nat.log 2 ℓ`. -/
theorem head_binaryPowerRep {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (binaryPowerRep ℓ).head (binaryPowerRep_ne_nil_iff.mpr hℓ) = Nat.log 2 ℓ := by
  obtain ⟨hdec, hsum⟩ := isBinaryPowerRep_binaryPowerRep ℓ
  obtain ⟨a, M, hL⟩ := List.exists_cons_of_ne_nil (binaryPowerRep_ne_nil_iff.mpr hℓ)
  simp only [hL, List.head_cons]; rw [hL] at hdec hsum
  obtain ⟨haM, hM⟩ := List.pairwise_cons.mp hdec; have := sum_map_two_pow_lt_of_pairwise hM haM
  simp only [List.map_cons, List.sum_cons] at hsum
  have := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr (by omega : 2 ^ a ≤ ℓ)
  have := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr
    (by rw [pow_succ]; omega : ℓ < 2 ^ (a + 1)); omega
/-- Number of zeros in the binary digit expansion of `ℓ`. -/
def numBinaryZeros (ℓ : ℕ) : ℕ := (Nat.digits 2 ℓ).count 0
theorem numBinaryZeros_def (ℓ : ℕ) : numBinaryZeros ℓ = (Nat.digits 2 ℓ).count 0 := by rfl
private theorem length_bitIndices_add_count_zero (m : ℕ) :
    (Nat.bitIndices m).length + (Nat.digits 2 m).count 0 = (Nat.digits 2 m).length := by
  induction m using Nat.strong_induction_on with | ind m ih =>
  rcases eq_or_ne m 0 with rfl | hm; · simp
  have := ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega))
  rw [Nat.digits_eq_cons_digits_div Nat.one_lt_two hm]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h]
  · rw [show Nat.bitIndices m = (Nat.bitIndices (m / 2)).map (· + 1) by
        conv_lhs => rw [show m = 2 * (m / 2) by omega, Nat.bitIndices_two_mul]]
    simp only [List.length_map, List.count_cons_self, List.length_cons]; omega
  · rw [show Nat.bitIndices m = 0 :: (Nat.bitIndices (m / 2)).map (· + 1) by
        conv_lhs => rw [show m = 2 * (m / 2) + 1 by omega, Nat.bitIndices_two_mul_add_one],
      List.count_cons_of_ne (by decide)]; simp only [List.length_cons, List.length_map]; omega
/-- Binary length identity `k + z(ℓ) = ⌊log₂ ℓ⌋ + 1` for `1 ≤ ℓ`. -/
theorem length_binaryPowerRep_add_numBinaryZeros {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (binaryPowerRep ℓ).length + numBinaryZeros ℓ = Nat.log 2 ℓ + 1 := by
  rw [binaryPowerRep_def, List.length_reverse, numBinaryZeros_def,
    length_bitIndices_add_count_zero, Nat.length_digits 2 ℓ Nat.one_lt_two (by omega)]
/-- Weakly decreasing binary-power sums of `ℓ` are `Nodup` iff equal to `binaryPowerRep ℓ`. -/
theorem nodup_iff_eq_binaryPowerRep {M : List ℕ} {ℓ : ℕ}
    (hM : M.Pairwise (· ≥ ·)) (hsum : (M.map (2 ^ ·)).sum = ℓ) : M.Nodup ↔ M = binaryPowerRep ℓ :=
  ⟨fun hnd ↦ eq_binaryPowerRep_of_isBinaryPowerRep
    ⟨(hM.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2.symm, hsum⟩,
    fun h ↦ by rw [h, binaryPowerRep_def, List.nodup_reverse]; exact Nat.bitIndices_nodup⟩

/-! ### 3. Binary-Power Tree `T_L` (`binaryPowerTree`) -/
/-- Vertices of `binaryPowerTree L` for `L = [n₁, ..., nₖ]`. -/
inductive BinaryPowerTreeVertex (L : List ℕ) : Type
  | block (i : Fin L.length) (u : PerfectBinaryTreeVertex (L.get i))
  | spine (i : Fin L.length) (hi : 0 < i.val)
  deriving DecidableEq
/-- Canonical equivalence decomposing `BinaryPowerTreeVertex L` into block and spine vertices. -/
def binaryPowerTreeVertexEquiv (L : List ℕ) : BinaryPowerTreeVertex L ≃
    (Σ i, PerfectBinaryTreeVertex (L.get i)) ⊕ {i : Fin L.length // 0 < i.val} where
  toFun | .block i u => .inl ⟨i, u⟩ | .spine i hi => .inr ⟨i, hi⟩
  invFun | .inl ⟨i, u⟩ => .block i u | .inr ⟨i, hi⟩ => .spine i hi
  left_inv | .block _ _ | .spine _ _ => rfl
  right_inv | .inl ⟨_, _⟩ | .inr ⟨_, _⟩ => rfl
/-- Finiteness of `BinaryPowerTreeVertex L`. -/
instance instFintypeBinaryPowerTreeVertex (L : List ℕ) : Fintype (BinaryPowerTreeVertex L) :=
  Fintype.ofEquiv _ (binaryPowerTreeVertexEquiv L).symm
/-- Root `c_i = u_i` of the `i`-th complete binary tree block in `binaryPowerTree L`. -/
def blockRoot (L : List ℕ) (i : Fin L.length) : BinaryPowerTreeVertex L := .block i .root
theorem blockRoot_def (L : List ℕ) (i : Fin L.length) : blockRoot L i = .block i .root := by rfl
@[simp] theorem blockRoot_inj {L : List ℕ} {i j : Fin L.length} :
    blockRoot L i = blockRoot L j ↔ i = j :=
  ⟨fun h ↦ by rw [blockRoot_def, blockRoot_def] at h; injection h with hij _, fun h ↦ h ▸ rfl⟩
/-- The `i`-th spine vertex `v_{i+1}` of `P = v₁ v₂ ... vₖ` (`v₁ = blockRoot L 0` for `i = 0`). -/
def spineVertex (L : List ℕ) (i : Fin L.length) : BinaryPowerTreeVertex L :=
  if hi : 0 < i.val then .spine i hi else .block i .root
theorem spineVertex_def (L : List ℕ) (i : Fin L.length) :
    spineVertex L i = if hi : 0 < i.val then .spine i hi else .block i .root := by rfl
@[simp] theorem spineVertex_of_pos {L : List ℕ} {i : Fin L.length} (hi : 0 < i.val) :
    spineVertex L i = .spine i hi := by simp [spineVertex_def, hi]
theorem spineVertex_of_val_eq_zero {L : List ℕ} {i : Fin L.length} (hi : i.val = 0) :
    spineVertex L i = blockRoot L i := by simp [spineVertex_def, blockRoot_def, hi]
@[simp] theorem spineVertex_inj {L : List ℕ} {i j : Fin L.length} :
    spineVertex L i = spineVertex L j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩; rw [spineVertex_def, spineVertex_def] at h
  by_cases hi : 0 < i.val <;> by_cases hj : 0 < j.val <;>
    simp only [hi, hj, ↓reduceDIte] at h <;> cases h <;> rfl
/-- Designated root `vₖ` of `binaryPowerTree L` for a nonempty list `L`. -/
def binaryPowerTreeRoot (L : List ℕ) (hL : L ≠ []) : BinaryPowerTreeVertex L :=
  spineVertex L ⟨L.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hL) Nat.one_pos⟩
theorem binaryPowerTreeRoot_def (L : List ℕ) (hL : L ≠ []) : binaryPowerTreeRoot L hL =
    spineVertex L ⟨L.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hL) Nat.one_pos⟩ := by rfl
private abbrev PbtV := PerfectBinaryTreeVertex
private abbrev BptV := BinaryPowerTreeVertex
private def bptAdjSpec {L : List ℕ} : BptV L → BptV L → Prop
  | .block i u, .block j v => ∃ h : i = j, (perfectBinaryTree (L.get j)).Adj (h ▸ u) v
  | .spine i _, .block j v | .block j v, .spine i _ =>
      v = .root ∧ (i = j ∨ (i.val = 1 ∧ j.val = 0))
  | .spine i _, .spine j _ => i.val + 1 = j.val ∨ j.val + 1 = i.val
/-- The binary-power tree `T_L` for `L = [n₁, ..., nₖ]`. -/
def binaryPowerTree (L : List ℕ) : SimpleGraph (BinaryPowerTreeVertex L) where
  Adj a b := (∃ (i : Fin L.length) (u v : PerfectBinaryTreeVertex (L.get i)),
      a = .block i u ∧ b = .block i v ∧ (perfectBinaryTree (L.get i)).Adj u v) ∨
    (∃ i j : Fin L.length, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      a = spineVertex L i ∧ b = spineVertex L j) ∨ (∃ i : Fin L.length, 0 < i.val ∧
      ((a = spineVertex L i ∧ b = blockRoot L i) ∨ (a = blockRoot L i ∧ b = spineVertex L i)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨i, u, v, rfl, rfl, huv⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    exacts [Or.inl ⟨i, v, u, rfl, rfl, huv.symm⟩, Or.inr (Or.inl ⟨j, i, hij.symm, rfl, rfl⟩),
      Or.inr (Or.inr ⟨i, hi, Or.inr ⟨h2, h1⟩⟩), Or.inr (Or.inr ⟨i, hi, Or.inl ⟨h2, h1⟩⟩)]⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨i, u, _, rfl, hb, huv⟩ | ⟨_, _, _, rfl, hb⟩ | ⟨_, hi, ⟨rfl, hb⟩ | ⟨hb, rfl⟩⟩
    · cases hb; exact (perfectBinaryTree (L.get i)).loopless.irrefl u huv
    · cases spineVertex_inj.mp hb; omega
    all_goals rw [spineVertex_of_pos hi, blockRoot_def] at hb; nomatch hb⟩
theorem binaryPowerTree_def (L : List ℕ) (a b : BinaryPowerTreeVertex L) :
    (binaryPowerTree L).Adj a b ↔ (∃ (i : Fin L.length) (u v : PerfectBinaryTreeVertex (L.get i)),
        a = .block i u ∧ b = .block i v ∧ (perfectBinaryTree (L.get i)).Adj u v) ∨
      (∃ i j : Fin L.length, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
        a = spineVertex L i ∧ b = spineVertex L j) ∨ (∃ i : Fin L.length, 0 < i.val ∧
        ((a = spineVertex L i ∧ b = blockRoot L i) ∨ (a = blockRoot L i ∧ b = spineVertex L i))) :=
  by rfl
/-- Decidability of adjacency in `binaryPowerTree L`. -/
instance instDecidableRelBinaryPowerTreeAdj (L : List ℕ) :
    DecidableRel (binaryPowerTree L).Adj := fun a b ↦ by rw [binaryPowerTree_def]; infer_instance
private theorem binaryPowerTree_adj_eq_spec {L : List ℕ} (a b : BptV L) :
    (binaryPowerTree L).Adj a b ↔ bptAdjSpec a b := by
  rw [binaryPowerTree_def]; refine ⟨?_, ?_⟩
  · rintro (⟨i, u, v, rfl, rfl, huv⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨_, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨rfl, huv⟩
    · by_cases hi : 0 < i.val <;> by_cases hj : 0 < j.val <;>
        simp only [spineVertex_def, hi, hj, ↓reduceDIte] <;> dsimp only [bptAdjSpec]
      exacts [hij, ⟨rfl, Or.inr (by omega)⟩, ⟨rfl, Or.inr (by omega)⟩, by omega]
    all_goals simp [spineVertex_of_pos hi, blockRoot_def, bptAdjSpec]
  · rcases a with ⟨i, u⟩ | ⟨i, hi⟩ <;> rcases b with ⟨j, v⟩ | ⟨j, hj⟩ <;> dsimp only [bptAdjSpec]
    · rintro ⟨rfl, huv⟩; exact Or.inl ⟨i, u, v, rfl, rfl, huv⟩
    · rintro ⟨rfl, rfl | ⟨_, hi0⟩⟩; exacts [
        Or.inr (Or.inr ⟨j, hj, Or.inr ⟨rfl, (spineVertex_of_pos hj).symm⟩⟩),
        Or.inr (Or.inl ⟨i, j, .inl (by omega), (spineVertex_of_val_eq_zero hi0).symm,
          (spineVertex_of_pos hj).symm⟩)]
    · rintro ⟨rfl, rfl | ⟨_, hj0⟩⟩; exacts [
        Or.inr (Or.inr ⟨i, hi, Or.inl ⟨(spineVertex_of_pos hi).symm, rfl⟩⟩),
        Or.inr (Or.inl ⟨i, j, .inr (by omega), (spineVertex_of_pos hi).symm,
          (spineVertex_of_val_eq_zero hj0).symm⟩)]
    · exact fun hij ↦ Or.inr (Or.inl ⟨i, j, hij, (spineVertex_of_pos hi).symm,
        (spineVertex_of_pos hj).symm⟩)
section BptAdj
variable {L : List ℕ} {i j : Fin L.length}
@[simp, grind =] theorem binaryPowerTree_adj_block_block {u : PerfectBinaryTreeVertex (L.get i)}
    {v : PerfectBinaryTreeVertex (L.get j)} : (binaryPowerTree L).Adj (.block i u) (.block j v) ↔
      ∃ h : i = j, (perfectBinaryTree (L.get j)).Adj (h ▸ u) v := binaryPowerTree_adj_eq_spec _ _
@[simp, grind =] theorem binaryPowerTree_adj_spine_block {hi : 0 < i.val}
    {v : PerfectBinaryTreeVertex (L.get j)} : (binaryPowerTree L).Adj (.spine i hi) (.block j v) ↔
      v = .root ∧ (i = j ∨ (i.val = 1 ∧ j.val = 0)) := binaryPowerTree_adj_eq_spec _ _
@[simp, grind =] theorem binaryPowerTree_adj_block_spine {hi : 0 < i.val}
    {v : PerfectBinaryTreeVertex (L.get j)} : (binaryPowerTree L).Adj (.block j v) (.spine i hi) ↔
      v = .root ∧ (i = j ∨ (i.val = 1 ∧ j.val = 0)) := binaryPowerTree_adj_eq_spec _ _
@[simp, grind =] theorem binaryPowerTree_adj_spine_spine {hi : 0 < i.val} {hj : 0 < j.val} :
    (binaryPowerTree L).Adj (.spine i hi) (.spine j hj) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := binaryPowerTree_adj_eq_spec _ _
/-- Adjacency between spine vertices `spineVertex L i` and `spineVertex L j`. -/
theorem binaryPowerTree_adj_spineVertex_spineVertex :
    (binaryPowerTree L).Adj (spineVertex L i) (spineVertex L j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [spineVertex_def, spineVertex_def]; split_ifs with hi hj hj
  exacts [binaryPowerTree_adj_spine_spine,
    by simp only [binaryPowerTree_adj_spine_block, Fin.ext_iff, true_and]; omega,
    by simp only [binaryPowerTree_adj_block_spine, Fin.ext_iff, true_and]; omega,
    by cases (Fin.ext (by omega) : i = j); simp]
/-- Adjacency between `spineVertex L i` and `blockRoot L j`. -/
theorem binaryPowerTree_adj_spineVertex_blockRoot :
    (binaryPowerTree L).Adj (spineVertex L i) (blockRoot L j) ↔
      (0 < i.val ∧ i = j) ∨ (i.val = 1 ∧ j.val = 0) := by
  rw [spineVertex_def, blockRoot_def]; split_ifs with hi; · simp [hi]
  exact ⟨fun h ↦ by obtain ⟨rfl, hadj⟩ := binaryPowerTree_adj_block_block.mp h; exact
      ((perfectBinaryTree _).loopless.irrefl _ hadj).elim, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega⟩
end BptAdj
private def pbtCast {a b : ℕ} (h : a = b) (u : PbtV a) : PbtV b := h ▸ u
@[simp] private theorem pbtCast_pbtCast {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (u : PbtV a) :
    pbtCast h₂ (pbtCast h₁ u) = pbtCast (h₁.trans h₂) u := by subst h₁; subst h₂; rfl
@[simp] private theorem pbtCast_self {a : ℕ} (h : a = a) (u : PbtV a) : pbtCast h u = u := rfl
@[simp] private theorem pbtCast_eq_root_iff {a b : ℕ} (h : a = b) (u : PbtV a) :
    pbtCast h u = .root ↔ u = .root := by subst h; rfl
@[simp] private theorem pbtCast_adj_iff {a b} (h : a = b) (u v : PbtV a) :
    (perfectBinaryTree b).Adj (pbtCast h u) (pbtCast h v) ↔ (perfectBinaryTree a).Adj u v := by
  subst h; rfl
@[simp] private theorem pbtCast_depth {a b : ℕ} (h : a = b) (u : PbtV a) :
    (pbtCast h u).depth = u.depth := by subst h; rfl
/-- For a singleton height `[n]`, `binaryPowerTree [n]` is isomorphic to `perfectBinaryTree n`. -/
def binaryPowerTreeSingletonIso (n : ℕ) : binaryPowerTree [n] ≃g perfectBinaryTree n where
  toFun | .block ⟨0, _⟩ u => u | .spine ⟨0, _⟩ hi => absurd hi (Nat.lt_irrefl 0)
        | .block ⟨_ + 1, hk⟩ _ | .spine ⟨_ + 1, hk⟩ _ => absurd hk (by simp)
  invFun u := .block ⟨0, Nat.one_pos⟩ u
  left_inv | .block ⟨0, _⟩ _ => rfl | .spine ⟨0, _⟩ hi => absurd hi (Nat.lt_irrefl 0)
           | .block ⟨_ + 1, hk⟩ _ | .spine ⟨_ + 1, hk⟩ _ => absurd hk (by simp)
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨⟨_ | _, ha⟩, _⟩ | ⟨⟨_ | _, ha⟩, hi⟩
    · rcases b with ⟨⟨_ | _, hb⟩, _⟩ | ⟨⟨_ | _, hb⟩, hj⟩
      exacts [by simp, absurd hb (by simp), absurd hj (Nat.lt_irrefl 0), absurd hb (by simp)]
    exacts [absurd ha (by simp), absurd hi (Nat.lt_irrefl 0), absurd ha (by simp)]
@[simp] theorem binaryPowerTreeSingletonIso_root (n : ℕ) :
    binaryPowerTreeSingletonIso n (binaryPowerTreeRoot [n] (by simp)) = .root := by rfl
private def appendSnocInv (L) (hL : L ≠ []) (m) : Option (BptV L ⊕ PbtV m) → BptV (L ++ [m])
  | none => .spine ⟨L.length, by simp⟩ (List.length_pos_of_ne_nil hL)
  | some (.inl (.block i u)) => .block ⟨↑i, by simp⟩ (pbtCast (List.getElem_append_left i.2).symm u)
  | some (.inl (.spine i hi)) => .spine ⟨i.val, by simp⟩ hi
  | some (.inr w) => .block ⟨L.length, by simp⟩ (pbtCast (by simp : _ = m).symm w)
private theorem val_eq_length {L : List ℕ} {m} {i : Fin (L ++ [m]).length} (h : ¬i.val < L.length) :
    i.val = L.length := by
  have := i.isLt; simp only [List.length_append, List.length_singleton] at this; omega
private def appendSnocTo (L : List ℕ) (m : ℕ) : BptV (L ++ [m]) → Option (BptV L ⊕ PbtV m)
  | .block i u => if hi : i.val < L.length then
      some (.inl (.block ⟨i.val, hi⟩ (pbtCast (List.getElem_append_left hi) u)))
    else some (.inr (pbtCast (by simp [val_eq_length hi]) u))
  | .spine i hi => if hlt : i.val < L.length then some (.inl (.spine ⟨i.val, hlt⟩ hi)) else none
private theorem appendSnoc_adj_none_inl (L : List ℕ) (hL : L ≠ []) (m : ℕ) (x : BptV L) :
    (binaryPowerTree (L ++ [m])).Adj (appendSnocInv L hL m none)
      (appendSnocInv L hL m (some (.inl x))) ↔ x = binaryPowerTreeRoot L hL := by
  let rIdx : Fin L.length := ⟨L.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hL) Nat.one_pos⟩
  change _ ↔ x = spineVertex L rIdx; rw [spineVertex_def]
  rcases x with ⟨j, v⟩ | ⟨j, hj⟩ <;> have := j.isLt <;> dsimp only [appendSnocInv]
  · rw [binaryPowerTree_adj_spine_block, pbtCast_eq_root_iff, Fin.ext_iff]; dsimp only
    split_ifs with hk1
    · dsimp only [rIdx] at hk1; exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ by nomatch h⟩
    · cases (Fin.ext (by dsimp only [rIdx] at hk1 ⊢; omega) : j = rIdx); dsimp only [rIdx] at hk1 ⊢
      exact ⟨fun ⟨hv, _⟩ ↦ hv ▸ rfl, fun h ↦ ⟨by injection h, Or.inr (by omega)⟩⟩
  · rw [binaryPowerTree_adj_spine_spine]; split_ifs with hk1
    · simp only [BinaryPowerTreeVertex.spine.injEq, Fin.ext_iff]; dsimp [rIdx] at hk1 ⊢; omega
    · dsimp only [rIdx] at hk1; exact ⟨fun _ ↦ by omega, fun h ↦ by nomatch h⟩
/-- Gluing isomorphism for `binaryPowerTree (L ++ [m])` via `graftRoot` (`L ≠ []`). -/
def binaryPowerTreeAppendSingletonIso (L : List ℕ) (hL : L ≠ []) (m : ℕ) :
    binaryPowerTree (L ++ [m]) ≃g
      graftRoot (binaryPowerTree L) (perfectBinaryTree m) (binaryPowerTreeRoot L hL) .root :=
  RelIso.symm {
    toFun := appendSnocInv L hL m, invFun := appendSnocTo L m
    left_inv | none | some (.inr _) => by simp [appendSnocInv, appendSnocTo]
             | some (.inl (.block i _)) | some (.inl (.spine i _)) =>
                 by simp [appendSnocInv, appendSnocTo, i.isLt]
    right_inv x := by
      rcases x with ⟨i, _⟩ | ⟨i, _⟩ <;> dsimp only [appendSnocTo] <;> split_ifs with hlt
      exacts [by simp [appendSnocInv],
        by dsimp [appendSnocInv]; cases (Fin.ext (val_eq_length hlt) : i = ⟨_, by simp⟩); simp,
        rfl, by dsimp [appendSnocInv]; cases (Fin.ext (val_eq_length hlt) : i = ⟨_, by simp⟩); rfl]
    map_rel_iff' {a b} := by
      have hnot (x : BptV L) (w : PbtV m) : ¬(binaryPowerTree (L ++ [m])).Adj
          (appendSnocInv L hL m (some (.inl x))) (appendSnocInv L hL m (some (.inr w))) := by
        rcases x with ⟨i, _⟩ | ⟨i, _⟩ <;> dsimp only [appendSnocInv]
        · rw [binaryPowerTree_adj_block_block]; exact fun ⟨h, _⟩ ↦ i.isLt.ne (Fin.mk.inj h)
        · rw [binaryPowerTree_adj_spine_block]; rintro ⟨_, h | ⟨_, h0⟩⟩
          exacts [i.isLt.ne (Fin.mk.inj h), (List.length_pos_of_ne_nil hL).ne' h0]
      simp only [Equiv.coe_fn_mk]; match a, b with
      | none, none | none, some (.inr _) | some (.inr _), none => simp [appendSnocInv]
      | none, some (.inl y) => rw [graftRoot_adj_none_inl, appendSnoc_adj_none_inl]
      | some (.inl x), none => rw [adj_comm, graftRoot_adj_inl_none, appendSnoc_adj_none_inl]
      | some (.inl x), some (.inr z) => simp [hnot x z]
      | some (.inr w), some (.inl y) => rw [adj_comm]; simp [hnot y w]
      | some (.inr _), some (.inr _) => dsimp only [appendSnocInv]; simp [graftRoot_adj_inr_inr]
      | some (.inl x), some (.inl y) =>
        rw [graftRoot_adj_inl_inl]
        rcases x with ⟨i, u⟩ | ⟨i, _⟩ <;> rcases y with ⟨j, v⟩ | ⟨_, _⟩ <;> dsimp [appendSnocInv]
        · rw [binaryPowerTree_adj_block_block, binaryPowerTree_adj_block_block]
          exact ⟨fun ⟨h, huv⟩ ↦ by cases (Fin.ext (Fin.mk.inj h) : i = j); simpa using huv,
            fun ⟨h, huv⟩ ↦ by cases h; exact ⟨rfl, by simpa using huv⟩⟩
        exacts [by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp] }
private theorem binaryPowerTreeAppendSingletonIso_apply (L : List ℕ) (hL : L ≠ []) (m : ℕ) (x) :
    binaryPowerTreeAppendSingletonIso L hL m x = appendSnocTo L m x := by rfl
@[simp] theorem binaryPowerTreeAppendSingletonIso_root (L : List ℕ) (hL : L ≠ []) (m : ℕ) :
    binaryPowerTreeAppendSingletonIso L hL m (binaryPowerTreeRoot (L ++ [m]) (by simp)) = none :=
  by rw [binaryPowerTreeAppendSingletonIso_apply, binaryPowerTreeRoot_def,
    spineVertex_of_pos (by simp [List.length_pos_of_ne_nil hL])]; simp [appendSnocTo]
@[elab_as_elim] private theorem nonempty_snoc_ind {motive : ∀ L : List ℕ, L ≠ [] → Prop}
    (base : ∀ m, motive [m] (List.cons_ne_nil m []))
    (step : ∀ M (hM : M ≠ []) m, motive M hM → motive (M ++ [m]) (by simp))
    (L : List ℕ) (hL : L ≠ []) : motive L hL := by
  induction L using List.reverseRecOn with
  | nil => exact (hL rfl).elim
  | append_singleton M m ih =>
    rcases eq_or_ne M [] with rfl | hM; exacts [base m, step M hM m (ih hM)]
/-- Every `binaryPowerTree L` (`L ≠ []`) is a proper binary tree at `binaryPowerTreeRoot L hL`. -/
theorem isProperBinaryTree_binaryPowerTree {L : List ℕ} (hL : L ≠ []) :
    IsProperBinaryTree (binaryPowerTree L) (binaryPowerTreeRoot L hL) :=
  nonempty_snoc_ind (fun m ↦ (iso_isProperBinaryTree_iff (binaryPowerTreeSingletonIso m)).mpr
    (by simpa using isProperBinaryTree_perfectBinaryTree m)) (fun M hM m ih ↦
    (iso_isProperBinaryTree_iff (binaryPowerTreeAppendSingletonIso M hM m)).mpr
      (by simpa using isProperBinaryTree_graftRoot ih (isProperBinaryTree_perfectBinaryTree m)))
    L hL
/-- Number of rooted leaves of `binaryPowerTree L` (`L ≠ []`) equals `(L.map (2 ^ ·)).sum`. -/
theorem numRootedLeaves_binaryPowerTree {L : List ℕ} (hL : L ≠ []) :
    numRootedLeaves (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL) =
      (L.map (2 ^ ·)).sum :=
  nonempty_snoc_ind (fun m ↦ by rw [iso_numRootedLeaves_eq (binaryPowerTreeSingletonIso m)]; simp
    [numRootedLeaves_perfectBinaryTree]) (fun M hM m ih ↦ by
    rw [iso_numRootedLeaves_eq (binaryPowerTreeAppendSingletonIso M hM m),
      binaryPowerTreeAppendSingletonIso_root, numRootedLeaves_graftRoot
        (isProperBinaryTree_binaryPowerTree hM).isTree (isTree_perfectBinaryTree m),
      ih, numRootedLeaves_perfectBinaryTree]; simp) L hL
private def bptRank (L : List ℕ) : BptV L → ℕ
  | .block i u => L.get i - u.depth | .spine i _ => L.get i + 1
private theorem lt_bptRank_root {M : List ℕ} (hM : M ≠ []) {m : ℕ}
    (hdec : (M ++ [m]).Pairwise (· > ·)) : m < bptRank M (binaryPowerTreeRoot M hM) := by
  have hltM : M.length - 1 < M.length := Nat.sub_lt (List.length_pos_of_ne_nil hM) Nat.one_pos
  have := (List.pairwise_append.mp hdec).2.2 _ (List.getElem_mem hltM) m (by simp)
  rw [binaryPowerTreeRoot_def, spineVertex_def]
  split_ifs <;> simp only [bptRank, PerfectBinaryTreeVertex.depth_root,
    Nat.sub_zero, List.get_eq_getElem] <;> omega
private theorem protectionNumber_binaryPowerTree_eq {L : List ℕ} (hL : L ≠ [])
    (hdec : L.Pairwise (· > ·)) (x : BptV L) :
    protectionNumber (isProperBinaryTree_binaryPowerTree hL).isTree
      (binaryPowerTreeRoot L hL) x = bptRank L x := by
  induction L, hL using nonempty_snoc_ind with
  | base m =>
    rcases x with ⟨⟨_ | _, hi⟩, u⟩ | ⟨⟨_ | _, hi⟩, h0⟩
    · rw [← iso_protectionNumber_eq (binaryPowerTreeSingletonIso m),
        binaryPowerTreeSingletonIso_root]; exact protectionNumber_perfectBinaryTree u
    exacts [absurd hi (by simp), absurd h0 (Nat.lt_irrefl 0), absurd hi (by simp)]
  | step M hM m ih =>
    have ihM := ih (List.pairwise_append.mp hdec).1
    let hTM := (isProperBinaryTree_binaryPowerTree hM).isTree; let ht := isTree_perfectBinaryTree m
    have : m < protectionNumber hTM (binaryPowerTreeRoot M hM) (binaryPowerTreeRoot M hM) :=
      (ihM _).symm ▸ lt_bptRank_root hM hdec
    rw [← iso_protectionNumber_eq (binaryPowerTreeAppendSingletonIso M hM m) _ _ x,
      binaryPowerTreeAppendSingletonIso_root, binaryPowerTreeAppendSingletonIso_apply]
    rcases x with ⟨i, u⟩ | ⟨i, hi⟩ <;> dsimp only [appendSnocTo, bptRank] <;> split_ifs with hlt
    · rw [protectionNumber_graftRoot_inl hTM ht, ihM]; simp [bptRank, List.getElem_append_left hlt]
    · rw [protectionNumber_graftRoot_inr hTM ht, protectionNumber_perfectBinaryTree]
      simp [val_eq_length hlt]
    · rw [protectionNumber_graftRoot_inl hTM ht, ihM]; simp [bptRank, List.getElem_append_left hlt]
    · rw [protectionNumber_graftRoot_none hTM ht, protectionNumber_perfectBinaryTree]
      simp only [PerfectBinaryTreeVertex.depth_root, Nat.sub_zero, List.get_eq_getElem,
        val_eq_length hlt, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero]; omega
/-- Protection number of `.block i u` in `binaryPowerTree L` when `L` is strictly decreasing. -/
theorem protectionNumber_binaryPowerTree_block {L : List ℕ} (hL : L ≠ [])
    (hdec : L.Pairwise (· > ·)) (i : Fin L.length) (u : PerfectBinaryTreeVertex (L.get i)) :
    protectionNumber (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL)
      (.block i u) = L.get i - u.depth := protectionNumber_binaryPowerTree_eq hL hdec (.block i u)
/-- Protection number of `blockRoot L i` in `binaryPowerTree L` (`L` strictly decreasing). -/
theorem protectionNumber_binaryPowerTree_blockRoot {L : List ℕ} (hL : L ≠ [])
    (hdec : L.Pairwise (· > ·)) (i : Fin L.length) :
    protectionNumber (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL)
      (blockRoot L i) = L.get i :=
  (protectionNumber_binaryPowerTree_block hL hdec i .root).trans (Nat.sub_zero _)
/-- Protection number of `spineVertex L i` in `binaryPowerTree L` (`L` strictly decreasing). -/
theorem protectionNumber_binaryPowerTree_spineVertex {L : List ℕ} (hL : L ≠ [])
    (hdec : L.Pairwise (· > ·)) (i : Fin L.length) :
    protectionNumber (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL)
      (spineVertex L i) = if i.val = 0 then L.get i else L.get i + 1 := by
  rw [protectionNumber_binaryPowerTree_eq hL hdec, spineVertex_def]; by_cases hi : 0 < i.val
  exacts [by simp [hi, bptRank, Nat.ne_of_gt hi], by simp [show i.val = 0 by omega, bptRank]]
private theorem head_add_length_add_one_le_two_mul_sum {L : List ℕ} (hL : L ≠ [])
    (hdec : L.Pairwise (· > ·)) : L.head hL + L.length + 1 ≤ 2 * (L.map (2 ^ ·)).sum := by
  rcases List.exists_cons_of_ne_nil hL with ⟨a, N, rfl⟩
  have hsub : (a :: N).toFinset ⊆ Finset.range (a + 1) := fun x hx ↦ by
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | hxN
    exacts [Finset.mem_range.mpr (Nat.lt_add_one x),
      Finset.mem_range.mpr (Nat.lt_succ_of_lt ((List.pairwise_cons.mp hdec).1 x hxN))]
  have hkl := (List.toFinset_card_of_nodup (hdec.imp ne_of_gt)).symm.trans_le
    ((Finset.card_le_card hsub).trans_eq (Finset.card_range (a + 1)))
  simp only [List.head_cons, List.length_cons, List.map_cons, List.sum_cons] at hkl ⊢
  have : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self; omega
/-- Security of `binaryPowerTree L` for a nonempty strictly decreasing height list `L`. -/
theorem security_binaryPowerTree {L : List ℕ} (hL : L ≠ []) (hdec : L.Pairwise (· > ·)) :
    security (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL) =
      2 * (L.map (2 ^ ·)).sum - L.head hL - L.length - 1 := by
  induction L, hL using nonempty_snoc_ind with
  | base m =>
    rw [← iso_security_eq (binaryPowerTreeSingletonIso m), binaryPowerTreeSingletonIso_root,
      security_perfectBinaryTree]; simp only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.head_cons, List.length_singleton, pow_succ']; omega
  | step M hM m ih =>
    have hM_dec : M.Pairwise (· > ·) := (List.pairwise_append.mp hdec).1
    let hTM := (isProperBinaryTree_binaryPowerTree hM).isTree
    have : m < protectionNumber hTM (binaryPowerTreeRoot M hM) (binaryPowerTreeRoot M hM) :=
      (protectionNumber_binaryPowerTree_eq hM hM_dec _).symm ▸ lt_bptRank_root hM hdec
    rw [← iso_security_eq (binaryPowerTreeAppendSingletonIso M hM m),
      binaryPowerTreeAppendSingletonIso_root, security_graftRoot hTM (isTree_perfectBinaryTree m),
      ih hM_dec, security_perfectBinaryTree, protectionNumber_perfectBinaryTree]
    have := head_add_length_add_one_le_two_mul_sum hM hM_dec; have := @Nat.lt_two_pow_self m
    simp only [PerfectBinaryTreeVertex.depth_root, Nat.sub_zero, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
      List.head_append_of_ne_nil hM, List.length_append, List.length_singleton, pow_succ']; omega
/-- Security of `binaryPowerTree (binaryPowerRep ℓ)` for `1 ≤ ℓ`. -/
theorem security_binaryPowerTree_binaryPowerRep {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    security (isProperBinaryTree_binaryPowerTree (binaryPowerRep_ne_nil_iff.mpr hℓ)).isTree
      (binaryPowerTreeRoot (binaryPowerRep ℓ) (binaryPowerRep_ne_nil_iff.mpr hℓ)) =
      2 * (ℓ - Nat.log 2 ℓ - 1) + numBinaryZeros ℓ := by
  have hne := binaryPowerRep_ne_nil_iff.mpr hℓ
  obtain ⟨hdec, hsum⟩ := isBinaryPowerRep_binaryPowerRep ℓ
  rw [security_binaryPowerTree hne hdec, hsum, head_binaryPowerRep hℓ]
  have := length_binaryPowerRep_add_numBinaryZeros hℓ; have := List.length_pos_of_ne_nil hne
  have := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp hℓ)
  have := @Nat.lt_two_pow_self (Nat.log 2 ℓ); omega

/-! ### 4. Complete Binary Subtrees, Saturated Vertices, and Partition Vectors -/
section PartitionVector
/-- Two ancestors of a common vertex in a rooted tree are comparable under `IsAncestor`. -/
theorem isAncestor_or_isAncestor_of_isAncestor {V : Type*} {T : SimpleGraph V} (hG : T.IsTree)
    {o u v w : V} (hu : hG.IsAncestor o u w) (hv : hG.IsAncestor o v w) :
    hG.IsAncestor o u v ∨ hG.IsAncestor o v u := by
  have hsupp : u ∈ ((hG.uniquePath o v).append (hG.uniquePath v w)).support := by
    rwa [hG.uniquePath_append_of_mem_support hv]
  rcases (Walk.mem_support_append_iff _ _).mp hsupp with huv | hvuw; · exact Or.inl huv
  have := hG.dist_add_dist_eq_of_mem_uniquePath_support hvuw
  rw [hG.isAncestor_iff_dist_add_dist_eq] at hu hv
  exact Or.inr (hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega))
variable {V : Type*} {T : SimpleGraph V} [Fintype V] {r : V} (hT : IsProperBinaryTree T r)
/-- Vertex `v` roots a complete binary subtree if all its leaf descendants lie at `r_p(v)`. -/
def IsCompleteBinarySubtree (v : V) : Prop :=
  ∀ u ∈ leafDescendants hT.isTree r v, T.dist u v = protectionNumber hT.isTree r v
theorem isCompleteBinarySubtree_def (v : V) : IsCompleteBinarySubtree hT v ↔
    ∀ u ∈ leafDescendants hT.isTree r v, T.dist u v = protectionNumber hT.isTree r v := by rfl
@[simp, grind =] theorem isCompleteBinarySubtree_iff {v : V} : IsCompleteBinarySubtree hT v ↔
    ∀ u ∈ leafDescendants hT.isTree r v, T.dist u v = protectionNumber hT.isTree r v := by rfl
/-- Every rooted leaf roots a complete binary subtree of height `0`. -/
theorem isCompleteBinarySubtree_of_isRootedLeaf {v : V} (hv : IsRootedLeaf hT.isTree r v) :
    IsCompleteBinarySubtree hT v := fun u hu ↦ by
  rw [leafDescendants_eq_singleton_of_isRootedLeaf hT.isTree hv] at hu
  rw [(protectionNumber_eq_zero_iff hT.isTree).mpr hv, Finset.mem_singleton.mp hu, dist_self]
private def graftRootCongrIso {A₁ A₂ B₁ B₂ : Type*} {G₁ : SimpleGraph A₁} {G₂ : SimpleGraph A₂}
    {H₁ : SimpleGraph B₁} {H₂ : SimpleGraph B₂} {r₁ : A₁} {r₂ : A₂} {s₁ : B₁} {s₂ : B₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (hr₁ : e₁ r₁ = s₁) (hr₂ : e₂ r₂ = s₂) :
    graftRoot G₁ G₂ r₁ r₂ ≃g graftRoot H₁ H₂ s₁ s₂ where
  toEquiv := Equiv.optionCongr (Equiv.sumCongr e₁.toEquiv e₂.toEquiv)
  map_rel_iff' {a b} := by subst hr₁; subst hr₂; rcases a with _ | x | x <;>
    rcases b with _ | y | y <;> simp [graftRoot_def, e₁.injective.eq_iff, e₂.injective.eq_iff,
      e₁.map_rel_iff, e₂.map_rel_iff]
private theorem isComplete_child {v c : V} (hc : hT.isTree.IsChild r v c)
    (hv : IsCompleteBinarySubtree hT v) : IsCompleteBinarySubtree hT c ∧
      protectionNumber hT.isTree r v = 1 + protectionNumber hT.isTree r c := by
  have hnl : ¬IsRootedLeaf hT.isTree r v := fun hl ↦ (isRootedLeaf_iff hT.isTree).mp hl c hc
  have hstep {u} (hu : u ∈ leafDescendants hT.isTree r c) :
      protectionNumber hT.isTree r v = 1 + T.dist u c := by
    rw [← hv u ((mem_leafDescendants_of_not_isRootedLeaf hT.isTree hnl).mpr ⟨c, hc, hu⟩),
      dist_eq_one_add_dist_of_isChild_of_mem_sector hT.isTree hc
        ((mem_leafDescendants_iff hT.isTree).mp hu).1]
  obtain ⟨u₀, hu₀, hd₀⟩ := exists_leaf_dist_eq_protectionNumber hT.isTree r c
  exact ⟨fun u hu ↦ by have := hstep hu; have := hstep hu₀; omega,
    (hstep hu₀).trans (congrArg (1 + ·) hd₀)⟩
private theorem leafDescendants_bound_and_complete_iff (v : V) :
    2 ^ protectionNumber hT.isTree r v ≤ (leafDescendants hT.isTree r v).card ∧
      (IsCompleteBinarySubtree hT v ↔
        (leafDescendants hT.isTree r v).card = 2 ^ protectionNumber hT.isTree r v) := by
  suffices h : ∀ n w, (leafDescendants hT.isTree r w).card = n →
      2 ^ protectionNumber hT.isTree r w ≤ n ∧
        (IsCompleteBinarySubtree hT w ↔ n = 2 ^ protectionNumber hT.isTree r w) from h _ v rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro w hw; by_cases hl : IsRootedLeaf hT.isTree r w
  · rw [(protectionNumber_eq_zero_iff hT.isTree).mpr hl, pow_zero, ← hw,
      leafDescendants_eq_singleton_of_isRootedLeaf hT.isTree hl, Finset.card_singleton]
    exact ⟨le_rfl, fun _ ↦ rfl, fun _ ↦ isCompleteBinarySubtree_of_isRootedLeaf hT hl⟩
  · classical
    obtain ⟨c₁, c₂, hne, hch⟩ := exists_children_pair_of_not_isRootedLeaf hT hl
    have hmem {x} : hT.isTree.IsChild r w x ↔ x = c₁ ∨ x = c₂ := by
      simp [← IsTree.mem_children_iff, hch]
    have hsum := hw.symm.trans ((card_leafDescendants_eq_sum_children hT.isTree hl).trans (by
      rw [show hT.isTree.childrenFinset r w = {c₁, c₂} by
        ext; simp [IsTree.mem_childrenFinset_iff, hmem], Finset.sum_pair hne]))
    have := Finset.card_pos.mpr (leafDescendants_nonempty hT.isTree r c₁)
    have := Finset.card_pos.mpr (leafDescendants_nonempty hT.isTree r c₂)
    obtain ⟨_, ih₁⟩ := ih _ (by omega) c₁ rfl; obtain ⟨_, ih₂⟩ := ih _ (by omega) c₂ rfl
    have hpw := protectionNumber_eq_one_add_min hT.isTree hch
    set p₁ := protectionNumber hT.isTree r c₁; set p₂ := protectionNumber hT.isTree r c₂
    have := Nat.pow_le_pow_right Nat.zero_lt_two (min_le_left p₁ p₂)
    have := Nat.pow_le_pow_right Nat.zero_lt_two (min_le_right p₁ p₂)
    rw [hpw, pow_add, pow_one]; refine ⟨by omega, fun hc ↦ ?_, fun _ ↦ ?_⟩
    · obtain ⟨hc₁', _⟩ := isComplete_child hT (hmem.mpr (.inl rfl)) hc
      obtain ⟨hc₂', _⟩ := isComplete_child hT (hmem.mpr (.inr rfl)) hc
      have heq : p₁ = p₂ := by omega
      rw [ih₁.mp hc₁', ih₂.mp hc₂', heq] at hsum; rw [heq, min_self]; omega
    · have hp_eq : p₁ = p₂ := Nat.pow_right_injective (by omega) (by omega : 2 ^ p₁ = 2 ^ p₂)
      have hc₁' := ih₁.mpr (by omega); have hc₂' := ih₂.mpr (by omega)
      intro u hu; rw [hpw, hp_eq, min_self]
      obtain ⟨c, hcm, huc⟩ := (mem_leafDescendants_of_not_isRootedLeaf hT.isTree hl).mp hu
      rw [dist_eq_one_add_dist_of_isChild_of_mem_sector hT.isTree
        (hT.isTree.mem_children_iff.mp hcm) ((mem_leafDescendants_iff hT.isTree).mp huc).1]
      rcases hch ▸ hcm with rfl | rfl; exacts [by rw [hc₁' u huc]; omega, by rw [hc₂' u huc]]
/-- Every vertex `v` has at least `2 ^ protectionNumber hT.isTree r v` leaf descendants. -/
theorem two_pow_protectionNumber_le_card_leafDescendants (v : V) :
    2 ^ protectionNumber hT.isTree r v ≤ (leafDescendants hT.isTree r v).card :=
  (leafDescendants_bound_and_complete_iff hT v).1
/-- `IsCompleteBinarySubtree hT v` iff `v` has `2 ^ protectionNumber hT.isTree r v` leaves. -/
theorem isCompleteBinarySubtree_iff_card_leafDescendants_eq {v : V} :
    IsCompleteBinarySubtree hT v ↔
      (leafDescendants hT.isTree r v).card = 2 ^ protectionNumber hT.isTree r v :=
  (leafDescendants_bound_and_complete_iff hT v).2
private theorem isComplete_induce_sector {W : Type*} [Fintype W] {G : SimpleGraph W} {r₀ v : W}
    (hG : IsProperBinaryTree G r₀) [Fintype (hG.isTree.sector r₀ v)]
    (hv : IsCompleteBinarySubtree hG v) : IsCompleteBinarySubtree
      (isProperBinaryTree_induce_sector hG v) ⟨v, hG.isTree.self_mem_sector r₀ v⟩ := fun x hx ↦ by
  rw [mem_leafDescendants_iff, isRootedLeaf_induce_sector_iff] at hx
  rw [dist_induce_sector, protectionNumber_induce_sector]
  exact hv x.1 ((mem_leafDescendants_iff hG.isTree).mpr ⟨x.2, hx.2⟩)
private theorem exists_iso_perfectBinaryTree_of_root : ∀ (n : ℕ) {W : Type*} [Fintype W]
    {G : SimpleGraph W} {r₀ : W} (hG : IsProperBinaryTree G r₀), IsCompleteBinarySubtree hG r₀ →
    protectionNumber hG.isTree r₀ r₀ = n → ∃ e : G ≃g perfectBinaryTree n, e r₀ = .root
  | 0, W, _, _, r₀, hG, _, hp₀ => by
    have hl := (protectionNumber_eq_zero_iff hG.isTree).mp hp₀
    have hcard := card_eq_two_mul_numRootedLeaves_sub_one hG
    rw [numRootedLeaves_def, ← leafDescendants_root_eq_rootedLeaves,
      leafDescendants_eq_singleton_of_isRootedLeaf hG.isTree hl, Finset.card_singleton] at hcard
    have huniv : ∀ w : W, w = r₀ := fun w ↦ Fintype.card_le_one_iff.mp (by omega) w r₀
    exact ⟨⟨⟨fun _ ↦ .root, fun _ ↦ r₀, fun w ↦ (huniv w).symm, fun v ↦ by cases v; rfl⟩,
      fun {a b} ↦ by rw [huniv a, huniv b]; simp⟩, rfl⟩
  | n + 1, _, _, G, r₀, hG, hcomp, hp₀ => by
    classical
    obtain ⟨c₁, c₂, _, hch, e₀, he₀⟩ := exists_iso_graftRoot hG
      (fun hl ↦ by rw [(protectionNumber_eq_zero_iff hG.isTree).mpr hl] at hp₀; omega)
    have hsub {c} (h : c = c₁ ∨ c = c₂) : ∃ e : G.induce (hG.isTree.sector r₀ c) ≃g
        perfectBinaryTree n, e ⟨c, hG.isTree.self_mem_sector r₀ c⟩ = .root := by
      obtain ⟨hc, _⟩ := isComplete_child hG (c := c)
        (by simp [← IsTree.mem_children_iff, hch, h]) hcomp
      exact exists_iso_perfectBinaryTree_of_root n _ (isComplete_induce_sector hG hc)
        (by rw [protectionNumber_induce_sector]; dsimp; omega)
    obtain ⟨e₁, he₁⟩ := hsub (.inl rfl); obtain ⟨e₂, he₂⟩ := hsub (.inr rfl)
    exact ⟨(e₀.trans (graftRootCongrIso e₁ e₂ he₁ he₂)).trans (graftRootPerfectBinaryTreeIso n),
      by simp [he₀, graftRootCongrIso, graftRootPerfectBinaryTreeIso]⟩
/-- `IsCompleteBinarySubtree hT v` iff the sector at `v` is root-isomorphic to `c_{r_p(v)}`. -/
theorem isCompleteBinarySubtree_iff_exists_iso {v : V} : IsCompleteBinarySubtree hT v ↔
    ∃ e : T.induce (hT.isTree.sector r v) ≃g perfectBinaryTree (protectionNumber hT.isTree r v),
      e ⟨v, hT.isTree.self_mem_sector r v⟩ = .root := by
  classical
  let rv : hT.isTree.sector r v := ⟨v, hT.isTree.self_mem_sector r v⟩
  refine ⟨fun hc ↦ exists_iso_perfectBinaryTree_of_root _ (isProperBinaryTree_induce_sector hT v)
      (isComplete_induce_sector hT hc) (protectionNumber_induce_sector hT.isTree r v rv),
    fun ⟨e, herv⟩ u hu ↦ ?_⟩
  rw [mem_leafDescendants_iff] at hu; let x : hT.isTree.sector r v := ⟨u, hu.1⟩
  have hx : IsRootedLeaf (isTree_perfectBinaryTree _) .root (e x) := by
    rw [← herv, iso_isRootedLeaf_iff e (isTree_induce_sector hT.isTree r v),
      isRootedLeaf_induce_sector_iff]; exact hu.2
  rw [← dist_induce_sector hT.isTree r v x rv, ← e.dist_eq x rv, herv,
    dist_perfectBinaryTree_root_right, isRootedLeaf_perfectBinaryTree_iff.mp hx]
/-- Vertex `v` is saturated if `T(v)` is complete and no proper ancestor of `v` is complete. -/
def IsSaturatedVertex (v : V) : Prop := IsCompleteBinarySubtree hT v ∧
    ∀ u : V, hT.isTree.IsAncestor r u v → u ≠ v → ¬IsCompleteBinarySubtree hT u
theorem isSaturatedVertex_def (v : V) : IsSaturatedVertex hT v ↔ IsCompleteBinarySubtree hT v ∧
    ∀ u : V, hT.isTree.IsAncestor r u v → u ≠ v → ¬IsCompleteBinarySubtree hT u := by rfl
@[simp, grind =] theorem isSaturatedVertex_iff {v : V} : IsSaturatedVertex hT v ↔
    IsCompleteBinarySubtree hT v ∧
      ∀ u : V, hT.isTree.IsAncestor r u v → u ≠ v → ¬IsCompleteBinarySubtree hT u := by rfl
/-- Finset of saturated vertices of a finite proper binary tree `(T, r)`. -/
noncomputable def saturatedVertices : Finset V :=
  (Set.toFinite {v : V | IsSaturatedVertex hT v}).toFinset
theorem saturatedVertices_def :
    saturatedVertices hT = (Set.toFinite {v : V | IsSaturatedVertex hT v}).toFinset := by rfl
@[simp, grind =] theorem mem_saturatedVertices_iff {v : V} :
    v ∈ saturatedVertices hT ↔ IsSaturatedVertex hT v := Set.Finite.mem_toFinset _
/-- Distinct saturated vertices have disjoint sectors. -/
theorem disjoint_sector_of_isSaturatedVertex_ne {u v : V}
    (hu : IsSaturatedVertex hT u) (hv : IsSaturatedVertex hT v) (hne : u ≠ v) :
    Disjoint (hT.isTree.sector r u) (hT.isTree.sector r v) :=
  Set.disjoint_left.mpr fun _ hwu hwv ↦ (isAncestor_or_isAncestor_of_isAncestor hT.isTree hwu
    hwv).elim (fun huv ↦ hv.2 u huv hne hu.1) (fun hvu ↦ hu.2 v hvu hne.symm hv.1)
/-- Every rooted leaf in a finite proper binary tree has a unique saturated ancestor. -/
theorem existsUnique_saturated_ancestor_of_isRootedLeaf {u : V} (hu : IsRootedLeaf hT.isTree r u) :
    ∃! v : V, IsSaturatedVertex hT v ∧ hT.isTree.IsAncestor r v u := by
  classical
  obtain ⟨v, hv_mem, hv_min⟩ := ((hT.isTree.ancestorFinset r u).filter
    (IsCompleteBinarySubtree hT)).exists_min_image (T.vertexLength r) ⟨u, Finset.mem_filter.mpr
      ⟨hT.isTree.mem_ancestorFinset_iff.mpr (hT.isTree.isAncestor_refl r u),
        isCompleteBinarySubtree_of_isRootedLeaf hT hu⟩⟩
  obtain ⟨hv_anc, hv_comp⟩ := Finset.mem_filter.mp hv_mem
  rw [hT.isTree.mem_ancestorFinset_iff] at hv_anc
  have hv_sat : IsSaturatedVertex hT v := ⟨hv_comp, fun w hwu hwne hw_comp ↦ by
    have := hv_min w (Finset.mem_filter.mpr
      ⟨hT.isTree.mem_ancestorFinset_iff.mpr (hT.isTree.isAncestor_trans hwu hv_anc), hw_comp⟩)
    have := hT.isTree.vertexLength_lt_of_isAncestor_ne hwu hwne; omega⟩
  exact ⟨v, ⟨hv_sat, hv_anc⟩, fun v' ⟨hv'_sat, hv'_anc⟩ ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (disjoint_sector_of_isSaturatedVertex_ne hT hv'_sat hv_sat hne)
      hv'_anc hv_anc⟩
/-- Summing `2 ^ protectionNumber` over all saturated vertices gives `numRootedLeaves`. -/
theorem sum_pow_protectionNumber_saturatedVertices :
    ∑ v ∈ saturatedVertices hT, 2 ^ protectionNumber hT.isTree r v =
      numRootedLeaves hT.isTree r := by
  classical
  have hpart : rootedLeaves hT.isTree r =
      (saturatedVertices hT).biUnion (leafDescendants hT.isTree r) := Finset.ext fun u ↦ by
    simp only [mem_rootedLeaves_iff, Finset.mem_biUnion, mem_saturatedVertices_iff,
      mem_leafDescendants_iff, IsTree.mem_sector_iff]
    exact ⟨fun hu ↦ let ⟨v, ⟨hs, ha⟩, _⟩ := existsUnique_saturated_ancestor_of_isRootedLeaf hT hu
      ⟨v, hs, ha, hu⟩, fun ⟨_, _, _, hu⟩ ↦ hu⟩
  have hdisj : (saturatedVertices hT : Set V).PairwiseDisjoint (leafDescendants hT.isTree r) :=
    fun v₁ h₁ v₂ h₂ hne ↦ Finset.disjoint_left.mpr fun _ u₁ u₂ ↦ by
      simp only [Finset.mem_coe, mem_saturatedVertices_iff, mem_leafDescendants_iff] at *
      exact Set.disjoint_left.mp (disjoint_sector_of_isSaturatedVertex_ne hT h₁ h₂ hne) u₁.1 u₂.1
  rw [numRootedLeaves_def, hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun v hv ↦ ((isCompleteBinarySubtree_iff_card_leafDescendants_eq
    hT).mp ((mem_saturatedVertices_iff hT).mp hv).1).symm
/-- Partition vector `M = (m₁, ..., mⱼ)` of `(T, r)` in weakly decreasing order. -/
noncomputable def partitionVector : List ℕ :=
  ((saturatedVertices hT).val.map (protectionNumber hT.isTree r)).sort (· ≥ ·)
theorem partitionVector_def : partitionVector hT =
    ((saturatedVertices hT).val.map (protectionNumber hT.isTree r)).sort (· ≥ ·) := by rfl
/-- Entries of `partitionVector hT` are sorted in weakly decreasing order (`· ≥ ·`). -/
theorem partitionVector_pairwise_ge :
    (partitionVector hT).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ (· ≥ ·)
/-- Length of `partitionVector hT` equals `(saturatedVertices hT).card`. -/
theorem length_partitionVector : (partitionVector hT).length = (saturatedVertices hT).card := by
  rw [partitionVector_def, Multiset.length_sort, Multiset.card_map, Finset.card_def]
/-- Binary powers of `partitionVector hT` sum to `numRootedLeaves hT.isTree r`. -/
theorem sum_two_pow_partitionVector :
    ((partitionVector hT).map (2 ^ ·)).sum = numRootedLeaves hT.isTree r := by
  rw [partitionVector_def, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq,
    Multiset.map_map]; exact sum_pow_protectionNumber_saturatedVertices hT
/-- `partitionVector hT` is `Nodup` iff equal to `binaryPowerRep` of leaf count. -/
theorem nodup_partitionVector_iff : (partitionVector hT).Nodup ↔
    partitionVector hT = binaryPowerRep (numRootedLeaves hT.isTree r) :=
  nodup_iff_eq_binaryPowerRep (partitionVector_pairwise_ge hT) (sum_two_pow_partitionVector hT)
/-- Non-canonical `partitionVector hT` contains repeated entries (`¬Nodup`). -/
theorem not_nodup_partitionVector_of_ne_binaryPowerRep
    (hne : partitionVector hT ≠ binaryPowerRep (numRootedLeaves hT.isTree r)) :
    ¬(partitionVector hT).Nodup := mt (nodup_partitionVector_iff hT).mp hne
/-- Non-canonical `partitionVector hT` yields two distinct saturated vertices of equal rank. -/
theorem exists_ne_saturated_eq_protectionNumber
    (hne : partitionVector hT ≠ binaryPowerRep (numRootedLeaves hT.isTree r)) :
    ∃ u ∈ saturatedVertices hT, ∃ w ∈ saturatedVertices hT,
      u ≠ w ∧ protectionNumber hT.isTree r u = protectionNumber hT.isTree r w := by
  by_contra hall; push Not at hall; refine not_nodup_partitionVector_of_ne_binaryPowerRep hT hne ?_
  have hperm : List.Perm (partitionVector hT) ((saturatedVertices hT).toList.map
      (protectionNumber hT.isTree r)) := Multiset.coe_eq_coe.mp (by
    rw [partitionVector_def, Multiset.sort_eq, ← Finset.coe_toList, Multiset.map_coe])
  exact hperm.nodup_iff.mpr ((Finset.nodup_toList _).map_on fun u hu w hw heq ↦ by_contra
    fun hne' ↦ hall u (Finset.mem_toList.mp hu) w (Finset.mem_toList.mp hw) hne' heq)
end PartitionVector
end Papers.arxiv_2411_19188
