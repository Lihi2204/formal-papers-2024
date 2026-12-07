module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Govindarajan, Shivkumar
   Chandrasekaran, Patrick Dewilde, "Tree Quasi-separable Matrices: A Simultaneous
   Generalization of Sequentially and Hierarchically Semiseparable Representations",
   arXiv:2402.13381 (staged source: arXiv:2402.13381v2), https://arxiv.org/abs/2402.13381,
   DOI: https://doi.org/10.1137/24m1682348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13381.HSSUnification

/-!
# HSS-to-TSS Equivalence, HSS Rank Profiles, GIRS Inheritance, and Witnesses

This module proves the reverse matrix unification theorem `HSSGenerator.toTSSGenerator_toMatrix`,
defines `IsHSSWithRankProfile`, establishes the exact equivalence with `IsTSSWithRankProfile`
on binary cluster trees, derives GIRS inheritance `IsHSSWithRankProfile.hasGIRS_of_le`, and
exhibits concrete `[Nontrivial]` positive and negative rational witnesses on the 5-node binary
cluster tree from Sections 2.2 and 3.4 of Govindarajan and Chandrasekaran, *Tree Semi-separable
Matrices* (`arXiv:2402.13381v2`), under standard Lean axioms.

## Main declarations

- **HSS-to-TSS matrix equivalence & rank-profile reindexing**:
  `HSSGenerator.toTSSGenerator_toMatrix`, `HSSChildTree.reindexRankProfile`,
  `HSSGenerator.reindexRankProfile`, `HSSGenerator.toMatrix_reindexRankProfile`.
- **HSS rank profiles & GIRS inheritance**:
  `IsHSSWithRankProfile`, `isHSSWithRankProfile_def`,
  `isHSSWithRankProfile_iff`,
  `isHSSWithRankProfile_iff_isTSSWithRankProfile`,
  `isTSSWithRankProfile_extDim_iff_isHSSWithRankProfile`,
  `instFintypeExtDim`, `IsHSSWithRankProfile.hasGIRS_of_le`.
- **Concrete `[Nontrivial]` 5-node binary tree witnesses over `ℚ`**:
  `hssFiveNodeTree`, `hssFiveNodeZeroProfile`, `hssFiveNodeOneProfile`,
  `hssFiveNodeWitnessGen`, `hssFiveNodeWitness`,
  `hssFiveNodeWitness_def`, `hssFiveNodeWitness_spec`,
  `exists_isHSSWithRankProfile_fiveNode`,
  `exists_not_isHSSWithRankProfile_fiveNode`.

## Source correspondence

Corresponds to `main.tex`: `\label{sec:HSS}`, and the HSS half of
`\label{sec:HSSandSSSandTSS}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_13381

open Matrix

section HSSRankProfile

private lemma toHSSChildTree_toTSSGenerator_branch_left {R : Type*}
    {tL tR : HSSBinTree} {m : (HSSBinTree.branch tL tR).Leaf → Type*}
    {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ}
    (l : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
      (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
    (r : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
      (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
    (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    [Zero R] :
    let S := (HSSGenerator.branch l r vLR vRL).toTSSGenerator
    let dDownL := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inl ()))
    let dUpL := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inl ()))
    S.restrictLeft.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inl d_out.fst), Sum.inr (Sum.inl d_out.snd)),
        d_out.adj⟩ dDownL (congrArg (fun x ↦ Sum.inr (Sum.inl x)) h).symm)
      (fun d_in h ↦ S.trans dUpL ⟨(Sum.inr (Sum.inl d_in.fst), Sum.inr (Sum.inl d_in.snd)),
        d_in.adj⟩ (congrArg (fun x ↦ Sum.inr (Sum.inl x)) h))
      (S.out dDownL) (S.inp dUpL) =
      l.toHSSGenerator.toTSSGenerator.toHSSChildTree
        l.rootDownTrans l.rootUpTrans l.rootOut l.rootInp := by
  cases l <;> rfl

private lemma toHSSChildTree_toTSSGenerator_branch_right {R : Type*}
    {tL tR : HSSBinTree} {m : (HSSBinTree.branch tL tR).Leaf → Type*}
    {n : (HSSBinTree.branch tL tR).Leaf → Type*}
    {ρUp ρDown : (HSSBinTree.branch tL tR).ChildEdge → ℕ}
    (l : HSSChildTree tL (fun a ↦ m (Sum.inl a)) (fun a ↦ n (Sum.inl a))
      (ρDown (Sum.inl (Sum.inl ()))) (ρUp (Sum.inl (Sum.inl ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inl e))) (fun e ↦ ρDown (Sum.inr (Sum.inl e))) R)
    (r : HSSChildTree tR (fun b ↦ m (Sum.inr b)) (fun b ↦ n (Sum.inr b))
      (ρDown (Sum.inl (Sum.inr ()))) (ρUp (Sum.inl (Sum.inr ())))
      (fun e ↦ ρUp (Sum.inr (Sum.inr e))) (fun e ↦ ρDown (Sum.inr (Sum.inr e))) R)
    (vLR : Matrix (Fin (ρDown (Sum.inl (Sum.inl ())))) (Fin (ρUp (Sum.inl (Sum.inr ())))) R)
    (vRL : Matrix (Fin (ρDown (Sum.inl (Sum.inr ())))) (Fin (ρUp (Sum.inl (Sum.inl ())))) R)
    [Zero R] :
    let S := (HSSGenerator.branch l r vLR vRL).toTSSGenerator
    let dDownR := (HSSBinTree.branch tL tR).downDart (Sum.inl (Sum.inr ()))
    let dUpR := (HSSBinTree.branch tL tR).upDart (Sum.inl (Sum.inr ()))
    S.restrictRight.toHSSChildTree
      (fun d_out h ↦ S.trans ⟨(Sum.inr (Sum.inr d_out.fst), Sum.inr (Sum.inr d_out.snd)),
        d_out.adj⟩ dDownR (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h).symm)
      (fun d_in h ↦ S.trans dUpR ⟨(Sum.inr (Sum.inr d_in.fst), Sum.inr (Sum.inr d_in.snd)),
        d_in.adj⟩ (congrArg (fun x ↦ Sum.inr (Sum.inr x)) h))
      (S.out dDownR) (S.inp dUpR) =
      r.toHSSGenerator.toTSSGenerator.toHSSChildTree
        r.rootDownTrans r.rootUpTrans r.rootOut r.rootInp := by
  cases r <;> rfl

private lemma tallQ_toHSSChildTree_toTSSGenerator {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut rIn : ℕ} {ρUp ρDown : t.ChildEdge → ℕ}
      (c : HSSChildTree t m n rOut rIn ρUp ρDown R),
      (c.toHSSGenerator.toTSSGenerator.toHSSChildTree
        c.rootDownTrans c.rootUpTrans c.rootOut c.rootInp).tallQ = c.tallQ
  | .leaf, _, _, _, _, _, _, .leaf _ _ _ => rfl
  | .branch tL tR, _, _, _, _, _, _, .branch l r wL wR uL uR vLR vRL => by
    ext ⟨a, row⟩ col
    have hL := toHSSChildTree_toTSSGenerator_branch_left l r vLR vRL
    have hR := toHSSChildTree_toTSSGenerator_branch_right l r vLR vRL
    have hL_q := congrArg HSSChildTree.tallQ hL
    have hR_q := congrArg HSSChildTree.tallQ hR
    rcases a with aL | aR
    · change ∑ k, _ * wL k col = ∑ k, l.tallQ ⟨aL, row⟩ k * wL k col
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * wL k col) ?_
      exact (congrFun (congrFun hL_q ⟨aL, row⟩) k).trans
        (congrFun (congrFun (tallQ_toHSSChildTree_toTSSGenerator l) ⟨aL, row⟩) k)
    · change ∑ k, _ * wR k col = ∑ k, r.tallQ ⟨aR, row⟩ k * wR k col
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * wR k col) ?_
      exact (congrFun (congrFun hR_q ⟨aR, row⟩) k).trans
        (congrFun (congrFun (tallQ_toHSSChildTree_toTSSGenerator r) ⟨aR, row⟩) k)

private lemma wideB_toHSSChildTree_toTSSGenerator {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut rIn : ℕ} {ρUp ρDown : t.ChildEdge → ℕ}
      (c : HSSChildTree t m n rOut rIn ρUp ρDown R),
      (c.toHSSGenerator.toTSSGenerator.toHSSChildTree
        c.rootDownTrans c.rootUpTrans c.rootOut c.rootInp).wideB = c.wideB
  | .leaf, _, _, _, _, _, _, .leaf _ _ _ => rfl
  | .branch tL tR, _, _, _, _, _, _, .branch l r wL wR uL uR vLR vRL => by
    ext row ⟨b, col⟩
    have hL := toHSSChildTree_toTSSGenerator_branch_left l r vLR vRL
    have hR := toHSSChildTree_toTSSGenerator_branch_right l r vLR vRL
    have hL_b := congrArg HSSChildTree.wideB hL
    have hR_b := congrArg HSSChildTree.wideB hR
    rcases b with bL | bR
    · change ∑ k, uL row k * _ = ∑ k, uL row k * l.wideB k ⟨bL, col⟩
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (uL row k * ·) ?_
      exact (congrFun (congrFun hL_b k) ⟨bL, col⟩).trans
        (congrFun (congrFun (wideB_toHSSChildTree_toTSSGenerator l) k) ⟨bL, col⟩)
    · change ∑ k, uR row k * _ = ∑ k, uR row k * r.wideB k ⟨bR, col⟩
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (uR row k * ·) ?_
      exact (congrFun (congrFun hR_b k) ⟨bR, col⟩).trans
        (congrFun (congrFun (wideB_toHSSChildTree_toTSSGenerator r) k) ⟨bR, col⟩)

private lemma toHSSGenerator_toTSSGenerator_toMatrix {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {ρUp ρDown : t.ChildEdge → ℕ}
      (H : HSSGenerator t m n ρUp ρDown R),
      H.toTSSGenerator.toHSSGenerator.toMatrix = H.toMatrix
  | .leaf, _, _, _, _, .leaf _ => rfl
  | .branch tL tR, _, _, _, _, .branch l r vLR vRL => by
    ext ⟨a, row⟩ ⟨b, col⟩
    have hL := toHSSChildTree_toTSSGenerator_branch_left l r vLR vRL
    have hR := toHSSChildTree_toTSSGenerator_branch_right l r vLR vRL
    have hsubL : (l.toHSSGenerator.toTSSGenerator.toHSSChildTree
        l.rootDownTrans l.rootUpTrans l.rootOut l.rootInp).toHSSGenerator =
        l.toHSSGenerator.toTSSGenerator.toHSSGenerator := by
      cases tL <;> rfl
    have hsubR : (r.toHSSGenerator.toTSSGenerator.toHSSChildTree
        r.rootDownTrans r.rootUpTrans r.rootOut r.rootInp).toHSSGenerator =
        r.toHSSGenerator.toTSSGenerator.toHSSGenerator := by
      cases tR <;> rfl
    have hL_m := congrArg (fun c ↦ c.toHSSGenerator.toMatrix) hL
    have hR_m := congrArg (fun c ↦ c.toHSSGenerator.toMatrix) hR
    have hL_q := (congrArg HSSChildTree.tallQ hL).trans (tallQ_toHSSChildTree_toTSSGenerator l)
    have hR_q := (congrArg HSSChildTree.tallQ hR).trans (tallQ_toHSSChildTree_toTSSGenerator r)
    have hL_b := (congrArg HSSChildTree.wideB hL).trans (wideB_toHSSChildTree_toTSSGenerator l)
    have hR_b := (congrArg HSSChildTree.wideB hR).trans (wideB_toHSSChildTree_toTSSGenerator r)
    rcases a with aL | aR <;> rcases b with bL | bR
    · exact (congrFun (congrFun hL_m ⟨aL, row⟩) ⟨bL, col⟩).trans
        (congrFun (congrFun ((congrArg HSSGenerator.toMatrix hsubL).trans
          (toHSSGenerator_toTSSGenerator_toMatrix l.toHSSGenerator)) ⟨aL, row⟩) ⟨bL, col⟩)
    · exact (Finset.sum_congr (rfl : (Finset.univ : Finset _) = _) fun c _ ↦ congrArg₂ (· * ·)
        (Finset.sum_congr (rfl : (Finset.univ : Finset _) = _) fun c' _ ↦
          congrArg (· * vLR c' c) (congrFun (congrFun hL_q ⟨aL, row⟩) c'))
        (congrFun (congrFun hR_b c) ⟨bR, col⟩))
    · exact (Finset.sum_congr (rfl : (Finset.univ : Finset _) = _) fun c _ ↦ congrArg₂ (· * ·)
        (Finset.sum_congr (rfl : (Finset.univ : Finset _) = _) fun c' _ ↦
          congrArg (· * vRL c' c) (congrFun (congrFun hR_q ⟨aR, row⟩) c'))
        (congrFun (congrFun hL_b c) ⟨bL, col⟩))
    · exact (congrFun (congrFun hR_m ⟨aR, row⟩) ⟨bR, col⟩).trans
        (congrFun (congrFun ((congrArg HSSGenerator.toMatrix hsubR).trans
          (toHSSGenerator_toTSSGenerator_toMatrix r.toHSSGenerator)) ⟨aR, row⟩) ⟨bR, col⟩)

/-- Converting any `HSSGenerator` over `t` into a `TSSGenerator` on `t.graph` with empty internal
node dimensions preserves the realized matrix identically along `t.sigmaLeafEquiv`. -/
@[simp] theorem HSSGenerator.toTSSGenerator_toMatrix {R : Type*} [Semiring R]
    {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
    {ρUp ρDown : t.ChildEdge → ℕ}
    (H : HSSGenerator t m n ρUp ρDown R) :
    ((H.toTSSGenerator).toMatrix t.isTree_graph).submatrix
      (t.sigmaLeafEquiv m) (t.sigmaLeafEquiv n) = H.toMatrix :=
  (TSSGenerator.toHSSGenerator_toMatrix H.toTSSGenerator).symm.trans
    (toHSSGenerator_toTSSGenerator_toMatrix H)

/-- Predicate asserting that a block matrix `A` indexed by the leaves of `t : HSSBinTree`
admits an HSS generator representation with upward rank profile `ρUp` and downward rank profile
`ρDown`. -/
def IsHSSWithRankProfile {R : Type*} [Semiring R] (t : HSSBinTree)
    {m : t.Leaf → Type*} {n : t.Leaf → Type*}
    (A : Matrix (Σ a : t.Leaf, m a) (Σ b : t.Leaf, n b) R)
    (ρUp ρDown : t.ChildEdge → ℕ) : Prop :=
  ∃ H : HSSGenerator t m n ρUp ρDown R, H.toMatrix = A

theorem isHSSWithRankProfile_def {R : Type*} [Semiring R] (t : HSSBinTree)
    {m : t.Leaf → Type*} {n : t.Leaf → Type*}
    (A : Matrix (Σ a : t.Leaf, m a) (Σ b : t.Leaf, n b) R)
    (ρUp ρDown : t.ChildEdge → ℕ) :
    IsHSSWithRankProfile t A ρUp ρDown =
      ∃ H : HSSGenerator t m n ρUp ρDown R, H.toMatrix = A := rfl

@[simp, grind =] theorem isHSSWithRankProfile_iff {R : Type*} [Semiring R] (t : HSSBinTree)
    {m : t.Leaf → Type*} {n : t.Leaf → Type*}
    {A : Matrix (Σ a : t.Leaf, m a) (Σ b : t.Leaf, n b) R}
    {ρUp ρDown : t.ChildEdge → ℕ} :
    IsHSSWithRankProfile t A ρUp ρDown ↔
      ∃ H : HSSGenerator t m n ρUp ρDown R, H.toMatrix = A := Iff.rfl

/-- Reindex an `HSSChildTree` along equalities of root interface ranks and child-edge rank
profiles. -/
def HSSChildTree.reindexRankProfile {R : Type*} :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut₁ rOut₂ rIn₁ rIn₂ : ℕ} {ρUp₁ ρUp₂ ρDown₁ ρDown₂ : t.ChildEdge → ℕ},
      rOut₁ = rOut₂ → rIn₁ = rIn₂ →
      (∀ e, ρUp₁ e = ρUp₂ e) → (∀ e, ρDown₁ e = ρDown₂ e) →
      HSSChildTree t m n rOut₁ rIn₁ ρUp₁ ρDown₁ R →
      HSSChildTree t m n rOut₂ rIn₂ ρUp₂ ρDown₂ R
  | .leaf, _, _, _, _, _, _, _, _, _, _, hrOut, hrIn, _, _, .leaf d q b =>
    .leaf d (q.submatrix id (Fin.cast hrOut.symm)) (b.submatrix (Fin.cast hrIn.symm) id)
  | .branch _ _, _, _, _, _, _, _, _, _, _, _, hrOut, hrIn, hUp, hDown,
      .branch l r wL wR uL uR vLR vRL =>
    .branch
      (l.reindexRankProfile (hDown (Sum.inl (Sum.inl ()))) (hUp (Sum.inl (Sum.inl ())))
        (fun e ↦ hUp (Sum.inr (Sum.inl e))) (fun e ↦ hDown (Sum.inr (Sum.inl e))))
      (r.reindexRankProfile (hDown (Sum.inl (Sum.inr ()))) (hUp (Sum.inl (Sum.inr ())))
        (fun e ↦ hUp (Sum.inr (Sum.inr e))) (fun e ↦ hDown (Sum.inr (Sum.inr e))))
      (wL.submatrix (Fin.cast (hDown (Sum.inl (Sum.inl ()))).symm) (Fin.cast hrOut.symm))
      (wR.submatrix (Fin.cast (hDown (Sum.inl (Sum.inr ()))).symm) (Fin.cast hrOut.symm))
      (uL.submatrix (Fin.cast hrIn.symm) (Fin.cast (hUp (Sum.inl (Sum.inl ()))).symm))
      (uR.submatrix (Fin.cast hrIn.symm) (Fin.cast (hUp (Sum.inl (Sum.inr ()))).symm))
      (vLR.submatrix (Fin.cast (hDown (Sum.inl (Sum.inl ()))).symm)
        (Fin.cast (hUp (Sum.inl (Sum.inr ()))).symm))
      (vRL.submatrix (Fin.cast (hDown (Sum.inl (Sum.inr ()))).symm)
        (Fin.cast (hUp (Sum.inl (Sum.inl ()))).symm))

/-- Reindex an `HSSGenerator` along equalities of upward and downward child-edge rank profiles. -/
def HSSGenerator.reindexRankProfile {R : Type*} :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {ρUp₁ ρUp₂ ρDown₁ ρDown₂ : t.ChildEdge → ℕ},
      (∀ e, ρUp₁ e = ρUp₂ e) → (∀ e, ρDown₁ e = ρDown₂ e) →
      HSSGenerator t m n ρUp₁ ρDown₁ R → HSSGenerator t m n ρUp₂ ρDown₂ R
  | .leaf, _, _, _, _, _, _, _, _, .leaf d => .leaf d
  | .branch _ _, _, _, _, _, _, _, hUp, hDown, .branch l r vLR vRL =>
    .branch
      (l.reindexRankProfile (hDown (Sum.inl (Sum.inl ()))) (hUp (Sum.inl (Sum.inl ())))
        (fun e ↦ hUp (Sum.inr (Sum.inl e))) (fun e ↦ hDown (Sum.inr (Sum.inl e))))
      (r.reindexRankProfile (hDown (Sum.inl (Sum.inr ()))) (hUp (Sum.inl (Sum.inr ())))
        (fun e ↦ hUp (Sum.inr (Sum.inr e))) (fun e ↦ hDown (Sum.inr (Sum.inr e))))
      (vLR.submatrix (Fin.cast (hDown (Sum.inl (Sum.inl ()))).symm)
        (Fin.cast (hUp (Sum.inl (Sum.inr ()))).symm))
      (vRL.submatrix (Fin.cast (hDown (Sum.inl (Sum.inr ()))).symm)
        (Fin.cast (hUp (Sum.inl (Sum.inl ()))).symm))

private lemma HSSChildTree.tallQ_reindexRankProfile {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut₁ rOut₂ rIn₁ rIn₂ : ℕ} {ρUp₁ ρUp₂ ρDown₁ ρDown₂ : t.ChildEdge → ℕ}
      (hrOut : rOut₁ = rOut₂) (hrIn : rIn₁ = rIn₂)
      (hUp : ∀ e, ρUp₁ e = ρUp₂ e) (hDown : ∀ e, ρDown₁ e = ρDown₂ e)
      (c : HSSChildTree t m n rOut₁ rIn₁ ρUp₁ ρDown₁ R) (row : Σ a, m a) (col : Fin rOut₂),
      (c.reindexRankProfile hrOut hrIn hUp hDown).tallQ row col =
        c.tallQ row (col.cast hrOut.symm)
  | .leaf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .leaf _ _ _, ⟨(), _⟩, _ => rfl
  | .branch _ _, _, _, _, _, _, _, _, _, _, _, hrOut, hrIn, hUp, hDown,
      .branch l r wL wR _ _ _ _, ⟨a, row⟩, col => by
    rcases a with aL | aR
    · simp only [HSSChildTree.reindexRankProfile, HSSChildTree.tallQ_branch_inl,
        Matrix.mul_apply, Matrix.submatrix_apply, HSSChildTree.tallQ_reindexRankProfile]
      exact Equiv.sum_comp (finCongr (hDown (Sum.inl (Sum.inl ()))).symm)
        fun k ↦ l.tallQ ⟨aL, row⟩ k * wL k (col.cast hrOut.symm)
    · simp only [HSSChildTree.reindexRankProfile, HSSChildTree.tallQ_branch_inr,
        Matrix.mul_apply, Matrix.submatrix_apply, HSSChildTree.tallQ_reindexRankProfile]
      exact Equiv.sum_comp (finCongr (hDown (Sum.inl (Sum.inr ()))).symm)
        fun k ↦ r.tallQ ⟨aR, row⟩ k * wR k (col.cast hrOut.symm)

private lemma HSSChildTree.wideB_reindexRankProfile {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut₁ rOut₂ rIn₁ rIn₂ : ℕ} {ρUp₁ ρUp₂ ρDown₁ ρDown₂ : t.ChildEdge → ℕ}
      (hrOut : rOut₁ = rOut₂) (hrIn : rIn₁ = rIn₂)
      (hUp : ∀ e, ρUp₁ e = ρUp₂ e) (hDown : ∀ e, ρDown₁ e = ρDown₂ e)
      (c : HSSChildTree t m n rOut₁ rIn₁ ρUp₁ ρDown₁ R) (row : Fin rIn₂) (col : Σ b, n b),
      (c.reindexRankProfile hrOut hrIn hUp hDown).wideB row col =
        c.wideB (row.cast hrIn.symm) col
  | .leaf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .leaf _ _ _, _, ⟨(), _⟩ => rfl
  | .branch _ _, _, _, _, _, _, _, _, _, _, _, hrOut, hrIn, hUp, hDown,
      .branch l r _ _ uL uR _ _, row, ⟨b, col⟩ => by
    rcases b with bL | bR
    · simp only [HSSChildTree.reindexRankProfile, HSSChildTree.wideB_branch_inl,
        Matrix.mul_apply, Matrix.submatrix_apply, HSSChildTree.wideB_reindexRankProfile]
      exact Equiv.sum_comp (finCongr (hUp (Sum.inl (Sum.inl ()))).symm)
        fun k ↦ uL (row.cast hrIn.symm) k * l.wideB k ⟨bL, col⟩
    · simp only [HSSChildTree.reindexRankProfile, HSSChildTree.wideB_branch_inr,
        Matrix.mul_apply, Matrix.submatrix_apply, HSSChildTree.wideB_reindexRankProfile]
      exact Equiv.sum_comp (finCongr (hUp (Sum.inl (Sum.inr ()))).symm)
        fun k ↦ uR (row.cast hrIn.symm) k * r.wideB k ⟨bR, col⟩

private lemma HSSChildTree.toHSSGenerator_reindexRankProfile {R : Type*} :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {rOut₁ rOut₂ rIn₁ rIn₂ : ℕ} {ρUp₁ ρUp₂ ρDown₁ ρDown₂ : t.ChildEdge → ℕ}
      (hrOut : rOut₁ = rOut₂) (hrIn : rIn₁ = rIn₂)
      (hUp : ∀ e, ρUp₁ e = ρUp₂ e) (hDown : ∀ e, ρDown₁ e = ρDown₂ e)
      (c : HSSChildTree t m n rOut₁ rIn₁ ρUp₁ ρDown₁ R),
      (c.reindexRankProfile hrOut hrIn hUp hDown).toHSSGenerator =
        c.toHSSGenerator.reindexRankProfile hUp hDown
  | .leaf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .leaf _ _ _ => rfl
  | .branch _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .branch _ _ _ _ _ _ _ _ => rfl

/-- Reindexing an `HSSGenerator` along equalities of child-edge rank profiles preserves
`toMatrix`. -/
@[simp] theorem HSSGenerator.toMatrix_reindexRankProfile {R : Type*} [Semiring R] :
    ∀ {t : HSSBinTree} {m : t.Leaf → Type*} {n : t.Leaf → Type*}
      {ρUp₁ ρUp₂ ρDown₁ ρDown₂ : t.ChildEdge → ℕ}
      (hUp : ∀ e, ρUp₁ e = ρUp₂ e) (hDown : ∀ e, ρDown₁ e = ρDown₂ e)
      (H : HSSGenerator t m n ρUp₁ ρDown₁ R),
      (H.reindexRankProfile hUp hDown).toMatrix = H.toMatrix
  | .leaf, _, _, _, _, _, _, _, _, .leaf _ => rfl
  | .branch _ _, _, _, _, _, _, _, hUp, hDown, .branch l r vLR vRL => by
    ext ⟨a, row⟩ ⟨b, col⟩
    rcases a with aL | aR <;> rcases b with bL | bR
    · simp only [HSSGenerator.reindexRankProfile, HSSGenerator.toMatrix_branch_inl_inl,
        HSSChildTree.toHSSGenerator_reindexRankProfile]
      exact congrFun (congrFun (HSSGenerator.toMatrix_reindexRankProfile
        (fun e ↦ hUp (Sum.inr (Sum.inl e))) (fun e ↦ hDown (Sum.inr (Sum.inl e)))
        l.toHSSGenerator) ⟨aL, row⟩) ⟨bL, col⟩
    · simp only [HSSGenerator.reindexRankProfile, HSSGenerator.toMatrix_branch_inl_inr,
        Matrix.mul_apply, Matrix.submatrix_apply,
        HSSChildTree.tallQ_reindexRankProfile, HSSChildTree.wideB_reindexRankProfile]
      refine (Finset.sum_congr rfl fun c' _ ↦ congrArg (· * _) ?_).trans
        (Equiv.sum_comp (finCongr (hUp (Sum.inl (Sum.inr ()))).symm) fun c' ↦
          (∑ c, l.tallQ ⟨aL, row⟩ c * vLR c c') * r.wideB c' ⟨bR, col⟩)
      exact Equiv.sum_comp (finCongr (hDown (Sum.inl (Sum.inl ()))).symm) fun c ↦
        l.tallQ ⟨aL, row⟩ c * vLR c (c'.cast (hUp (Sum.inl (Sum.inr ()))).symm)
    · simp only [HSSGenerator.reindexRankProfile, HSSGenerator.toMatrix_branch_inr_inl,
        Matrix.mul_apply, Matrix.submatrix_apply,
        HSSChildTree.tallQ_reindexRankProfile, HSSChildTree.wideB_reindexRankProfile]
      refine (Finset.sum_congr rfl fun c' _ ↦ congrArg (· * _) ?_).trans
        (Equiv.sum_comp (finCongr (hUp (Sum.inl (Sum.inl ()))).symm) fun c' ↦
          (∑ c, r.tallQ ⟨aR, row⟩ c * vRL c c') * l.wideB c' ⟨bL, col⟩)
      exact Equiv.sum_comp (finCongr (hDown (Sum.inl (Sum.inr ()))).symm) fun c ↦
        r.tallQ ⟨aR, row⟩ c * vRL c (c'.cast (hUp (Sum.inl (Sum.inl ()))).symm)
    · simp only [HSSGenerator.reindexRankProfile, HSSGenerator.toMatrix_branch_inr_inr,
        HSSChildTree.toHSSGenerator_reindexRankProfile]
      exact congrFun (congrFun (HSSGenerator.toMatrix_reindexRankProfile
        (fun e ↦ hUp (Sum.inr (Sum.inr e))) (fun e ↦ hDown (Sum.inr (Sum.inr e)))
        r.toHSSGenerator) ⟨aR, row⟩) ⟨bR, col⟩

/-- Exact HSS–TSS rank-profile equivalence on binary cluster trees: `A` has an HSS
representation on `t` with rank profiles `(ρUp, ρDown)` if and only if its extension
`A.submatrix (t.sigmaLeafEquiv m).symm (t.sigmaLeafEquiv n).symm` has a TSS representation on
`t.graph` with empty internal nodes and dart rank profile `t.dartRankProfile ρUp ρDown`. -/
theorem isHSSWithRankProfile_iff_isTSSWithRankProfile {R : Type*} [Semiring R]
    (t : HSSBinTree) {m : t.Leaf → Type*} {n : t.Leaf → Type*}
    (A : Matrix (Σ a : t.Leaf, m a) (Σ b : t.Leaf, n b) R)
    (ρUp ρDown : t.ChildEdge → ℕ) :
    IsHSSWithRankProfile t A ρUp ρDown ↔
      IsTSSWithRankProfile t.graph t.isTree_graph
        (A.submatrix (t.sigmaLeafEquiv m).symm (t.sigmaLeafEquiv n).symm)
        (t.dartRankProfile ρUp ρDown) := by
  constructor
  · rintro ⟨H, rfl⟩
    refine ⟨H.toTSSGenerator, ?_⟩
    ext p q
    rw [Matrix.submatrix_apply, ← H.toTSSGenerator_toMatrix, Matrix.submatrix_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rintro ⟨S, hS⟩
    let H : HSSGenerator t m n (fun e ↦ t.dartRankProfile ρUp ρDown (t.upDart e))
        (fun e ↦ t.dartRankProfile ρUp ρDown (t.downDart e)) R := S.toHSSGenerator
    let H' : HSSGenerator t m n ρUp ρDown R :=
      H.reindexRankProfile (t.dartRankProfile_upDart ρUp ρDown)
        (t.dartRankProfile_downDart ρUp ρDown)
    refine ⟨H', ?_⟩
    rw [HSSGenerator.toMatrix_reindexRankProfile,
      TSSGenerator.toHSSGenerator_toMatrix S, hS]
    ext ⟨a, row⟩ ⟨b, col⟩
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma dartRankProfile_upDart_downDart : ∀ (t : HSSBinTree) (ρ : t.graph.Dart → ℕ)
    (d : t.graph.Dart),
    t.dartRankProfile (fun e ↦ ρ (t.upDart e)) (fun e ↦ ρ (t.downDart e)) d = ρ d
  | .leaf, _, d => absurd d.adj (HSSBinTree.adj_irrefl .leaf d.fst)
  | .branch tL tR, ρ, ⟨(u, v), hadj⟩ => by
    match u, v, hadj with
    | Sum.inl (), Sum.inr (Sum.inl vL), h =>
      have hv : vL = tL.root := h.symm
      subst hv; rfl
    | Sum.inl (), Sum.inr (Sum.inr vR), h =>
      have hv : vR = tR.root := h.symm
      subst hv; rfl
    | Sum.inr (Sum.inl uL), Sum.inl (), h =>
      have hu : uL = tL.root := h
      subst hu; rfl
    | Sum.inr (Sum.inr uR), Sum.inl (), h =>
      have hu : uR = tR.root := h
      subst hu; rfl
    | Sum.inr (Sum.inl uL), Sum.inr (Sum.inl vL), h =>
      exact dartRankProfile_upDart_downDart tL
        (fun dL ↦ ρ ⟨(Sum.inr (Sum.inl dL.fst), Sum.inr (Sum.inl dL.snd)), dL.adj⟩)
        ⟨(uL, vL), h⟩
    | Sum.inr (Sum.inr uR), Sum.inr (Sum.inr vR), h =>
      exact dartRankProfile_upDart_downDart tR
        (fun dR ↦ ρ ⟨(Sum.inr (Sum.inr dR.fst), Sum.inr (Sum.inr dR.snd)), dR.adj⟩)
        ⟨(uR, vR), h⟩

/-- Symmetric TSS-to-HSS formulation on binary cluster trees with empty internal nodes: any TSS
matrix `T` on `t.graph` with rank profile `ρ` restricts to an HSS matrix on `t` with upward and
downward rank profiles `fun e ↦ ρ (t.upDart e)` and `fun e ↦ ρ (t.downDart e)`. -/
theorem isTSSWithRankProfile_extDim_iff_isHSSWithRankProfile {R : Type*} [Semiring R]
    (t : HSSBinTree) {m : t.Leaf → Type*} {n : t.Leaf → Type*}
    (T : Matrix (Σ v : t.Node, t.extDim m v) (Σ v : t.Node, t.extDim n v) R)
    (ρ : t.graph.Dart → ℕ) :
    IsTSSWithRankProfile t.graph t.isTree_graph T ρ ↔
      IsHSSWithRankProfile t (T.submatrix (t.sigmaLeafEquiv m) (t.sigmaLeafEquiv n))
        (fun e ↦ ρ (t.upDart e)) (fun e ↦ ρ (t.downDart e)) := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S.toHSSGenerator, TSSGenerator.toHSSGenerator_toMatrix S⟩
  · rintro ⟨H, hH⟩
    refine ⟨H.toTSSGenerator.reindexState
      (fun d ↦ finCongr (dartRankProfile_upDart_downDart t ρ d)), ?_⟩
    rw [TSSGenerator.toMatrix_reindexState]
    ext p q
    have hEntry := congrFun (congrFun hH ((t.sigmaLeafEquiv m).symm p))
      ((t.sigmaLeafEquiv n).symm q)
    rw [← H.toTSSGenerator_toMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hEntry
    exact hEntry

/-- Fintype instance on extended node dimensions `t.extDim n v` when leaf dimensions `n a` are
finite. -/
instance instFintypeExtDim : ∀ (t : HSSBinTree) (n : t.Leaf → Type*) [∀ b, Fintype (n b)]
    (v : t.Node), Fintype (t.extDim n v)
  | .leaf, _, hn, () => hn ()
  | .branch _ _, _, _, Sum.inl () => inferInstanceAs (Fintype PEmpty)
  | .branch tL _, n, hn, Sum.inr (Sum.inl u) =>
    @instFintypeExtDim tL (fun a ↦ n (Sum.inl a)) (fun a ↦ hn (Sum.inl a)) u
  | .branch _ tR, n, hn, Sum.inr (Sum.inr v') =>
    @instFintypeExtDim tR (fun b ↦ n (Sum.inr b)) (fun b ↦ hn (Sum.inr b)) v'

private lemma dartRankProfile_le_of_le : ∀ (t : HSSBinTree) (ρUp ρDown : t.ChildEdge → ℕ)
    {c : ℝ}, (∀ e : t.ChildEdge, (ρUp e : ℝ) ≤ c) → (∀ e : t.ChildEdge, (ρDown e : ℝ) ≤ c) →
    ∀ d : t.graph.Dart, (t.dartRankProfile ρUp ρDown d : ℝ) ≤ c
  | .leaf, _, _, _, _, _, d => absurd d.adj (HSSBinTree.adj_irrefl .leaf d.fst)
  | .branch tL tR, ρUp, ρDown, c, hUp, hDown, ⟨(u, v), hadj⟩ => by
    match u, v, hadj with
    | Sum.inl (), Sum.inr (Sum.inl _), _ => exact hDown (Sum.inl (Sum.inl ()))
    | Sum.inl (), Sum.inr (Sum.inr _), _ => exact hDown (Sum.inl (Sum.inr ()))
    | Sum.inr (Sum.inl _), Sum.inl (), _ => exact hUp (Sum.inl (Sum.inl ()))
    | Sum.inr (Sum.inr _), Sum.inl (), _ => exact hUp (Sum.inl (Sum.inr ()))
    | Sum.inr (Sum.inl uL), Sum.inr (Sum.inl vL), h =>
      exact dartRankProfile_le_of_le tL (fun e ↦ ρUp (Sum.inr (Sum.inl e)))
        (fun e ↦ ρDown (Sum.inr (Sum.inl e))) (fun e ↦ hUp (Sum.inr (Sum.inl e)))
        (fun e ↦ hDown (Sum.inr (Sum.inl e))) ⟨(uL, vL), h⟩
    | Sum.inr (Sum.inr uR), Sum.inr (Sum.inr vR), h =>
      exact dartRankProfile_le_of_le tR (fun e ↦ ρUp (Sum.inr (Sum.inr e)))
        (fun e ↦ ρDown (Sum.inr (Sum.inr e))) (fun e ↦ hUp (Sum.inr (Sum.inr e)))
        (fun e ↦ hDown (Sum.inr (Sum.inr e))) ⟨(uR, vR), h⟩

/-- Any HSS matrix on `t : HSSBinTree` whose upward and downward rank profiles are bounded by
`c : ℝ` satisfies `HasGIRS t.graph` on its `t.sigmaLeafEquiv`-extended matrix with constant `c`. -/
theorem IsHSSWithRankProfile.hasGIRS_of_le {F : Type*} [Field F]
    {t : HSSBinTree} [DecidableEq t.Node] {m : t.Leaf → Type*} {n : t.Leaf → Type*}
    [∀ b, Fintype (n b)]
    {A : Matrix (Σ a : t.Leaf, m a) (Σ b : t.Leaf, n b) F}
    {ρUp ρDown : t.ChildEdge → ℕ} {c : ℝ}
    (hA : IsHSSWithRankProfile t A ρUp ρDown)
    (hUp : ∀ e : t.ChildEdge, (ρUp e : ℝ) ≤ c)
    (hDown : ∀ e : t.ChildEdge, (ρDown e : ℝ) ≤ c) :
    HasGIRS t.graph (A.submatrix (t.sigmaLeafEquiv m).symm (t.sigmaLeafEquiv n).symm) c :=
  ((isHSSWithRankProfile_iff_isTSSWithRankProfile t A ρUp ρDown).mp hA).hasGIRS_of_le
    (dartRankProfile_le_of_le t ρUp ρDown hUp hDown)

section Witnesses

/-- Concrete 5-node binary cluster tree (3 leaves, 2 internal branch nodes) corresponding to
the 3-block HSS example in `\label{eq:HSSexample}`. -/
def hssFiveNodeTree : HSSBinTree :=
  .branch (.branch .leaf .leaf) .leaf

/-- Zero rank profile on `hssFiveNodeTree.ChildEdge`. -/
def hssFiveNodeZeroProfile : hssFiveNodeTree.ChildEdge → ℕ := fun _ ↦ 0

/-- Uniform rank-1 profile on `hssFiveNodeTree.ChildEdge`. -/
def hssFiveNodeOneProfile : hssFiveNodeTree.ChildEdge → ℕ := fun _ ↦ 1

/-- Explicit `[Nontrivial]` `HSSGenerator` over `ℚ` on `hssFiveNodeTree` with `Fin 2` leaf
blocks and rank-1 child edges. -/
def hssFiveNodeWitnessGen :
    HSSGenerator hssFiveNodeTree (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
      hssFiveNodeOneProfile hssFiveNodeOneProfile ℚ :=
  let ones : ∀ {r s : ℕ}, Matrix (Fin r) (Fin s) ℚ := fun {_ _} ↦ of fun _ _ ↦ 1
  let leaf0 : HSSChildTree .leaf (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
      (hssFiveNodeOneProfile (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))
      (hssFiveNodeOneProfile (Sum.inr (Sum.inl (Sum.inl (Sum.inl ())))))
      (fun e ↦ hssFiveNodeOneProfile (Sum.inr (Sum.inl (Sum.inr (Sum.inl e)))))
      (fun e ↦ hssFiveNodeOneProfile (Sum.inr (Sum.inl (Sum.inr (Sum.inl e))))) ℚ :=
    .leaf 1 (of fun r _ ↦ if r = 0 then 1 else 0) (of fun _ c ↦ if c = 0 then 1 else 0)
  let leaf1 : HSSChildTree .leaf (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
      (hssFiveNodeOneProfile (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))
      (hssFiveNodeOneProfile (Sum.inr (Sum.inl (Sum.inl (Sum.inr ())))))
      (fun e ↦ hssFiveNodeOneProfile (Sum.inr (Sum.inl (Sum.inr (Sum.inr e)))))
      (fun e ↦ hssFiveNodeOneProfile (Sum.inr (Sum.inl (Sum.inr (Sum.inr e))))) ℚ :=
    .leaf 1 (of fun r _ ↦ if r = 0 then 1 else 0) (of fun _ c ↦ if c = 0 then 1 else 0)
  let leaf2 : HSSChildTree .leaf (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
      (hssFiveNodeOneProfile (Sum.inl (Sum.inr ())))
      (hssFiveNodeOneProfile (Sum.inl (Sum.inr ())))
      (fun e ↦ hssFiveNodeOneProfile (Sum.inr (Sum.inr e)))
      (fun e ↦ hssFiveNodeOneProfile (Sum.inr (Sum.inr e))) ℚ :=
    .leaf 1 (of fun r _ ↦ if r = 0 then 1 else 0) (of fun _ c ↦ if c = 0 then 1 else 0)
  let leftBranch : HSSChildTree (.branch .leaf .leaf) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
      (hssFiveNodeOneProfile (Sum.inl (Sum.inl ())))
      (hssFiveNodeOneProfile (Sum.inl (Sum.inl ())))
      (fun e ↦ hssFiveNodeOneProfile (Sum.inr (Sum.inl e)))
      (fun e ↦ hssFiveNodeOneProfile (Sum.inr (Sum.inl e))) ℚ :=
    .branch leaf0 leaf1 ones ones ones ones ones ones
  .branch leftBranch leaf2 ones ones

/-- Realized `6 × 6` rational HSS matrix on `hssFiveNodeTree` with `Fin 2` leaf blocks. -/
def hssFiveNodeWitness :
    Matrix (Σ _ : hssFiveNodeTree.Leaf, Fin 2) (Σ _ : hssFiveNodeTree.Leaf, Fin 2) ℚ :=
  hssFiveNodeWitnessGen.toMatrix

theorem hssFiveNodeWitness_def :
    hssFiveNodeWitness = hssFiveNodeWitnessGen.toMatrix := rfl

private lemma hssFiveNodeWitness_entry_eq_one :
    hssFiveNodeWitness ⟨Sum.inl (Sum.inl ()), 0⟩ ⟨Sum.inr (), 0⟩ = 1 := by
  let z : Fin 1 := ⟨0, by decide⟩
  have hsub : ∀ {f : Fin 1 → ℚ}, (∑ i : Fin 1, f i) = f z := fun {f} ↦
    Fintype.sum_eq_single z fun c hc ↦ absurd (Fin.ext (by omega : c.1 = 0)) hc
  have h1 : hssFiveNodeWitness ⟨Sum.inl (Sum.inl ()), 0⟩ ⟨Sum.inr (), 0⟩ =
      ∑ c : Fin 1, (∑ c' : Fin 1, (∑ k : Fin 1,
        (if (0 : Fin 2) = 0 then (1 : ℚ) else 0) * 1) * 1) *
        (if (0 : Fin 2) = 0 then (1 : ℚ) else 0) := rfl
  rw [h1, hsub, hsub, hsub]
  norm_num

/-- The 5-node witness `hssFiveNodeWitness` is nonzero, satisfies `IsHSSWithRankProfile` with
rank-1 profile, and fails `IsHSSWithRankProfile` with rank-0 profile. -/
theorem hssFiveNodeWitness_spec :
    hssFiveNodeWitness ≠ 0 ∧
      IsHSSWithRankProfile hssFiveNodeTree hssFiveNodeWitness
        hssFiveNodeOneProfile hssFiveNodeOneProfile ∧
      ¬ IsHSSWithRankProfile hssFiveNodeTree hssFiveNodeWitness
        hssFiveNodeZeroProfile hssFiveNodeZeroProfile := by
  have hne : hssFiveNodeWitness ≠ 0 := by
    intro h0
    have h00 : hssFiveNodeWitness ⟨Sum.inl (Sum.inl ()), 0⟩ ⟨Sum.inr (), 0⟩ = 0 := by
      rw [h0]; rfl
    linarith [hssFiveNodeWitness_entry_eq_one]
  have hpos : IsHSSWithRankProfile hssFiveNodeTree hssFiveNodeWitness
      hssFiveNodeOneProfile hssFiveNodeOneProfile :=
    ⟨hssFiveNodeWitnessGen, rfl⟩
  have hneg : ¬ IsHSSWithRankProfile hssFiveNodeTree hssFiveNodeWitness
      hssFiveNodeZeroProfile hssFiveNodeZeroProfile := by
    rintro ⟨H0, hH0⟩
    have h00 : hssFiveNodeWitness ⟨Sum.inl (Sum.inl ()), 0⟩ ⟨Sum.inr (), 0⟩ = 0 := by
      rw [← hH0]
      cases H0 with
      | branch l0 r0 vLR0 vRL0 =>
        change (l0.tallQ * vLR0 * r0.wideB) ⟨Sum.inl (), 0⟩ ⟨(), 0⟩ = 0
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        exact absurd c.2 (by simp [hssFiveNodeZeroProfile])
    linarith [hssFiveNodeWitness_entry_eq_one]
  exact ⟨hne, hpos, hneg⟩

/-- Positive `[Nontrivial]` witness over `ℚ` on the 5-node binary cluster tree
`hssFiveNodeTree`: existence of a nonzero HSS matrix with rank-1 profile satisfying `HasGIRS`. -/
theorem exists_isHSSWithRankProfile_fiveNode :
    ∃ A : Matrix (Σ _ : hssFiveNodeTree.Leaf, Fin 2)
        (Σ _ : hssFiveNodeTree.Leaf, Fin 2) ℚ,
      A ≠ 0 ∧
        IsHSSWithRankProfile hssFiveNodeTree A hssFiveNodeOneProfile hssFiveNodeOneProfile ∧
        HasGIRS hssFiveNodeTree.graph
          (A.submatrix (hssFiveNodeTree.sigmaLeafEquiv (fun _ ↦ Fin 2)).symm
            (hssFiveNodeTree.sigmaLeafEquiv (fun _ ↦ Fin 2)).symm) 1 := by
  refine ⟨hssFiveNodeWitness, hssFiveNodeWitness_spec.1, hssFiveNodeWitness_spec.2.1, ?_⟩
  exact hssFiveNodeWitness_spec.2.1.hasGIRS_of_le (c := 1)
    (fun _ ↦ by norm_num [hssFiveNodeOneProfile])
    (fun _ ↦ by norm_num [hssFiveNodeOneProfile])

/-- Negative `[Nontrivial]` witness over `ℚ` on `hssFiveNodeTree`: existence of a matrix that
does not admit an HSS representation with rank-0 profile. -/
theorem exists_not_isHSSWithRankProfile_fiveNode :
    ∃ A : Matrix (Σ _ : hssFiveNodeTree.Leaf, Fin 2)
        (Σ _ : hssFiveNodeTree.Leaf, Fin 2) ℚ,
      ¬ IsHSSWithRankProfile hssFiveNodeTree A
        hssFiveNodeZeroProfile hssFiveNodeZeroProfile :=
  ⟨hssFiveNodeWitness, hssFiveNodeWitness_spec.2.2⟩

end Witnesses

end HSSRankProfile

end Papers.arxiv_2402_13381
