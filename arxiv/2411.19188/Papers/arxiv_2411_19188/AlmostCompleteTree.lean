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

public import Papers.arxiv_2411_19188.BinaryPowerTree

/-!
# Almost-Complete Proper Binary Trees (`F(ℓ)`) and Equality of Security

Almost-complete proper binary trees $F(\ell)$ (Székely–Wang "good trees") and the constructive
rank-sum algorithm proving $R(F(\ell)) = R(T_{\mathbf{L}})$ for Alochukwu et al.,
*Characterization of Trees with Maximum Security* (`arXiv:2411.19188`, DMTCS vol. 28:2, 2026),
under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2411_19188.perfectLeafAt`, `Papers.arxiv_2411_19188.perfectLeafAtEquiv`
- `Papers.arxiv_2411_19188.AlmostCompleteVertex`,
  `Papers.arxiv_2411_19188.almostCompleteRoot`,
  `Papers.arxiv_2411_19188.almostCompleteBinaryTree`
- `Papers.arxiv_2411_19188.almostCompletePowTwoIso`,
  `Papers.arxiv_2411_19188.almostCompleteGraftLeftIso`,
  `Papers.arxiv_2411_19188.almostCompleteGraftRightIso`
- `Papers.arxiv_2411_19188.isProperBinaryTree_almostCompleteBinaryTree`,
  `Papers.arxiv_2411_19188.numRootedLeaves_almostCompleteBinaryTree`,
  `Papers.arxiv_2411_19188.protectionNumber_almostCompleteBinaryTree_root`
- `Papers.arxiv_2411_19188.security_almostCompleteBinaryTree_step`,
  `Papers.arxiv_2411_19188.security_almostCompleteBinaryTree_eq_binaryPowerTree`,
  `Papers.arxiv_2411_19188.security_almostCompleteBinaryTree`

## Source correspondence & errata
Section 3 (`sec:almost-complete`, Definition of $F(\ell)$, Algorithm for constructing $F(\ell)$,
and Proposition on $R(F(\ell)) = R(T_{\mathbf{L}})$). Errata: None.
-/

public section
namespace Papers.arxiv_2411_19188
open SimpleGraph

/-! ### 1. Left-to-Right Leaf Enumeration on `perfectBinaryTree` -/
/-- Left-to-right enumeration `z₀, ..., z_{2^h - 1}` of the leaves of `perfectBinaryTree h`. -/
def perfectLeafAt : (h : ℕ) → Fin (2 ^ h) → PerfectBinaryTreeVertex h
  | 0, _ => .root
  | h + 1, i =>
    if hi : i.val < 2 ^ h then .left (perfectLeafAt h ⟨i.val, hi⟩)
    else .right (perfectLeafAt h
      ⟨i.val - 2 ^ h, by have := i.isLt.trans_eq (pow_succ' 2 h); omega⟩)
@[simp] theorem perfectLeafAt_zero (i : Fin (2 ^ 0)) : perfectLeafAt 0 i = .root := by rfl
theorem perfectLeafAt_succ (h : ℕ) (i : Fin (2 ^ (h + 1))) :
    perfectLeafAt (h + 1) i =
      if hi : i.val < 2 ^ h then .left (perfectLeafAt h ⟨i.val, hi⟩)
      else .right (perfectLeafAt h
        ⟨i.val - 2 ^ h, by have := i.isLt.trans_eq (pow_succ' 2 h); omega⟩) := by rfl
/-- Left-half indices `i < 2 ^ h` land in the `.left` subtree of `perfectBinaryTree (h + 1)`. -/
theorem perfectLeafAt_succ_of_lt {h : ℕ} {i : Fin (2 ^ (h + 1))} (hi : i.val < 2 ^ h) :
    perfectLeafAt (h + 1) i = .left (perfectLeafAt h ⟨i.val, hi⟩) := by
  rw [perfectLeafAt_succ]; simp [hi]
/-- Right-half indices `2 ^ h ≤ i` land in the `.right` subtree of `perfectBinaryTree (h + 1)`. -/
theorem perfectLeafAt_succ_of_ge {h : ℕ} {i : Fin (2 ^ (h + 1))} (hi : 2 ^ h ≤ i.val) :
    perfectLeafAt (h + 1) i = .right (perfectLeafAt h
      ⟨i.val - 2 ^ h, by have := i.isLt.trans_eq (pow_succ' 2 h); omega⟩) := by
  rw [perfectLeafAt_succ]; simp [Nat.not_lt.mpr hi]
/-- Every enumerated leaf `perfectLeafAt h i` lies at depth `h`. -/
@[simp] theorem depth_perfectLeafAt (h : ℕ) (i : Fin (2 ^ h)) :
    (perfectLeafAt h i).depth = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    by_cases hi : i.val < 2 ^ h
    · rw [perfectLeafAt_succ_of_lt hi, PerfectBinaryTreeVertex.depth_left, ih]
    · rw [perfectLeafAt_succ_of_ge (Nat.not_lt.mp hi), PerfectBinaryTreeVertex.depth_right, ih]
/-- Every `perfectLeafAt h i` is a rooted leaf of `perfectBinaryTree h` rooted at `.root`. -/
theorem isRootedLeaf_perfectLeafAt (h : ℕ) (i : Fin (2 ^ h)) :
    IsRootedLeaf (isTree_perfectBinaryTree h) .root (perfectLeafAt h i) :=
  isRootedLeaf_perfectBinaryTree_iff.mpr (depth_perfectLeafAt h i)
/-- Index `0` of `perfectLeafAt h` is `PerfectBinaryTreeVertex.leftmostLeaf h`. -/
@[simp] theorem perfectLeafAt_zero_index (h : ℕ) :
    perfectLeafAt h 0 = PerfectBinaryTreeVertex.leftmostLeaf h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [perfectLeafAt_succ_of_lt (by simp)]
    simpa using congrArg PerfectBinaryTreeVertex.left ih
/-- Left-to-right leaf enumeration `perfectLeafAt h` is injective. -/
theorem injective_perfectLeafAt (h : ℕ) : Function.Injective (perfectLeafAt h) := by
  induction h with
  | zero => exact fun i j _ ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega)
  | succ h ih =>
    intro i j hij; by_cases hi : i.val < 2 ^ h <;> by_cases hj : j.val < 2 ^ h
    · rw [perfectLeafAt_succ_of_lt hi, perfectLeafAt_succ_of_lt hj] at hij
      exact Fin.ext (Fin.mk.inj (ih (PerfectBinaryTreeVertex.left.inj hij)))
    · rw [perfectLeafAt_succ_of_lt hi, perfectLeafAt_succ_of_ge (Nat.not_lt.mp hj)] at hij
      nomatch hij
    · rw [perfectLeafAt_succ_of_ge (Nat.not_lt.mp hi), perfectLeafAt_succ_of_lt hj] at hij
      nomatch hij
    · rw [perfectLeafAt_succ_of_ge (Nat.not_lt.mp hi),
        perfectLeafAt_succ_of_ge (Nat.not_lt.mp hj)] at hij
      have := Fin.mk.inj (ih (PerfectBinaryTreeVertex.right.inj hij)); exact Fin.ext (by omega)
/-- Every depth-`h` vertex in `PerfectBinaryTreeVertex h` lies in the range of `perfectLeafAt`. -/
theorem exists_perfectLeafAt_of_depth_eq {h : ℕ} {v : PerfectBinaryTreeVertex h}
    (hv : v.depth = h) : ∃ i : Fin (2 ^ h), perfectLeafAt h i = v := by
  induction h with
  | zero => cases v; exact ⟨⟨0, Nat.one_pos⟩, rfl⟩
  | succ h ih =>
    cases v with
    | root => simp at hv
    | left u =>
      obtain ⟨j, rfl⟩ := ih (by simpa using hv)
      exact ⟨⟨j.val, by have := j.isLt; rw [pow_succ']; omega⟩, perfectLeafAt_succ_of_lt j.isLt⟩
    | right u =>
      obtain ⟨j, rfl⟩ := ih (by simpa using hv)
      refine ⟨⟨2 ^ h + j.val, by have := j.isLt; rw [pow_succ']; omega⟩,
        (perfectLeafAt_succ_of_ge (Nat.le_add_right _ _)).trans ?_⟩
      exact congrArg (fun idx ↦ PerfectBinaryTreeVertex.right (perfectLeafAt h idx))
        (Fin.ext (Nat.add_sub_cancel_left (2 ^ h) j.val))
/-- The range of `perfectLeafAt h` equals `{v : PerfectBinaryTreeVertex h | v.depth = h}`. -/
theorem range_perfectLeafAt (h : ℕ) :
    Set.range (perfectLeafAt h) = {v : PerfectBinaryTreeVertex h | v.depth = h} :=
  Set.ext fun _ ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ depth_perfectLeafAt h i, exists_perfectLeafAt_of_depth_eq⟩
/-- Canonical bijection from `Fin (2 ^ h)` to `rootedLeaves (isTree_perfectBinaryTree h) .root`
via `perfectLeafAt h`. -/
noncomputable def perfectLeafAtEquiv (h : ℕ) :
    Fin (2 ^ h) ≃ rootedLeaves (isTree_perfectBinaryTree h) .root :=
  Equiv.ofBijective
    (fun i ↦ ⟨perfectLeafAt h i, (mem_rootedLeaves_iff _).mpr (isRootedLeaf_perfectLeafAt h i)⟩)
    ⟨fun _ _ hEq ↦ injective_perfectLeafAt h (Subtype.ext_iff.mp hEq), fun ⟨_, hv⟩ ↦
      let ⟨i, hi⟩ := exists_perfectLeafAt_of_depth_eq
        (isRootedLeaf_perfectBinaryTree_iff.mp ((mem_rootedLeaves_iff _).mp hv))
      ⟨i, Subtype.ext hi⟩⟩
@[simp] theorem coe_perfectLeafAtEquiv (h : ℕ) (i : Fin (2 ^ h)) :
    (perfectLeafAtEquiv h i : PerfectBinaryTreeVertex h) = perfectLeafAt h i := by rfl

/-! ### 2. Almost-Complete Proper Binary Tree `F(ℓ)` (`almostCompleteBinaryTree`) -/
/-- Vertices of the almost-complete proper binary tree `F(ℓ)` (`almostCompleteBinaryTree ℓ`):
base vertices from `perfectBinaryTree (Nat.log 2 ℓ)` together with two new leaf children attached
to each of the leftmost `ℓ - 2 ^ Nat.log 2 ℓ` leaves of the base tree. -/
inductive AlmostCompleteVertex (ℓ : ℕ) : Type
  | base (u : PerfectBinaryTreeVertex (Nat.log 2 ℓ))
  | newLeaf (i : Fin (ℓ - 2 ^ Nat.log 2 ℓ)) (side : Bool)
  deriving DecidableEq
/-- Canonical sum-product decomposition of `AlmostCompleteVertex ℓ`. -/
def almostCompleteVertexEquiv (ℓ : ℕ) : AlmostCompleteVertex ℓ ≃
    PerfectBinaryTreeVertex (Nat.log 2 ℓ) ⊕ (Fin (ℓ - 2 ^ Nat.log 2 ℓ) × Bool) where
  toFun | .base u => .inl u | .newLeaf i side => .inr (i, side)
  invFun | .inl u => .base u | .inr (i, side) => .newLeaf i side
  left_inv | .base _ | .newLeaf _ _ => rfl
  right_inv | .inl _ | .inr (_, _) => rfl
/-- Finiteness of `AlmostCompleteVertex ℓ`. -/
instance instFintypeAlmostCompleteVertex (ℓ : ℕ) : Fintype (AlmostCompleteVertex ℓ) :=
  Fintype.ofEquiv _ (almostCompleteVertexEquiv ℓ).symm
/-- Designated root `.base .root` of `almostCompleteBinaryTree ℓ`. -/
def almostCompleteRoot (ℓ : ℕ) : AlmostCompleteVertex ℓ := .base .root
theorem almostCompleteRoot_def (ℓ : ℕ) : almostCompleteRoot ℓ = .base .root := by rfl
/-- For every `ℓ : ℕ`, the excess `ℓ - 2 ^ Nat.log 2 ℓ` is less than `2 ^ Nat.log 2 ℓ`. -/
theorem sub_two_pow_log_lt (ℓ : ℕ) : ℓ - 2 ^ Nat.log 2 ℓ < 2 ^ Nat.log 2 ℓ := by
  have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two ℓ; rw [pow_succ'] at hlt; omega
/-- The almost-complete proper binary tree `F(ℓ)` on `AlmostCompleteVertex ℓ`. -/
def almostCompleteBinaryTree (ℓ : ℕ) : SimpleGraph (AlmostCompleteVertex ℓ) where
  Adj
    | .base u, .base v => (perfectBinaryTree (Nat.log 2 ℓ)).Adj u v
    | .base u, .newLeaf i _ | .newLeaf i _, .base u =>
      ∃ hlt : i.val < 2 ^ Nat.log 2 ℓ, u = perfectLeafAt (Nat.log 2 ℓ) ⟨i.val, hlt⟩
    | .newLeaf _ _, .newLeaf _ _ => False
  symm := ⟨fun a b ha ↦ by
    rcases a with _ | ⟨_, _⟩ <;> rcases b with _ | ⟨_, _⟩; exacts [ha.symm, ha, ha, ha]⟩
  loopless := ⟨fun a ha ↦ by
    rcases a with u | ⟨_, _⟩; exacts [(perfectBinaryTree (Nat.log 2 ℓ)).loopless.irrefl u ha, ha]⟩
theorem almostCompleteBinaryTree_def (ℓ : ℕ) (a b : AlmostCompleteVertex ℓ) :
    (almostCompleteBinaryTree ℓ).Adj a b ↔ match a, b with
      | .base u, .base v => (perfectBinaryTree (Nat.log 2 ℓ)).Adj u v
      | .base u, .newLeaf i _ | .newLeaf i _, .base u =>
        ∃ hlt : i.val < 2 ^ Nat.log 2 ℓ, u = perfectLeafAt (Nat.log 2 ℓ) ⟨i.val, hlt⟩
      | .newLeaf _ _, .newLeaf _ _ => False := Iff.rfl
@[simp, grind =] theorem almostCompleteBinaryTree_adj_base_base {ℓ : ℕ}
    (u v : PerfectBinaryTreeVertex (Nat.log 2 ℓ)) :
    (almostCompleteBinaryTree ℓ).Adj (.base u) (.base v) ↔
      (perfectBinaryTree (Nat.log 2 ℓ)).Adj u v := Iff.rfl
@[simp, grind =] theorem almostCompleteBinaryTree_adj_base_newLeaf {ℓ : ℕ}
    (u : PerfectBinaryTreeVertex (Nat.log 2 ℓ)) (i : Fin (ℓ - 2 ^ Nat.log 2 ℓ)) (side : Bool) :
    (almostCompleteBinaryTree ℓ).Adj (.base u) (.newLeaf i side) ↔
      u = perfectLeafAt (Nat.log 2 ℓ) ⟨i.val, lt_trans i.isLt (sub_two_pow_log_lt ℓ)⟩ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨lt_trans i.isLt (sub_two_pow_log_lt ℓ), h⟩⟩
@[simp, grind =] theorem almostCompleteBinaryTree_adj_newLeaf_base {ℓ : ℕ}
    (i : Fin (ℓ - 2 ^ Nat.log 2 ℓ)) (side : Bool) (u : PerfectBinaryTreeVertex (Nat.log 2 ℓ)) :
    (almostCompleteBinaryTree ℓ).Adj (.newLeaf i side) (.base u) ↔
      u = perfectLeafAt (Nat.log 2 ℓ) ⟨i.val, lt_trans i.isLt (sub_two_pow_log_lt ℓ)⟩ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨lt_trans i.isLt (sub_two_pow_log_lt ℓ), h⟩⟩
@[simp] theorem not_almostCompleteBinaryTree_adj_newLeaf_newLeaf {ℓ : ℕ}
    (i j : Fin (ℓ - 2 ^ Nat.log 2 ℓ)) (s₁ s₂ : Bool) :
    ¬(almostCompleteBinaryTree ℓ).Adj (.newLeaf i s₁) (.newLeaf j s₂) := id
/-- Decidability of adjacency in `almostCompleteBinaryTree ℓ`. -/
instance instDecidableRelAlmostCompleteBinaryTreeAdj (ℓ : ℕ) :
    DecidableRel (almostCompleteBinaryTree ℓ).Adj := fun a b ↦ by
  rcases a with u | ⟨i, s₁⟩ <;> rcases b with v | ⟨j, s₂⟩
  · rw [almostCompleteBinaryTree_adj_base_base]; infer_instance
  · rw [almostCompleteBinaryTree_adj_base_newLeaf]; infer_instance
  · rw [almostCompleteBinaryTree_adj_newLeaf_base]; infer_instance
  · exact isFalse (not_almostCompleteBinaryTree_adj_newLeaf_newLeaf i j s₁ s₂)

/-! ### 3. Parameterized Model and Recursive `graftRoot` Decompositions -/
private abbrev ActGenV (h k : ℕ) : Type := PerfectBinaryTreeVertex h ⊕ (Fin k × Bool)
private def actGen (h k : ℕ) : SimpleGraph (ActGenV h k) where
  Adj
    | .inl u, .inl v => (perfectBinaryTree h).Adj u v
    | .inl u, .inr (i, _) | .inr (i, _), .inl u =>
      ∃ hlt : i.val < 2 ^ h, u = perfectLeafAt h ⟨i.val, hlt⟩
    | .inr _, .inr _ => False
  symm := ⟨fun a b ha ↦ by
    rcases a with _ | ⟨_, _⟩ <;> rcases b with _ | ⟨_, _⟩; exacts [ha.symm, ha, ha, ha]⟩
  loopless := ⟨fun a ha ↦ by
    rcases a with u | ⟨_, _⟩; exacts [(perfectBinaryTree h).loopless.irrefl u ha, ha]⟩
@[simp] private theorem actGen_adj_inl_inl {h k : ℕ} (u v : PerfectBinaryTreeVertex h) :
    (actGen h k).Adj (.inl u) (.inl v) ↔ (perfectBinaryTree h).Adj u v := Iff.rfl
@[simp] private theorem actGen_adj_inl_inr {h k : ℕ} (u : PerfectBinaryTreeVertex h)
    (i : Fin k) (s : Bool) : (actGen h k).Adj (.inl u) (.inr (i, s)) ↔
      ∃ hlt : i.val < 2 ^ h, u = perfectLeafAt h ⟨i.val, hlt⟩ := Iff.rfl
@[simp] private theorem actGen_adj_inr_inl {h k : ℕ} (i : Fin k) (s : Bool)
    (u : PerfectBinaryTreeVertex h) : (actGen h k).Adj (.inr (i, s)) (.inl u) ↔
      ∃ hlt : i.val < 2 ^ h, u = perfectLeafAt h ⟨i.val, hlt⟩ := Iff.rfl
@[simp] private theorem not_actGen_adj_inr_inr {h k : ℕ} (p q : Fin k × Bool) :
    ¬(actGen h k).Adj (.inr p) (.inr q) := id
private theorem exists_perfectLeafAt_iff {h x : ℕ} (hx : x < 2 ^ h)
    (u : PerfectBinaryTreeVertex h) :
    (∃ hlt : x < 2 ^ h, u = perfectLeafAt h ⟨x, hlt⟩) ↔ u = perfectLeafAt h ⟨x, hx⟩ :=
  ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hx, hu⟩⟩
private def almostCompleteIsoActGen (ℓ : ℕ) :
    almostCompleteBinaryTree ℓ ≃g actGen (Nat.log 2 ℓ) (ℓ - 2 ^ Nat.log 2 ℓ) where
  toEquiv := almostCompleteVertexEquiv ℓ
  map_rel_iff' {a b} := by rcases a with _ | ⟨_, _⟩ <;> rcases b with _ | ⟨_, _⟩ <;> rfl
@[simp] private theorem almostCompleteIsoActGen_root (ℓ : ℕ) :
    almostCompleteIsoActGen ℓ (almostCompleteRoot ℓ) = .inl .root := by rfl
private def actGenCongr {h₁ h₂ k₁ k₂ : ℕ} (hh : h₁ = h₂) (hk : k₁ = k₂) :
    actGen h₁ k₁ ≃g actGen h₂ k₂ := by subst hh; subst hk; exact RelIso.refl _
@[simp] private theorem actGenCongr_root {h₁ h₂ k₁ k₂ : ℕ} (hh : h₁ = h₂) (hk : k₁ = k₂) :
    actGenCongr hh hk (.inl .root) = .inl .root := by subst hh; subst hk; rfl
private def graftRootCongr {A₁ A₂ B₁ B₂ : Type*} {G₁ : SimpleGraph A₁} {G₂ : SimpleGraph A₂}
    {H₁ : SimpleGraph B₁} {H₂ : SimpleGraph B₂} {r₁ : A₁} {r₂ : A₂} {s₁ : B₁} {s₂ : B₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) (hr₁ : e₁ r₁ = s₁) (hr₂ : e₂ r₂ = s₂) :
    graftRoot G₁ G₂ r₁ r₂ ≃g graftRoot H₁ H₂ s₁ s₂ where
  toEquiv := Equiv.optionCongr (Equiv.sumCongr e₁.toEquiv e₂.toEquiv)
  map_rel_iff' {a b} := by
    subst hr₁; subst hr₂; rcases a with _ | x | x <;> rcases b with _ | y | y <;>
      simp [graftRoot_def, e₁.injective.eq_iff, e₂.injective.eq_iff,
        e₁.map_rel_iff, e₂.map_rel_iff]
private def pbtGraftRootIso (n : ℕ) :
    graftRoot (perfectBinaryTree n) (perfectBinaryTree n) .root .root ≃g
      perfectBinaryTree (n + 1) where
  toFun | none => .root | some (.inl u) => .left u | some (.inr v) => .right v
  invFun | .root => none | .left u => some (.inl u) | .right v => some (.inr v)
  left_inv | none | some (.inl _) | some (.inr _) => rfl
  right_inv | .root | .left _ | .right _ => rfl
  map_rel_iff' {a b} := by rcases a with _ | u | u <;> rcases b with _ | v | v <;>
    simp [graftRoot_def, perfectBinaryTree_adj_root_iff]
private def actGenZeroIso (h : ℕ) : actGen h 0 ≃g perfectBinaryTree h where
  toFun | .inl u => u | .inr (i, _) => i.elim0
  invFun u := .inl u
  left_inv | .inl _ => rfl | .inr (i, _) => i.elim0
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with _ | ⟨i, _⟩; swap; · exact i.elim0
    rcases b with _ | ⟨j, _⟩; swap; · exact j.elim0
    rfl
@[simp] private theorem actGenZeroIso_root (h : ℕ) : actGenZeroIso h (.inl .root) = .root := rfl
private def actGenSplitLeftInv (h k : ℕ) :
    Option (ActGenV h k ⊕ PerfectBinaryTreeVertex h) → ActGenV (h + 1) k
  | none => .inl .root | some (.inl (.inl u)) => .inl (.left u)
  | some (.inl (.inr p)) => .inr p | some (.inr v) => .inl (.right v)
private def actGenSplitLeftTo (h k : ℕ) :
    ActGenV (h + 1) k → Option (ActGenV h k ⊕ PerfectBinaryTreeVertex h)
  | .inl .root => none | .inl (.left u) => some (.inl (.inl u))
  | .inl (.right v) => some (.inr v) | .inr p => some (.inl (.inr p))
private def actGenSplitLeftIso (h k : ℕ) (hk : k ≤ 2 ^ h) :
    actGen (h + 1) k ≃g graftRoot (actGen h k) (perfectBinaryTree h) (.inl .root) .root :=
  RelIso.symm {
    toFun := actGenSplitLeftInv h k, invFun := actGenSplitLeftTo h k
    left_inv | none | some (.inl (.inl _)) | some (.inl (.inr _)) | some (.inr _) => rfl
    right_inv | .inl .root | .inl (.left _) | .inl (.right _) | .inr _ => rfl
    map_rel_iff' {a b} := by
      have hl (w : PerfectBinaryTreeVertex (h + 1)) (i : Fin k) :
          (∃ hlt : i.val < 2 ^ (h + 1), w = perfectLeafAt (h + 1) ⟨i.val, hlt⟩) ↔
            w = .left (perfectLeafAt h ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
        have hi := lt_of_lt_of_le i.isLt hk
        have hi' : i.val < 2 ^ (h + 1) := by rw [pow_succ']; omega
        rw [exists_perfectLeafAt_iff hi', perfectLeafAt_succ_of_lt hi]
      have hb_iff (u : PerfectBinaryTreeVertex h) (i : Fin k) :
          (∃ hlt : i.val < 2 ^ h, u = perfectLeafAt h ⟨i.val, hlt⟩) ↔
            u = perfectLeafAt h ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ :=
        exists_perfectLeafAt_iff (lt_of_lt_of_le i.isLt hk) u
      rcases a with _ | (u₁ | ⟨i₁, s₁⟩) | v₁ <;> rcases b with _ | (u₂ | ⟨i₂, s₂⟩) | v₂ <;>
        simp [actGenSplitLeftInv, graftRoot_def, hl, hb_iff] }
@[simp] private theorem actGenSplitLeftIso_root (h k : ℕ) (hk : k ≤ 2 ^ h) :
    actGenSplitLeftIso h k hk (.inl .root) = none := by rfl
private def actGenSplitRightInv (h k : ℕ) (hk₁ : 2 ^ h ≤ k) :
    Option (ActGenV h (2 ^ h) ⊕ ActGenV h (k - 2 ^ h)) → ActGenV (h + 1) k
  | none => .inl .root | some (.inl (.inl u)) => .inl (.left u)
  | some (.inl (.inr (j, s))) => .inr (⟨j.val, lt_of_lt_of_le j.isLt hk₁⟩, s)
  | some (.inr (.inl v)) => .inl (.right v)
  | some (.inr (.inr (j, s))) => .inr (⟨2 ^ h + j.val, by have := j.isLt; omega⟩, s)
private def actGenSplitRightTo (h k : ℕ) :
    ActGenV (h + 1) k → Option (ActGenV h (2 ^ h) ⊕ ActGenV h (k - 2 ^ h))
  | .inl .root => none | .inl (.left u) => some (.inl (.inl u))
  | .inl (.right v) => some (.inr (.inl v))
  | .inr (i, s) =>
    if hi : i.val < 2 ^ h then some (.inl (.inr (⟨i.val, hi⟩, s)))
    else some (.inr (.inr (⟨i.val - 2 ^ h, by have := i.isLt; omega⟩, s)))
private def actGenSplitRightIso (h k : ℕ) (hk₁ : 2 ^ h ≤ k) (hk₂ : k ≤ 2 ^ (h + 1)) :
    actGen (h + 1) k ≃g
      graftRoot (actGen h (2 ^ h)) (actGen h (k - 2 ^ h)) (.inl .root) (.inl .root) :=
  RelIso.symm {
    toFun := actGenSplitRightInv h k hk₁, invFun := actGenSplitRightTo h k
    left_inv
      | none | some (.inl (.inl _)) | some (.inr (.inl _)) => rfl
      | some (.inl (.inr (j, _))) => by simp [actGenSplitRightInv, actGenSplitRightTo, j.isLt]
      | some (.inr (.inr (j, _))) => by
        simp [actGenSplitRightInv, actGenSplitRightTo, show ¬(2 ^ h + j.val < 2 ^ h) by omega]
    right_inv
      | .inl .root | .inl (.left _) | .inl (.right _) => rfl
      | .inr (i, _) => by
        dsimp only [actGenSplitRightTo]; split_ifs with hi; · rfl
        simp only [actGenSplitRightInv, Sum.inr.injEq, Prod.mk.injEq, and_true]
        exact Fin.ext (by dsimp; omega)
    map_rel_iff' {a b} := by
      have hl (w : PerfectBinaryTreeVertex (h + 1)) (j : Fin (2 ^ h)) :
          (∃ hlt : j.val < 2 ^ (h + 1), w = perfectLeafAt (h + 1) ⟨j.val, hlt⟩) ↔
            w = .left (perfectLeafAt h j) := by
        have hj' : j.val < 2 ^ (h + 1) := by have := j.isLt; rw [pow_succ']; omega
        rw [exists_perfectLeafAt_iff hj', perfectLeafAt_succ_of_lt j.isLt]
      have hr (w : PerfectBinaryTreeVertex (h + 1)) (j : Fin (k - 2 ^ h)) :
          (∃ hlt : 2 ^ h + j.val < 2 ^ (h + 1),
              w = perfectLeafAt (h + 1) ⟨2 ^ h + j.val, hlt⟩) ↔
            w = .right (perfectLeafAt h
              ⟨j.val, by have := j.isLt; rw [pow_succ'] at hk₂; omega⟩) := by
        have hj' : 2 ^ h + j.val < 2 ^ (h + 1) := by have := j.isLt; omega
        rw [exists_perfectLeafAt_iff hj', perfectLeafAt_succ_of_ge (Nat.le_add_right _ _)]
        exact Iff.of_eq (congrArg (w = ·)
          (congrArg (fun idx ↦ PerfectBinaryTreeVertex.right (perfectLeafAt h idx))
            (Fin.ext (Nat.add_sub_cancel_left (2 ^ h) j.val))))
      have hbr (v : PerfectBinaryTreeVertex h) (j : Fin (k - 2 ^ h)) :
          (∃ hlt : j.val < 2 ^ h, v = perfectLeafAt h ⟨j.val, hlt⟩) ↔
            v = perfectLeafAt h ⟨j.val, by have := j.isLt; rw [pow_succ'] at hk₂; omega⟩ :=
        exists_perfectLeafAt_iff (by have := j.isLt; rw [pow_succ'] at hk₂; omega) v
      rcases a with _ | (u₁ | ⟨j₁, s₁⟩) | (v₁ | ⟨j₁, s₁⟩) <;>
        rcases b with _ | (u₂ | ⟨j₂, s₂⟩) | (v₂ | ⟨j₂, s₂⟩) <;>
        simp [actGenSplitRightInv, graftRoot_def, hl, hr, hbr] }
@[simp] private theorem actGenSplitRightIso_root (h k : ℕ) (hk₁ : 2 ^ h ≤ k)
    (hk₂ : k ≤ 2 ^ (h + 1)) : actGenSplitRightIso h k hk₁ hk₂ (.inl .root) = none := by rfl
private def actGenFullZeroIso : actGen 0 1 ≃g perfectBinaryTree 1 where
  toFun | .inl .root => .root | .inr (_, false) => .left .root | .inr (_, true) => .right .root
  invFun | .root => .inl .root | .left _ => .inr (⟨0, Nat.one_pos⟩, false)
         | .right _ => .inr (⟨0, Nat.one_pos⟩, true)
  left_inv
    | .inl u => by cases u; rfl
    | .inr (i, s) => by
      cases (Fin.ext (by have := i.isLt; omega) : i = ⟨0, Nat.one_pos⟩); cases s <;> rfl
  right_inv | .root => rfl | .left u => by cases u; rfl | .right u => by cases u; rfl
  map_rel_iff' {a b} := by
    rcases a with u | ⟨i, s₁⟩ <;> rcases b with v | ⟨j, s₂⟩
    · cases u; cases v; simp
    · cases u; cases s₂ <;> simp
    · cases v; cases s₁ <;> simp
    · cases s₁ <;> cases s₂ <;> simp
private def actGenFullIsoAux :
    (h : ℕ) → { e : actGen h (2 ^ h) ≃g perfectBinaryTree (h + 1) // e (.inl .root) = .root }
  | 0 => ⟨actGenFullZeroIso, rfl⟩
  | h + 1 =>
    let ⟨eh, heh⟩ := actGenFullIsoAux h
    ⟨(actGenSplitRightIso h (2 ^ (h + 1))
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ h)) le_rfl).trans
      ((graftRootCongr eh
        ((actGenCongr rfl (by rw [pow_succ']; omega : 2 ^ (h + 1) - 2 ^ h = 2 ^ h)).trans eh)
        heh (by simp [heh])).trans (pbtGraftRootIso (h + 1))), rfl⟩
private theorem log_two_pow_add {k r : ℕ} (hr : r < 2 ^ k) : Nat.log 2 (2 ^ k + r) = k := by
  have hpos : 2 ^ k + r ≠ 0 := by have := Nat.two_pow_pos k; omega
  have hge := (Nat.le_log_iff_pow_le Nat.one_lt_two hpos).mpr (Nat.le_add_right _ _)
  have hlt2 : 2 ^ k + r < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hlt := (Nat.log_lt_iff_lt_pow Nat.one_lt_two hpos).mpr hlt2; omega
/-- For `ℓ = 2 ^ h`, `almostCompleteBinaryTree (2 ^ h)` is isomorphic to `perfectBinaryTree h`. -/
def almostCompletePowTwoIso (h : ℕ) :
    almostCompleteBinaryTree (2 ^ h) ≃g perfectBinaryTree h :=
  (almostCompleteIsoActGen (2 ^ h)).trans
    ((actGenCongr (Nat.log_pow Nat.one_lt_two h)
      (by simp [Nat.log_pow Nat.one_lt_two h])).trans (actGenZeroIso h))
theorem almostCompletePowTwoIso_root (h : ℕ) :
    almostCompletePowTwoIso h (almostCompleteRoot (2 ^ h)) = .root := by
  simp [almostCompletePowTwoIso]
private theorem almostCompletePowTwoIso_zero_root :
    almostCompletePowTwoIso 0 (almostCompleteRoot 1) = .root := almostCompletePowTwoIso_root 0
/-- Left-branch `graftRoot` decomposition of `almostCompleteBinaryTree ℓ` when
`ℓ = 2 ^ (h + 1) + m` with `m < 2 ^ h`. -/
def almostCompleteGraftLeftIso {ℓ h m : ℕ} (hℓ : ℓ = 2 ^ (h + 1) + m) (hm : m < 2 ^ h) :
    almostCompleteBinaryTree ℓ ≃g
      graftRoot (almostCompleteBinaryTree (2 ^ h + m)) (perfectBinaryTree h)
        (almostCompleteRoot (2 ^ h + m)) .root :=
  have hm' : m < 2 ^ (h + 1) := by rw [pow_succ']; omega
  have hlog : Nat.log 2 ℓ = h + 1 := hℓ ▸ log_two_pow_add hm'
  have hlog_sub : Nat.log 2 (2 ^ h + m) = h := log_two_pow_add hm
  (almostCompleteIsoActGen ℓ).trans
    ((actGenCongr hlog (by rw [hlog, hℓ]; omega)).trans
      ((actGenSplitLeftIso h m (le_of_lt hm)).trans
        (graftRootCongr
          ((almostCompleteIsoActGen (2 ^ h + m)).trans
            (actGenCongr hlog_sub (by rw [hlog_sub]; omega))).symm
          (RelIso.refl _) (by simp [RelIso.symm_apply_eq]) rfl)))
@[simp] theorem almostCompleteGraftLeftIso_root {ℓ h m : ℕ} (hℓ : ℓ = 2 ^ (h + 1) + m)
    (hm : m < 2 ^ h) : almostCompleteGraftLeftIso hℓ hm (almostCompleteRoot ℓ) = none := by
  simp only [almostCompleteGraftLeftIso, RelIso.trans_apply, almostCompleteIsoActGen_root,
    actGenCongr_root, actGenSplitLeftIso_root]; rfl
/-- Right-branch `graftRoot` decomposition of `almostCompleteBinaryTree ℓ` when
`ℓ = 2 ^ (h + 1) + m` with `2 ^ h ≤ m < 2 ^ (h + 1)`. -/
def almostCompleteGraftRightIso {ℓ h m : ℕ} (hℓ : ℓ = 2 ^ (h + 1) + m)
    (hm₁ : 2 ^ h ≤ m) (hm₂ : m < 2 ^ (h + 1)) :
    almostCompleteBinaryTree ℓ ≃g
      graftRoot (perfectBinaryTree (h + 1)) (almostCompleteBinaryTree (ℓ - 2 ^ (h + 1)))
        .root (almostCompleteRoot (ℓ - 2 ^ (h + 1))) :=
  have hlog : Nat.log 2 ℓ = h + 1 := hℓ ▸ log_two_pow_add hm₂
  have hm_eq : ℓ - 2 ^ (h + 1) = m := by omega
  have hlog_m : Nat.log 2 (ℓ - 2 ^ (h + 1)) = h := by
    rw [hm_eq, show m = 2 ^ h + (m - 2 ^ h) by omega]
    exact log_two_pow_add (by rw [pow_succ'] at hm₂; omega)
  (almostCompleteIsoActGen ℓ).trans
    ((actGenCongr hlog (by rw [hlog]; exact hm_eq)).trans
      ((actGenSplitRightIso h m hm₁ (le_of_lt hm₂)).trans
        (graftRootCongr (actGenFullIsoAux h).1
          ((almostCompleteIsoActGen (ℓ - 2 ^ (h + 1))).trans
            (actGenCongr hlog_m (by rw [hlog_m, hm_eq]))).symm
          (actGenFullIsoAux h).2 (by simp [RelIso.symm_apply_eq]))))
@[simp] theorem almostCompleteGraftRightIso_root {ℓ h m : ℕ} (hℓ : ℓ = 2 ^ (h + 1) + m)
    (hm₁ : 2 ^ h ≤ m) (hm₂ : m < 2 ^ (h + 1)) :
    almostCompleteGraftRightIso hℓ hm₁ hm₂ (almostCompleteRoot ℓ) = none := by
  simp only [almostCompleteGraftRightIso, RelIso.trans_apply, almostCompleteIsoActGen_root,
    actGenCongr_root, actGenSplitRightIso_root]; rfl

/-! ### 4. Proper Binary Tree Structure, Leaf Count, and Root Protection Number -/
private theorem two_le_decomp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ h m : ℕ, ℓ = 2 ^ (h + 1) + m ∧ m < 2 ^ (h + 1) := by
  have hlog_ge : 1 ≤ Nat.log 2 ℓ := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr hℓ
  have hle := Nat.pow_log_le_self 2 (by omega : ℓ ≠ 0)
  refine ⟨Nat.log 2 ℓ - 1, ℓ - 2 ^ Nat.log 2 ℓ, ?_, ?_⟩ <;>
    rw [show Nat.log 2 ℓ - 1 + 1 = Nat.log 2 ℓ by omega]
  exacts [by omega, sub_two_pow_log_lt ℓ]
/-- For every `1 ≤ ℓ`, `almostCompleteBinaryTree ℓ` is a proper binary tree rooted at
`almostCompleteRoot ℓ`. -/
theorem isProperBinaryTree_almostCompleteBinaryTree {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsProperBinaryTree (almostCompleteBinaryTree ℓ) (almostCompleteRoot ℓ) := by
  induction ℓ using Nat.strong_induction_on with | ind ℓ ih =>
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · refine (iso_isProperBinaryTree_iff (almostCompletePowTwoIso 0)).mpr ?_
    rw [almostCompletePowTwoIso_zero_root]; exact isProperBinaryTree_perfectBinaryTree 0
  · obtain ⟨h, m, hℓ_eq, hm_lt⟩ := two_le_decomp hℓ2; have := Nat.two_pow_pos h
    by_cases hm : m < 2 ^ h
    · refine (iso_isProperBinaryTree_iff (almostCompleteGraftLeftIso hℓ_eq hm)).mpr ?_
      rw [almostCompleteGraftLeftIso_root]; exact isProperBinaryTree_graftRoot
        (ih (2 ^ h + m) (by rw [hℓ_eq, pow_succ']; omega) (by omega))
        (isProperBinaryTree_perfectBinaryTree h)
    · refine (iso_isProperBinaryTree_iff
        (almostCompleteGraftRightIso hℓ_eq (Nat.not_lt.mp hm) hm_lt)).mpr ?_
      rw [almostCompleteGraftRightIso_root]
      exact isProperBinaryTree_graftRoot (isProperBinaryTree_perfectBinaryTree (h + 1))
        (ih (ℓ - 2 ^ (h + 1)) (by omega) (by omega))
private theorem actIsTree {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (almostCompleteBinaryTree ℓ).IsTree :=
  (isProperBinaryTree_almostCompleteBinaryTree hℓ).isTree
/-- For every `1 ≤ ℓ`, `almostCompleteBinaryTree ℓ` has exactly `ℓ` rooted leaves. -/
theorem numRootedLeaves_almostCompleteBinaryTree {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    numRootedLeaves (isProperBinaryTree_almostCompleteBinaryTree hℓ).isTree
      (almostCompleteRoot ℓ) = ℓ := by
  induction ℓ using Nat.strong_induction_on with | ind ℓ ih =>
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · rw [iso_numRootedLeaves_eq (almostCompletePowTwoIso 0), almostCompletePowTwoIso_zero_root,
      numRootedLeaves_perfectBinaryTree]; rfl
  · obtain ⟨h, m, hℓ_eq, hm_lt⟩ := two_le_decomp hℓ2; have := Nat.two_pow_pos h
    by_cases hm : m < 2 ^ h
    · rw [iso_numRootedLeaves_eq (almostCompleteGraftLeftIso hℓ_eq hm),
        almostCompleteGraftLeftIso_root, numRootedLeaves_graftRoot (actIsTree (by omega))
          (isTree_perfectBinaryTree h),
        ih (2 ^ h + m) (by rw [hℓ_eq, pow_succ']; omega) (by omega),
        numRootedLeaves_perfectBinaryTree, hℓ_eq, pow_succ']; omega
    · rw [iso_numRootedLeaves_eq (almostCompleteGraftRightIso hℓ_eq (Nat.not_lt.mp hm) hm_lt),
        almostCompleteGraftRightIso_root, numRootedLeaves_graftRoot (isTree_perfectBinaryTree _)
          (actIsTree (by omega)), numRootedLeaves_perfectBinaryTree,
        ih (ℓ - 2 ^ (h + 1)) (by omega) (by omega)]; omega
/-- For every `1 ≤ ℓ`, the root protection number of `almostCompleteBinaryTree ℓ` equals
`Nat.log 2 ℓ`. -/
theorem protectionNumber_almostCompleteBinaryTree_root {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    protectionNumber (isProperBinaryTree_almostCompleteBinaryTree hℓ).isTree
      (almostCompleteRoot ℓ) (almostCompleteRoot ℓ) = Nat.log 2 ℓ := by
  induction ℓ using Nat.strong_induction_on with | ind ℓ ih =>
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · rw [← iso_protectionNumber_eq (almostCompletePowTwoIso 0), almostCompletePowTwoIso_zero_root,
      protectionNumber_perfectBinaryTree]; simp
  · obtain ⟨h, m, hℓ_eq, hm_lt⟩ := two_le_decomp hℓ2
    have hlog : Nat.log 2 ℓ = h + 1 := hℓ_eq ▸ log_two_pow_add hm_lt; have := Nat.two_pow_pos h
    by_cases hm : m < 2 ^ h
    · rw [← iso_protectionNumber_eq (almostCompleteGraftLeftIso hℓ_eq hm),
        almostCompleteGraftLeftIso_root, protectionNumber_graftRoot_none (actIsTree (by omega))
          (isTree_perfectBinaryTree h),
        ih (2 ^ h + m) (by rw [hℓ_eq, pow_succ']; omega) (by omega),
        log_two_pow_add hm, protectionNumber_perfectBinaryTree,
        PerfectBinaryTreeVertex.depth_root, hlog]; omega
    · have hlog_m : Nat.log 2 (ℓ - 2 ^ (h + 1)) = h := by
        rw [show ℓ - 2 ^ (h + 1) = 2 ^ h + (m - 2 ^ h) by omega]
        exact log_two_pow_add (by rw [pow_succ'] at hm_lt; omega)
      rw [← iso_protectionNumber_eq (almostCompleteGraftRightIso hℓ_eq (Nat.not_lt.mp hm) hm_lt),
        almostCompleteGraftRightIso_root, protectionNumber_graftRoot_none
          (isTree_perfectBinaryTree (h + 1)) (actIsTree (by omega)),
        protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root,
        ih (ℓ - 2 ^ (h + 1)) (by omega) (by omega), hlog_m, hlog]; omega

/-! ### 5. Algorithm Step Recurrence, Equality of Security, and Closed-Form Formula -/
/-- For any nonempty exponent list `L`, the binary-power sum `(L.map (2 ^ ·)).sum` is positive. -/
theorem one_le_sum_map_two_pow {L : List ℕ} (hL : L ≠ []) : 1 ≤ (L.map (2 ^ ·)).sum := by
  rcases List.exists_cons_of_ne_nil hL with ⟨a, _, rfl⟩
  simp only [List.map_cons, List.sum_cons]; have := Nat.two_pow_pos a; omega
/-- Prefix positivity `1 ≤ ((L.take n).map (2 ^ ·)).sum` when `1 ≤ n` and `L ≠ []`. -/
theorem one_le_sum_map_two_pow_take {L : List ℕ} (hL : L ≠ []) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ((L.take n).map (2 ^ ·)).sum := one_le_sum_map_two_pow (by simp [Nat.ne_of_gt hn, hL])
private theorem sum_two_pow_lt_of_pairwise :
    ∀ {L : List ℕ} {n : ℕ}, L.Pairwise (· > ·) → (∀ x ∈ L, x < n) → (L.map (2 ^ ·)).sum < 2 ^ n
  | [], _, _, _ => Nat.two_pow_pos _
  | a :: M, n, hdec, hlt => by
    obtain ⟨haM, hM⟩ := List.pairwise_cons.mp hdec; have := sum_two_pow_lt_of_pairwise hM haM
    have hle : 2 ^ (a + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right Nat.zero_lt_two (hlt a List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons]; rw [pow_succ] at hle; omega
private noncomputable def actSec (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then security (actIsTree hn) (almostCompleteRoot n) else 0
private theorem actSec_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    security (isProperBinaryTree_almostCompleteBinaryTree hn).isTree (almostCompleteRoot n) =
      actSec n := by simp [actSec, hn]
private theorem actSec_two_pow (h : ℕ) :
    actSec (2 ^ h) = security (isTree_perfectBinaryTree h) .root := by
  rw [← actSec_of_one_le (Nat.two_pow_pos h), ← iso_security_eq (almostCompletePowTwoIso h),
    almostCompletePowTwoIso_root]
private theorem actSec_graftLeft {h m : ℕ} (hm : m < 2 ^ h) :
    actSec (2 ^ (h + 1) + m) =
      (h + 1) + actSec (2 ^ h + m) + security (isTree_perfectBinaryTree h) .root := by
  have := Nat.two_pow_pos h; have := Nat.two_pow_pos (h + 1)
  rw [← actSec_of_one_le (by omega), ← actSec_of_one_le (by omega),
    ← iso_security_eq (almostCompleteGraftLeftIso rfl hm), almostCompleteGraftLeftIso_root,
    security_graftRoot (actIsTree (by omega)) (isTree_perfectBinaryTree h),
    protectionNumber_almostCompleteBinaryTree_root (by omega), log_two_pow_add hm,
    protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root]; omega
private theorem actSec_graftRight {h m : ℕ} (hm₁ : 2 ^ h ≤ m) (hm₂ : m < 2 ^ (h + 1)) :
    actSec (2 ^ (h + 1) + m) =
      (h + 1) + security (isTree_perfectBinaryTree (h + 1)) .root + actSec m := by
  have := Nat.two_pow_pos h; have := Nat.two_pow_pos (h + 1)
  have hlog_m : Nat.log 2 (2 ^ (h + 1) + m - 2 ^ (h + 1)) = h := by
    rw [Nat.add_sub_cancel_left, show m = 2 ^ h + (m - 2 ^ h) by omega]
    exact log_two_pow_add (by rw [pow_succ'] at hm₂; omega)
  rw [← actSec_of_one_le (by omega),
    ← iso_security_eq (almostCompleteGraftRightIso rfl hm₁ hm₂), almostCompleteGraftRightIso_root,
    security_graftRoot (isTree_perfectBinaryTree (h + 1)) (actIsTree (by omega)),
    protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root,
    protectionNumber_almostCompleteBinaryTree_root (by omega), hlog_m,
    actSec_of_one_le (by omega), Nat.add_sub_cancel_left]; omega
private theorem security_perfectBinaryTree_succ_eq (n : ℕ) :
    security (isTree_perfectBinaryTree (n + 1)) .root =
      (n + 1) + 2 * security (isTree_perfectBinaryTree n) .root := by
  rw [security_perfectBinaryTree, security_perfectBinaryTree]
  have : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self; rw [pow_succ']; omega
private theorem actSec_append_singleton {M : List ℕ} (hM : M ≠ []) {b : ℕ}
    (hdec : (M ++ [b]).Pairwise (· > ·)) :
    actSec (((M ++ [b]).map (2 ^ ·)).sum) + security (isTree_perfectBinaryTree b) .root =
      actSec ((M.map (2 ^ ·)).sum) + security (isTree_perfectBinaryTree (b + 1)) .root := by
  suffices ∀ (a : ℕ) (M' : List ℕ) (b : ℕ), ((a :: M') ++ [b]).Pairwise (· > ·) →
      actSec (((a :: M' ++ [b]).map (2 ^ ·)).sum) + security (isTree_perfectBinaryTree b) .root =
      actSec (((a :: M').map (2 ^ ·)).sum) + security (isTree_perfectBinaryTree (b + 1)) .root by
    rcases List.exists_cons_of_ne_nil hM with ⟨a, M', rfl⟩; exact this a M' b hdec
  intro a; induction a using Nat.strong_induction_on with | ind a ih =>
  intro M' b hdec'; obtain ⟨ha_gt, hM'b_dec⟩ := List.pairwise_cons.mp hdec'
  rcases a with _ | h; · exact absurd (ha_gt b (by simp)) (Nat.not_lt_zero b)
  by_cases hall : ∀ x ∈ M' ++ [b], x < h
  · set r := (M'.map (2 ^ ·)).sum
    have hrb_lt_h : r + 2 ^ b < 2 ^ h := by
      simpa [r] using sum_two_pow_lt_of_pairwise hM'b_dec hall
    have hr_lt_h : r < 2 ^ h := by have := Nat.two_pow_pos b; omega
    have hstep : actSec (2 ^ h + (r + 2 ^ b)) + security (isTree_perfectBinaryTree b) .root =
        actSec (2 ^ h + r) + security (isTree_perfectBinaryTree (b + 1)) .root := by
      simpa [r, add_assoc] using ih h (Nat.lt_succ_self h) M' b
        (List.pairwise_cons.mpr ⟨hall, hM'b_dec⟩)
    have hnext : (((h + 1) :: M' ++ [b]).map (2 ^ ·)).sum = 2 ^ (h + 1) + (r + 2 ^ b) := by
      simp [r]
    have hprev : (((h + 1) :: M').map (2 ^ ·)).sum = 2 ^ (h + 1) + r := by simp [r]
    rw [hnext, hprev, actSec_graftLeft hrb_lt_h, actSec_graftLeft hr_lt_h]; omega
  · rcases M' with _ | ⟨a₂, M''⟩
    · have : b = h := by
        have := ha_gt b (by simp); by_contra hne
        exact hall fun x hx ↦ by simp only [List.nil_append, List.mem_singleton] at hx; omega
      subst b
      have hm₂ : 2 ^ h < 2 ^ (h + 1) := by rw [pow_succ']; have := Nat.two_pow_pos h; omega
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      rw [actSec_graftRight le_rfl hm₂, actSec_two_pow, actSec_two_pow,
        security_perfectBinaryTree_succ_eq h]; omega
    · have : a₂ = h := by
        have := ha_gt a₂ (by simp); by_contra hne; have ha₂_lt : a₂ < h := by omega
        exact hall fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ ha₂_lt)
          fun hx' ↦ lt_trans ((List.pairwise_cons.mp hM'b_dec).1 x hx') ha₂_lt
      subst a₂; set r := ((h :: M'').map (2 ^ ·)).sum
      have hrb_lt : r + 2 ^ b < 2 ^ (h + 1) := by
        simpa [r, add_assoc] using sum_two_pow_lt_of_pairwise hM'b_dec ha_gt
      have hr_ge : 2 ^ h ≤ r := by simp [r]
      have hr_lt : r < 2 ^ (h + 1) := by have := Nat.two_pow_pos b; omega
      have hstep : actSec (r + 2 ^ b) + security (isTree_perfectBinaryTree b) .root =
          actSec r + security (isTree_perfectBinaryTree (b + 1)) .root := by
        simpa [r, add_assoc] using ih h (Nat.lt_succ_self h) M'' b hM'b_dec
      have hnext : ((((h + 1) :: h :: M'') ++ [b]).map (2 ^ ·)).sum = 2 ^ (h + 1) + (r + 2 ^ b) :=
        by simp [r, add_assoc]
      have hprev : (((h + 1) :: h :: M'').map (2 ^ ·)).sum = 2 ^ (h + 1) + r := by simp [r]
      rw [hnext, hprev, actSec_graftRight (Nat.le_add_right_of_le hr_ge) hrb_lt,
        actSec_graftRight hr_ge hr_lt]; omega
/-- Appending a smaller exponent `b` to a nonempty strictly decreasing exponent list `M` changes
the security of `F((M.map (2 ^ ·)).sum)` according to `R(S') + R(c_b) = R(S) + R(c_{b + 1})`. -/
theorem security_almostCompleteBinaryTree_append_singleton {M : List ℕ} (hM : M ≠ []) {b : ℕ}
    (hdec : (M ++ [b]).Pairwise (· > ·)) :
    security (isProperBinaryTree_almostCompleteBinaryTree
        (one_le_sum_map_two_pow (by simp : M ++ [b] ≠ []))).isTree
      (almostCompleteRoot (((M ++ [b]).map (2 ^ ·)).sum)) +
    security (isTree_perfectBinaryTree b) .root =
    security (isProperBinaryTree_almostCompleteBinaryTree (one_le_sum_map_two_pow hM)).isTree
      (almostCompleteRoot ((M.map (2 ^ ·)).sum)) +
    security (isTree_perfectBinaryTree (b + 1)) .root := by
  rw [actSec_of_one_le (one_le_sum_map_two_pow (by simp : M ++ [b] ≠ [])),
    actSec_of_one_le (one_le_sum_map_two_pow hM)]
  exact actSec_append_singleton hM hdec
/-- Step-`idx` recurrence of the constructive algorithm for `F(ℓ)` (`1 ≤ idx.val`): replacing a
`c_{L.get idx}` subtree by `c_{L.get idx + 1}` changes the security of the partial tree by
`R(c_{L.get idx + 1}) - R(c_{L.get idx})`. -/
theorem security_almostCompleteBinaryTree_step {L : List ℕ} (hdec : L.Pairwise (· > ·))
    (idx : Fin L.length) (hidx : 1 ≤ idx.val) :
    security (isProperBinaryTree_almostCompleteBinaryTree
        (one_le_sum_map_two_pow_take
          (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt idx.isLt)) (by omega))).isTree
      (almostCompleteRoot (((L.take (idx.val + 1)).map (2 ^ ·)).sum)) +
    security (isTree_perfectBinaryTree (L.get idx)) .root =
    security (isProperBinaryTree_almostCompleteBinaryTree
        (one_le_sum_map_two_pow_take
          (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt idx.isLt)) hidx)).isTree
      (almostCompleteRoot (((L.take idx.val).map (2 ^ ·)).sum)) +
    security (isTree_perfectBinaryTree (L.get idx + 1)) .root := by
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt idx.isLt)
  have htake_ne : L.take idx.val ≠ [] := by simp [Nat.ne_of_gt hidx, hL_ne]
  have htake_eq : L.take (idx.val + 1) = L.take idx.val ++ [L.get idx] := by
    rw [List.take_succ_eq_append_getElem idx.isLt, List.get_eq_getElem]
  rw [actSec_of_one_le (one_le_sum_map_two_pow_take hL_ne (by omega)),
    actSec_of_one_le (one_le_sum_map_two_pow_take hL_ne hidx), htake_eq]
  exact actSec_append_singleton htake_ne (htake_eq ▸ hdec.take)
/-- For any nonempty strictly decreasing exponent list `L` with leaf count
`ℓ = (L.map (2 ^ ·)).sum`, the almost-complete binary tree `F(ℓ)` and the binary-power tree `T_L`
have equal security: `R(F(ℓ)) = R(T_L)`. -/
theorem security_almostCompleteBinaryTree_eq_binaryPowerTree {L : List ℕ} (hL : L ≠ [])
    (hdec : L.Pairwise (· > ·)) :
    security (isProperBinaryTree_almostCompleteBinaryTree (one_le_sum_map_two_pow hL)).isTree
      (almostCompleteRoot ((L.map (2 ^ ·)).sum)) =
    security (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL) := by
  induction L using List.reverseRecOn with
  | nil => exact (hL rfl).elim
  | append_singleton M b ih =>
    rcases eq_or_ne M [] with rfl | hM
    · rw [actSec_of_one_le (one_le_sum_map_two_pow hL)]
      simp only [List.nil_append, List.map_singleton, List.sum_singleton, actSec_two_pow]
      rw [← iso_security_eq (binaryPowerTreeSingletonIso b), binaryPowerTreeSingletonIso_root]
    · have hM_dec : M.Pairwise (· > ·) := (List.pairwise_append.mp hdec).1
      have hih := ih hM hM_dec
      rw [actSec_of_one_le (one_le_sum_map_two_pow hM)] at hih
      rw [actSec_of_one_le (one_le_sum_map_two_pow hL)]
      have hf := actSec_append_singleton hM hdec
      let rIdx : Fin M.length :=
        ⟨M.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hM) Nat.one_pos⟩
      have hb_lt : b < M.get rIdx :=
        (List.pairwise_append.mp hdec).2.2 (M.get rIdx) (List.get_mem M rIdx) b (by simp)
      have hroot_eq : protectionNumber (isProperBinaryTree_binaryPowerTree hM).isTree
          (binaryPowerTreeRoot M hM) (binaryPowerTreeRoot M hM) =
        protectionNumber (isProperBinaryTree_binaryPowerTree hM).isTree
          (binaryPowerTreeRoot M hM) (spineVertex M rIdx) :=
        congrArg _ (binaryPowerTreeRoot_def M hM)
      have hroot_p : b < protectionNumber (isProperBinaryTree_binaryPowerTree hM).isTree
          (binaryPowerTreeRoot M hM) (binaryPowerTreeRoot M hM) := by
        rw [hroot_eq, protectionNumber_binaryPowerTree_spineVertex hM hM_dec]; split_ifs <;> omega
      rw [← iso_security_eq (binaryPowerTreeAppendSingletonIso M hM b),
        binaryPowerTreeAppendSingletonIso_root,
        security_graftRoot (isProperBinaryTree_binaryPowerTree hM).isTree
          (isTree_perfectBinaryTree b),
        protectionNumber_perfectBinaryTree, PerfectBinaryTreeVertex.depth_root]
      have hcb := security_perfectBinaryTree_succ_eq b; omega
/-- Equality of security `R(F(ℓ)) = R(T_L)` for a nonempty binary power representation `L` of
`ℓ`. -/
theorem security_almostCompleteBinaryTree_eq_of_isBinaryPowerRep {L : List ℕ} {ℓ : ℕ}
    (hL : L ≠ []) (hrep : IsBinaryPowerRep L ℓ) :
    security (isProperBinaryTree_almostCompleteBinaryTree
        ((isBinaryPowerRep_iff.mp hrep).2 ▸ one_le_sum_map_two_pow hL)).isTree
      (almostCompleteRoot ℓ) =
    security (isProperBinaryTree_binaryPowerTree hL).isTree (binaryPowerTreeRoot L hL) := by
  obtain ⟨hdec, hsum⟩ := isBinaryPowerRep_iff.mp hrep
  have hℓ : 1 ≤ ℓ := hsum ▸ one_le_sum_map_two_pow hL
  rw [actSec_of_one_le hℓ, ← hsum, ← actSec_of_one_le (one_le_sum_map_two_pow hL)]
  exact security_almostCompleteBinaryTree_eq_binaryPowerTree hL hdec
/-- Closed-form security of `almostCompleteBinaryTree ℓ` for every `1 ≤ ℓ`:
`R(F(ℓ)) = 2 * (ℓ - Nat.log 2 ℓ - 1) + numBinaryZeros ℓ`. -/
theorem security_almostCompleteBinaryTree {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    security (isProperBinaryTree_almostCompleteBinaryTree hℓ).isTree (almostCompleteRoot ℓ) =
      2 * (ℓ - Nat.log 2 ℓ - 1) + numBinaryZeros ℓ :=
  (security_almostCompleteBinaryTree_eq_of_isBinaryPowerRep (binaryPowerRep_ne_nil_iff.mpr hℓ)
    (isBinaryPowerRep_binaryPowerRep ℓ)).trans (security_binaryPowerTree_binaryPowerRep hℓ)

end Papers.arxiv_2411_19188
