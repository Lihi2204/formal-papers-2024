module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14441.MeshModel
public import Papers.arxiv_2412_14441.Routing
public import Papers.arxiv_2412_14441.GeneralMatMul
public import Papers.arxiv_2412_14441.GraphsAndPaths
public import Papers.arxiv_2412_14441.MazeGeom
public import Papers.arxiv_2412_14441.MazeBottomUp
public import Papers.arxiv_2412_14441.MazeRefinement
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 (Theorem 5): 3-D Mesh Layout and Oblivious Routing Primitives

This module constructs the genuine `O(1)`-register synchronous `Mesh3D` architecture for
**Theorem 5** (`thm:3dmaze`) of Quentin F. Stout, "Fine-Grained Computation in 3-Space: Matrix
Multiplication and Graph Problems" (`arXiv:2412.14441`):

* `mazeBoxSide c r`: recursive 3-D mesh side length `H_0 = 8`,
  `H_{r+1} = 2 * H_r + algASide (c / 2) (unionCount r)`, housing the 8 child subcubes disjointly
  in `[0, 2 * H_r)^3` and level `r + 1`'s Algorithm A workspace disjointly at `(2 * H_r, 0, 0)`.
* `Mesh3D.liftLens` and `routeTransfer`: generic field-isolated `Mesh3D` lifting and static
  oblivious partial-permutation routing (`14 * L + 2` steps, zero dynamic routing).
* `MazeState`: `O(1)`-register local processor state (leaf voxel I/O, portal interface, workspace
  registers, Algorithm A scratch banks, and one oblivious routing slot).
* `basePhase1`: level-0 (`8 × 8 × 8`) broadcast and portal initialization.

## Main definitions

* `Papers.arxiv_2412_14441.mazeBoxSide`, `Papers.arxiv_2412_14441.portalPos`,
  `Papers.arxiv_2412_14441.wsPos`, `Papers.arxiv_2412_14441.mazeVoxelPos`: recursive
  injective 3-D mesh embeddings for voxels, portal interfaces, and Algorithm A workspaces.
* `Papers.arxiv_2412_14441.MazeState`: `O(1)`-register local state per 3-D mesh processor.
* `Papers.arxiv_2412_14441.routeTransfer`, `Papers.arxiv_2412_14441.embedWsAlg`:
  field-isolated oblivious routing and Algorithm A workspace embedding combinators.

## Main results

* `Papers.arxiv_2412_14441.parentCandPortals_disjoint`: disjointness of candidate union-portal
  lists across distinct parent portals.
* `Papers.arxiv_2412_14441.run_routeTransfer`, `Papers.arxiv_2412_14441.run_embedWsAlg`:
  exact field-preserving execution semantics of oblivious transfers and embedded Algorithm A calls.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Field-Isolated Lifting (`Mesh3D.liftLens`) and Partial-Permutation Routing -/

/-- Lift a `Mesh3D L Sub` program operating on a single state projection `(get, set)` into
`Mesh3D L State`, preserving all orthogonal fields of `State` at every processor. -/
def Mesh3D.liftLens {L : ℕ} {State Sub : Type*} (get : State → Sub) (set : State → Sub → State)
    (P : Mesh3D L Sub) : Mesh3D L State where
  steps := P.steps
  trans := fun t p s nbr => set s (P.trans t p (get s) (fun d => (nbr d).map get))

/-- Step count of `Mesh3D.liftLens`. -/
@[simp] theorem Mesh3D.steps_liftLens {L : ℕ} {State Sub : Type*} (get : State → Sub)
    (set : State → Sub → State) (P : Mesh3D L Sub) :
    (P.liftLens get set).steps = P.steps := by rfl

private theorem Mesh3D.runSteps_liftLens {L : ℕ} {State Sub : Type*} (get : State → Sub)
    (set : State → Sub → State)
    (hget : ∀ s x, get (set s x) = x)
    (hset : ∀ s x y, set (set s x) y = set s y)
    (hid : ∀ s, set s (get s) = s)
    (P : Mesh3D L Sub) (t : ℕ) (cfg : Coord3D L → State) (p : Coord3D L) :
    Mesh3D.runSteps (P.liftLens get set).trans t cfg p =
      set (cfg p) (Mesh3D.runSteps P.trans t (fun q => get (cfg q)) p) := by
  induction t generalizing p with
  | zero => exact (hid (cfg p)).symm
  | succ t ih =>
    simp only [Mesh3D.runSteps_succ, Mesh3D.step_apply]
    change set (Mesh3D.runSteps (P.liftLens get set).trans t cfg p)
      (P.trans t p (get (Mesh3D.runSteps (P.liftLens get set).trans t cfg p))
        (fun d => ((neighbor3D p d).map (Mesh3D.runSteps (P.liftLens get set).trans t cfg)).map
          get)) = _
    rw [ih p, hget, hset]
    congr 2
    funext d
    cases hd : neighbor3D p d with
    | none => rfl
    | some q => simp only [Option.map_some, ih q, hget]

/-- Execution semantics of `Mesh3D.liftLens`. -/
theorem Mesh3D.run_liftLens {L : ℕ} {State Sub : Type*} (get : State → Sub)
    (set : State → Sub → State)
    (hget : ∀ s x, get (set s x) = x)
    (hset : ∀ s x y, set (set s x) y = set s y)
    (hid : ∀ s, set s (get s) = s)
    (P : Mesh3D L Sub) (cfg : Coord3D L → State) (p : Coord3D L) :
    (P.liftLens get set).run cfg p = set (cfg p) (P.run (fun q => get (cfg q)) p) :=
  Mesh3D.runSteps_liftLens get set hget hset hid P P.steps cfg p

/-- Extend any partial bijection between `src` and `dst` on `{x : D | P x = true}` to a total
permutation `Equiv.Perm (Coord3D L)`. -/
noncomputable def extendPartialPerm {L : ℕ} {D : Type*} [Fintype D]
    (P : D → Bool) (src dst : D → Coord3D L)
    (hsrc : ∀ a b, P a = true → P b = true → src a = src b → a = b)
    (hdst : ∀ a b, P a = true → P b = true → dst a = dst b → a = b) :
    Equiv.Perm (Coord3D L) := by
  classical
  let A : Finset D := Finset.univ.filter (fun x => P x = true)
  let S : Finset (Coord3D L) := A.image src
  let T : Finset (Coord3D L) := A.image dst
  have hcardS : S.card = A.card := Finset.card_image_of_injOn (fun a ha b hb hab =>
    hsrc a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab)
  have hcardT : T.card = A.card := Finset.card_image_of_injOn (fun a ha b hb hab =>
    hdst a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab)
  have hcardComp : Fintype.card { p : Coord3D L // p ∉ S } =
      Fintype.card { p : Coord3D L // p ∉ T } := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcardS, hcardT]
  let eComp : { p : Coord3D L // p ∉ S } ≃ { p : Coord3D L // p ∉ T } :=
    Fintype.equivOfCardEq hcardComp
  let eST : { p : Coord3D L // p ∈ S } ≃ { p : Coord3D L // p ∈ T } :=
    { toFun := fun p =>
        let hex : ∃ x ∈ A, src x = p.1 := Finset.mem_image.mp p.2
        ⟨dst (Classical.choose hex),
          Finset.mem_image.mpr ⟨Classical.choose hex, (Classical.choose_spec hex).1, rfl⟩⟩
      invFun := fun q =>
        let hex : ∃ x ∈ A, dst x = q.1 := Finset.mem_image.mp q.2
        ⟨src (Classical.choose hex),
          Finset.mem_image.mpr ⟨Classical.choose hex, (Classical.choose_spec hex).1, rfl⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        let hex₁ : ∃ x ∈ A, src x = p.1 := Finset.mem_image.mp p.2
        set x₁ := Classical.choose hex₁
        have hx₁A : x₁ ∈ A := (Classical.choose_spec hex₁).1
        have hx₁S : src x₁ = p.1 := (Classical.choose_spec hex₁).2
        have hmemT : dst x₁ ∈ T := Finset.mem_image.mpr ⟨x₁, hx₁A, rfl⟩
        let hex₂ : ∃ y ∈ A, dst y = dst x₁ := Finset.mem_image.mp hmemT
        set x₂ := Classical.choose hex₂
        have hx₂A : x₂ ∈ A := (Classical.choose_spec hex₂).1
        have hx₂T : dst x₂ = dst x₁ := (Classical.choose_spec hex₂).2
        have heq : x₂ = x₁ := hdst x₂ x₁ (Finset.mem_filter.mp hx₂A).2
          (Finset.mem_filter.mp hx₁A).2 hx₂T
        change src x₂ = p.1
        rw [heq, hx₁S]
      right_inv := fun q => by
        apply Subtype.ext
        let hex₁ : ∃ x ∈ A, dst x = q.1 := Finset.mem_image.mp q.2
        set x₁ := Classical.choose hex₁
        have hx₁A : x₁ ∈ A := (Classical.choose_spec hex₁).1
        have hx₁T : dst x₁ = q.1 := (Classical.choose_spec hex₁).2
        have hmemS : src x₁ ∈ S := Finset.mem_image.mpr ⟨x₁, hx₁A, rfl⟩
        let hex₂ : ∃ y ∈ A, src y = src x₁ := Finset.mem_image.mp hmemS
        set x₂ := Classical.choose hex₂
        have hx₂A : x₂ ∈ A := (Classical.choose_spec hex₂).1
        have hx₂S : src x₂ = src x₁ := (Classical.choose_spec hex₂).2
        have heq : x₂ = x₁ := hsrc x₂ x₁ (Finset.mem_filter.mp hx₂A).2
          (Finset.mem_filter.mp hx₁A).2 hx₂S
        change dst x₂ = q.1
        rw [heq, hx₁T] }
  exact (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr eST eComp).trans
    (Equiv.sumCompl (· ∈ T)))

/-- `extendPartialPerm` maps `src x` to `dst x` for every `x` with `P x = true`. -/
theorem extendPartialPerm_apply {L : ℕ} {D : Type*} [Fintype D]
    (P : D → Bool) (src dst : D → Coord3D L)
    (hsrc : ∀ a b, P a = true → P b = true → src a = src b → a = b)
    (hdst : ∀ a b, P a = true → P b = true → dst a = dst b → a = b)
    (x : D) (hx : P x = true) :
    extendPartialPerm P src dst hsrc hdst (src x) = dst x := by
  classical
  have hmem : src x ∈ (Finset.univ.filter (fun y => P y = true)).image src :=
    Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩
  dsimp only [extendPartialPerm, Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_pos hmem]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  set y := Classical.choose (Finset.mem_image.mp hmem)
  have hyA : y ∈ Finset.univ.filter (fun z => P z = true) :=
    (Classical.choose_spec (Finset.mem_image.mp hmem)).1
  have hyS : src y = src x := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
  have heq : y = x := hsrc y x (Finset.mem_filter.mp hyA).2 hx hyS
  change dst y = dst x
  rw [heq]

/-- Inverse property of `extendPartialPerm`: `π.symm (dst x) = src x` whenever `P x = true`. -/
theorem extendPartialPerm_symm_apply {L : ℕ} {D : Type*} [Fintype D]
    (P : D → Bool) (src dst : D → Coord3D L)
    (hsrc : ∀ a b, P a = true → P b = true → src a = src b → a = b)
    (hdst : ∀ a b, P a = true → P b = true → dst a = dst b → a = b)
    (x : D) (hx : P x = true) :
    (extendPartialPerm P src dst hsrc hdst).symm (dst x) = src x := by
  rw [Equiv.symm_apply_eq]
  exact (extendPartialPerm_apply P src dst hsrc hdst x hx).symm

/-! ### Recursive 3-D Mesh Box Geometry (`mazeBoxSide`, `portalPos`, `wsPos`, `mazeVoxelPos`) -/

/-- Recursive 3-D mesh side length for a level-`r` subcube (`2^r × 2^r × 2^r` voxels) parameterized
by `c ∈ [4, 9/2]`: `H_0 = 8` and `H_{r+1} = 2 * H_r + algASide (c / 2) (unionCount r)`. -/
@[expose] noncomputable def mazeBoxSide (c : ℝ) : ℕ → ℕ
  | 0 => 8
  | r + 1 => 2 * mazeBoxSide c r + algASide (c / 2) (unionCount r)

/-- Base-level box side length `mazeBoxSide c 0 = 8`. -/
theorem mazeBoxSide_zero (c : ℝ) : mazeBoxSide c 0 = 8 := by rfl

/-- Recursive box side length `mazeBoxSide c (r + 1) = 2 * mazeBoxSide c r + algASide ...`. -/
theorem mazeBoxSide_succ (c : ℝ) (r : ℕ) :
    mazeBoxSide c (r + 1) = 2 * mazeBoxSide c r + algASide (c / 2) (unionCount r) := by rfl

/-- Positivity `8 ≤ mazeBoxSide c r` for all `r`. -/
theorem eight_le_mazeBoxSide (c : ℝ) : ∀ r, 8 ≤ mazeBoxSide c r
  | 0 => le_rfl
  | r + 1 => by
    rw [mazeBoxSide_succ]
    have := eight_le_mazeBoxSide c r
    omega

/-- `portalCount (r + 1) < unionCount r` for every `r : ℕ`. -/
theorem portalCount_succ_lt_unionCount (r : ℕ) : portalCount (r + 1) < unionCount r := by
  rw [unionCount_eq, portalCount_eq]
  have hpow : 4 ^ (r + 1) = 4 * 4 ^ r := by rw [pow_succ']
  omega

/-- Fit proof for the `2 × 2 × 2` child octant grid `[0, 2 * H_r)^3` inside `H_{r+1}^3`. -/
theorem childGridFit (c : ℝ) (r : ℕ) :
    0 + 2 * mazeBoxSide c r ≤ mazeBoxSide c (r + 1) ∧
    0 + 2 * mazeBoxSide c r ≤ mazeBoxSide c (r + 1) ∧
    0 + 2 * mazeBoxSide c r ≤ mazeBoxSide c (r + 1) := by
  rw [mazeBoxSide_succ]; omega

/-- Fit proof for the level-`(r + 1)` Algorithm A workspace at `(2 * H_r, 0, 0)`. -/
theorem wsFit (c : ℝ) (r : ℕ) :
    2 * mazeBoxSide c r + algASide (c / 2) (unionCount r) ≤ mazeBoxSide c (r + 1) ∧
    0 + algASide (c / 2) (unionCount r) ≤ mazeBoxSide c (r + 1) ∧
    0 + algASide (c / 2) (unionCount r) ≤ mazeBoxSide c (r + 1) := by
  rw [mazeBoxSide_succ]; omega

/-- Coordinate of local point `lp` inside child octant `oct` of the level-`(r + 1)` mesh. -/
@[expose] noncomputable def childGridPos (c : ℝ) (r : ℕ) (oct : Coord3D 2)
    (lp : Coord3D (mazeBoxSide c r)) : Coord3D (mazeBoxSide c (r + 1)) :=
  gridCoord3D 0 0 0 (childGridFit c r) oct lp

/-- Every child octant coordinate has `x < 2 * mazeBoxSide c r`. -/
theorem childGridPos_x_lt (c : ℝ) (r : ℕ) (oct : Coord3D 2)
    (lp : Coord3D (mazeBoxSide c r)) :
    (childGridPos c r oct lp).1.val < 2 * mazeBoxSide c r := by
  dsimp only [childGridPos]
  rw [gridCoord3D_fst_val]
  have ho : oct.1.val ≤ 1 := Nat.lt_succ_iff.mp oct.1.isLt
  have hlp := lp.1.isLt
  have hmul : oct.1.val * mazeBoxSide c r ≤ mazeBoxSide c r := by
    simpa using Nat.mul_le_mul_right (mazeBoxSide c r) ho
  omega

/-- Injectivity of `childGridPos c r` in `(oct, lp)`. -/
theorem childGridPos_injective (c : ℝ) (r : ℕ) :
    Function.Injective (fun p : Coord3D 2 × Coord3D (mazeBoxSide c r) =>
      childGridPos c r p.1 p.2) := by
  rintro ⟨oct₁, lp₁⟩ ⟨oct₂, lp₂⟩ h
  have hH : 0 < mazeBoxSide c r := lt_of_lt_of_le (by decide) (eight_le_mazeBoxSide c r)
  dsimp only [childGridPos] at h
  have hx : oct₁.1.val * mazeBoxSide c r + lp₁.1.val =
      oct₂.1.val * mazeBoxSide c r + lp₂.1.val := by
    simpa only [gridCoord3D_fst_val, zero_add] using
      congrArg (fun q : Coord3D (mazeBoxSide c (r + 1)) => q.1.val) h
  have hy : oct₁.2.1.val * mazeBoxSide c r + lp₁.2.1.val =
      oct₂.2.1.val * mazeBoxSide c r + lp₂.2.1.val := by
    simpa only [gridCoord3D_snd_fst_val, zero_add] using
      congrArg (fun q : Coord3D (mazeBoxSide c (r + 1)) => q.2.1.val) h
  have hz : oct₁.2.2.val * mazeBoxSide c r + lp₁.2.2.val =
      oct₂.2.2.val * mazeBoxSide c r + lp₂.2.2.val := by
    simpa only [gridCoord3D_snd_snd_val, zero_add] using
      congrArg (fun q : Coord3D (mazeBoxSide c (r + 1)) => q.2.2.val) h
  have hdiv : ∀ (a₁ a₂ b₁ b₂ : ℕ), b₁ < mazeBoxSide c r → b₂ < mazeBoxSide c r →
      a₁ * mazeBoxSide c r + b₁ = a₂ * mazeBoxSide c r + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ a₂ b₁ b₂ hb₁ hb₂ heq
    have hd := congrArg (· / mazeBoxSide c r) heq
    have hm := congrArg (· % mazeBoxSide c r) heq
    rw [Nat.add_comm _ b₁, Nat.add_mul_div_right _ _ hH, Nat.div_eq_of_lt hb₁, zero_add,
      Nat.add_comm _ b₂, Nat.add_mul_div_right _ _ hH, Nat.div_eq_of_lt hb₂, zero_add] at hd
    rw [Nat.add_comm _ b₁, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb₁,
      Nat.add_comm _ b₂, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb₂] at hm
    exact ⟨hd, hm⟩
  have ⟨hx1, hx2⟩ := hdiv _ _ _ _ lp₁.1.isLt lp₂.1.isLt hx
  have ⟨hy1, hy2⟩ := hdiv _ _ _ _ lp₁.2.1.isLt lp₂.2.1.isLt hy
  have ⟨hz1, hz2⟩ := hdiv _ _ _ _ lp₁.2.2.isLt lp₂.2.2.isLt hz
  exact Prod.ext
    (Prod.ext (Fin.ext hx1) (Prod.ext (Fin.ext hy1) (Fin.ext hz1)))
    (Prod.ext (Fin.ext hx2) (Prod.ext (Fin.ext hy2) (Fin.ext hz2)))

/-- Coordinate of union-portal pair `(u₁, u₂)` inside level `r + 1`'s Algorithm A workspace. -/
@[expose] noncomputable def wsPos (c : ℝ) (r : ℕ) (uv : UnionPortal r × UnionPortal r) :
    Coord3D (mazeBoxSide c (r + 1)) :=
  shiftCoord3D (2 * mazeBoxSide c r) 0 0 (wsFit c r) (algAPos (c / 2) (unionCount r) uv)

/-- Every workspace coordinate has `2 * mazeBoxSide c r ≤ x` (disjoint from all 8 child boxes). -/
theorem wsPos_x_ge (c : ℝ) (r : ℕ) (uv : UnionPortal r × UnionPortal r) :
    2 * mazeBoxSide c r ≤ (wsPos c r uv).1.val := by
  dsimp only [wsPos]
  rw [shiftCoord3D_fst_val]
  omega

/-- Injectivity of `wsPos c r`. -/
theorem wsPos_injective (c : ℝ) (r : ℕ) : Function.Injective (wsPos c r) := by
  intro uv₁ uv₂ h
  dsimp only [wsPos] at h
  have hx := congrArg (fun p : Coord3D (mazeBoxSide c (r + 1)) => p.1.val) h
  have hy := congrArg (fun p : Coord3D (mazeBoxSide c (r + 1)) => p.2.1.val) h
  have hz := congrArg (fun p : Coord3D (mazeBoxSide c (r + 1)) => p.2.2.val) h
  simp only [shiftCoord3D_fst_val, shiftCoord3D_snd_fst_val, shiftCoord3D_snd_snd_val] at hx hy hz
  have hap : algAPos (c / 2) (unionCount r) uv₁ = algAPos (c / 2) (unionCount r) uv₂ :=
    Prod.ext (Fin.ext (by omega))
      (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  exact algAPos_injective (c / 2) (unionCount r) hap

/-- Coordinate of portal-interface entry `(p₁, p₂) : Portal r × Portal r` inside the level-`r`
mesh box `Coord3D (mazeBoxSide c r)`. -/
noncomputable def portalPos (c : ℝ) : (r : ℕ) → Portal r × Portal r → Coord3D (mazeBoxSide c r)
  | 0, (p₁, p₂) => (⟨p₁.val, p₁.isLt⟩, ⟨p₂.val, p₂.isLt⟩, ⟨0, by rw [mazeBoxSide_zero]; decide⟩)
  | r + 1, (p₁, p₂) =>
    wsPos c r
      (⟨p₁.val, lt_trans p₁.isLt (portalCount_succ_lt_unionCount r)⟩,
       ⟨p₂.val, lt_trans p₂.isLt (portalCount_succ_lt_unionCount r)⟩)

/-- Every level-`(r + 1)` portal-interface coordinate lies in the `x ≥ 2 * H_r` workspace region. -/
theorem portalPos_succ_x_ge (c : ℝ) (r : ℕ) (pp : Portal (r + 1) × Portal (r + 1)) :
    2 * mazeBoxSide c r ≤ (portalPos c (r + 1) pp).1.val :=
  wsPos_x_ge c r _

/-- Injectivity of `portalPos c r` for every `r`. -/
theorem portalPos_injective (c : ℝ) : ∀ r, Function.Injective (portalPos c r)
  | 0 => by
    rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ h
    dsimp only [portalPos] at h
    exact Prod.ext (Fin.ext (congrArg (fun x : Coord3D 8 => x.1.val) h))
      (Fin.ext (congrArg (fun x : Coord3D 8 => x.2.1.val) h))
  | r + 1 => by
    rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ h
    have hws := wsPos_injective c r h
    exact Prod.ext (Fin.ext (congrArg (fun x : UnionPortal r × UnionPortal r => x.1.val) hws))
      (Fin.ext (congrArg (fun x : UnionPortal r × UnionPortal r => x.2.val) hws))

/-- Coordinate of child `oct`'s portal-interface entry `(q₁, q₂)` inside the level-`(r + 1)` box. -/
@[expose] noncomputable def childPortalPos (c : ℝ) (r : ℕ) (oct : Coord3D 2)
    (qq : Portal r × Portal r) : Coord3D (mazeBoxSide c (r + 1)) :=
  childGridPos c r oct (portalPos c r qq)

/-- Injectivity of `childPortalPos c r oct` for fixed child `oct`. -/
theorem childPortalPos_injective (c : ℝ) (r : ℕ) (oct : Coord3D 2) :
    Function.Injective (childPortalPos c r oct) := fun a b h =>
  portalPos_injective c r
    (Prod.mk.inj (childGridPos_injective c r (a₁ := (oct, portalPos c r a))
      (a₂ := (oct, portalPos c r b)) h)).2

/-- Recursive coordinate embedding of every voxel `Coord3D (2 ^ r)` into `Coord3D (mazeBoxSide c r)`
(placed at `(0, 0, 0)` of its level-0 leaf box). -/
noncomputable def mazeVoxelPos (c : ℝ) : (r : ℕ) → Coord3D (2 ^ r) → Coord3D (mazeBoxSide c r)
  | 0, _ =>
    (⟨0, by rw [mazeBoxSide_zero]; decide⟩,
     ⟨0, by rw [mazeBoxSide_zero]; decide⟩,
     ⟨0, by rw [mazeBoxSide_zero]; decide⟩)
  | r + 1, v =>
    have h2 : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    let oct : Coord3D 2 :=
      (⟨v.1.val / 2 ^ r, Nat.div_lt_of_lt_mul (by have := v.1.isLt; omega)⟩,
       ⟨v.2.1.val / 2 ^ r, Nat.div_lt_of_lt_mul (by have := v.2.1.isLt; omega)⟩,
       ⟨v.2.2.val / 2 ^ r, Nat.div_lt_of_lt_mul (by have := v.2.2.isLt; omega)⟩)
    let lv : Coord3D (2 ^ r) :=
      (⟨v.1.val % 2 ^ r, Nat.mod_lt _ h2⟩,
       ⟨v.2.1.val % 2 ^ r, Nat.mod_lt _ h2⟩,
       ⟨v.2.2.val % 2 ^ r, Nat.mod_lt _ h2⟩)
    childGridPos c r oct (mazeVoxelPos c r lv)

/-- Injectivity of `mazeVoxelPos c r` for every `r`. -/
theorem mazeVoxelPos_injective (c : ℝ) : ∀ r, Function.Injective (mazeVoxelPos c r)
  | 0 => by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ _
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  | r + 1 => by
    intro v₁ v₂ h
    dsimp only [mazeVoxelPos] at h
    have hcg := childGridPos_injective c r (a₁ := (_, _)) (a₂ := (_, _)) h
    have hoct := (Prod.mk.inj hcg).1
    have hlv := mazeVoxelPos_injective c r (Prod.mk.inj hcg).2
    have hdx : v₁.1.val / 2 ^ r = v₂.1.val / 2 ^ r :=
      congrArg (fun p : Coord3D 2 => p.1.val) hoct
    have hdy : v₁.2.1.val / 2 ^ r = v₂.2.1.val / 2 ^ r :=
      congrArg (fun p : Coord3D 2 => p.2.1.val) hoct
    have hdz : v₁.2.2.val / 2 ^ r = v₂.2.2.val / 2 ^ r :=
      congrArg (fun p : Coord3D 2 => p.2.2.val) hoct
    have hmx : v₁.1.val % 2 ^ r = v₂.1.val % 2 ^ r :=
      congrArg (fun p : Coord3D (2 ^ r) => p.1.val) hlv
    have hmy : v₁.2.1.val % 2 ^ r = v₂.2.1.val % 2 ^ r :=
      congrArg (fun p : Coord3D (2 ^ r) => p.2.1.val) hlv
    have hmz : v₁.2.2.val % 2 ^ r = v₂.2.2.val % 2 ^ r :=
      congrArg (fun p : Coord3D (2 ^ r) => p.2.2.val) hlv
    exact Prod.ext
      (Fin.ext (by rw [← Nat.div_add_mod v₁.1.val (2 ^ r), ← Nat.div_add_mod v₂.1.val (2 ^ r),
        hdx, hmx]))
      (Prod.ext
        (Fin.ext (by rw [← Nat.div_add_mod v₁.2.1.val (2 ^ r), ← Nat.div_add_mod v₂.2.1.val (2 ^ r),
          hdy, hmy]))
        (Fin.ext (by rw [← Nat.div_add_mod v₁.2.2.val (2 ^ r), ← Nat.div_add_mod v₂.2.2.val (2 ^ r),
          hdz, hmz])))

/-- Static inverse lookup of `wsPos c r`: returns `some (u₁, u₂)` iff `p = wsPos c r (u₁, u₂)`. -/
noncomputable def wsLookup (c : ℝ) (r : ℕ) (p : Coord3D (mazeBoxSide c (r + 1))) :
    Option (UnionPortal r × UnionPortal r) := by
  classical
  exact if h : ∃ uv, wsPos c r uv = p then some (Classical.choose h) else none

/-- `wsLookup c r (wsPos c r uv) = some uv`. -/
theorem wsLookup_wsPos (c : ℝ) (r : ℕ) (uv : UnionPortal r × UnionPortal r) :
    wsLookup c r (wsPos c r uv) = some uv := by
  classical
  have hex : ∃ x, wsPos c r x = wsPos c r uv := ⟨uv, rfl⟩
  dsimp only [wsLookup]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg some (wsPos_injective c r (Classical.choose_spec hex))

/-- `wsLookup c r p = none` on every child-octant processor (`p.1.val < 2 * H_r`). -/
theorem wsLookup_of_x_lt (c : ℝ) (r : ℕ) {p : Coord3D (mazeBoxSide c (r + 1))}
    (hx : p.1.val < 2 * mazeBoxSide c r) : wsLookup c r p = none := by
  classical
  have hnex : ¬ ∃ x, wsPos c r x = p := by
    rintro ⟨x, rfl⟩
    have := wsPos_x_ge c r x
    omega
  dsimp only [wsLookup]
  simp only [hnex, dite_false]

/-- Static inverse lookup of `portalPos c r`. -/
noncomputable def portalLookup (c : ℝ) (r : ℕ) (p : Coord3D (mazeBoxSide c r)) :
    Option (Portal r × Portal r) := by
  classical
  exact if h : ∃ pp, portalPos c r pp = p then some (Classical.choose h) else none

/-- `portalLookup c r (portalPos c r pp) = some pp`. -/
theorem portalLookup_portalPos (c : ℝ) (r : ℕ) (pp : Portal r × Portal r) :
    portalLookup c r (portalPos c r pp) = some pp := by
  classical
  have hex : ∃ x, portalPos c r x = portalPos c r pp := ⟨pp, rfl⟩
  dsimp only [portalLookup]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg some (portalPos_injective c r (Classical.choose_spec hex))

/-- `portalLookup c (r + 1) p = none` on every child-octant processor (`p.1.val < 2 * H_r`). -/
theorem portalLookup_succ_of_x_lt (c : ℝ) (r : ℕ) {p : Coord3D (mazeBoxSide c (r + 1))}
    (hx : p.1.val < 2 * mazeBoxSide c r) : portalLookup c (r + 1) p = none := by
  classical
  have hnex : ¬ ∃ x, portalPos c (r + 1) x = p := by
    rintro ⟨x, rfl⟩
    have := portalPos_succ_x_ge c r x
    omega
  dsimp only [portalLookup]
  simp only [hnex, dite_false]

/-! ### Disjointness of `parentCandPortals` and Indexed Candidate Access -/

/-- The `k`-th candidate union portal of `p : Portal (r + 1)` (`k : Fin 8`). -/
@[expose] def candAt (r : ℕ) (p : Portal (r + 1)) (k : Fin 8) : Option (UnionPortal r) :=
  (parentCandPortals r p)[k.val]?

/-- `(parentCandPortals r p).length ≤ 8` and is always positive (`1` or `8`). -/
theorem parentCandPortals_length_bounds (r : ℕ) (p : Portal (r + 1)) :
    0 < (parentCandPortals r p).length ∧ (parentCandPortals r p).length ≤ 8 := by
  rw [parentCandPortals_eq]
  split_ifs <;> simp

/-- Membership in `parentCandPortals r p` is equivalent to `∃ k : Fin 8, candAt r p k = some u`. -/
theorem mem_parentCandPortals_iff_candAt (r : ℕ) (p : Portal (r + 1)) (u : UnionPortal r) :
    u ∈ parentCandPortals r p ↔ ∃ k : Fin 8, candAt r p k = some u := by
  constructor
  · intro hmem
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hi8 : i < 8 := lt_of_lt_of_le hi (parentCandPortals_length_bounds r p).2
    refine ⟨⟨i, hi8⟩, ?_⟩
    dsimp only [candAt]
    rw [List.getElem?_eq_getElem hi, hget]
  · rintro ⟨k, hk⟩
    dsimp only [candAt] at hk
    exact List.mem_of_getElem? hk

/-- Distinct parent portals `p₁ ≠ p₂ : Portal (r + 1)` have disjoint `parentCandPortals` lists. -/
theorem parentCandPortals_disjoint (r : ℕ) {p₁ p₂ : Portal (r + 1)} {u : UnionPortal r}
    (h₁ : u ∈ parentCandPortals r p₁) (h₂ : u ∈ parentCandPortals r p₂) : p₁ = p₂ := by
  have huc : ∀ (p : Portal (r + 1)), u ∈ parentCandPortals r p →
      (p.val < 6 * 4 ^ (r + 1) ∧ u = parentFaceToUnion r p ∧ (unionChild u).val < 6 * 4 ^ r) ∨
      (p.val = 6 * 4 ^ (r + 1) ∧ (unionChild u).val = 6 * 4 ^ r) ∨
      (p.val = 6 * 4 ^ (r + 1) + 1 ∧ (unionChild u).val = 6 * 4 ^ r + 1) := by
    intro p hp
    rw [parentCandPortals_eq] at hp
    by_cases hlt : p.val < 6 * 4 ^ (r + 1)
    · simp only [hlt, ite_true, List.mem_singleton] at hp
      exact Or.inl ⟨hlt, hp, hp ▸ parentFaceToUnion_child_lt r hlt⟩
    · simp only [hlt, ite_false] at hp
      by_cases heq : p.val = 6 * 4 ^ (r + 1)
      · simp only [heq, ite_true, List.mem_map, List.mem_finRange, true_and] at hp
        obtain ⟨idx, hidx⟩ := hp
        exact Or.inr (Or.inl ⟨heq, by rw [← hidx, unionChild_mkUnionPortal]; rfl⟩)
      · simp only [heq, ite_false, List.mem_map, List.mem_finRange, true_and] at hp
        obtain ⟨idx, hidx⟩ := hp
        have hp_val : p.val = 6 * 4 ^ (r + 1) + 1 := by
          have := p.isLt; have hpc := portalCount_eq (r + 1); omega
        exact Or.inr (Or.inr ⟨hp_val, by rw [← hidx, unionChild_mkUnionPortal]; rfl⟩)
  rcases huc p₁ h₁ with ⟨hlt₁, hu₁, hc₁⟩ | ⟨heq₁, hc₁⟩ | ⟨heq₁, hc₁⟩ <;>
  rcases huc p₂ h₂ with ⟨hlt₂, hu₂, hc₂⟩ | ⟨heq₂, hc₂⟩ | ⟨heq₂, hc₂⟩
  · exact parentFaceToUnion_inj r hlt₁ hlt₂ (hu₁.symm.trans hu₂)
  · omega
  · omega
  · omega
  · exact Fin.ext (heq₁.trans heq₂.symm)
  · omega
  · omega
  · omega
  · exact Fin.ext (heq₁.trans heq₂.symm)

/-! ### `O(1)`-Register `MazeState`, Static Transfers, and Workspace Matrix Operations -/

/-- Routing packet moved across processors by oblivious `Mesh3D.routePerm3D` passes. -/
abbrev RoutePacket : Type := MazeWeight × Bool × Bool × Bool

/-- Local `O(1)`-register processor state for the synchronous 3-D mesh maze solver. -/
@[ext] structure MazeState where
  /-- Leaf input: whether this voxel is white (passable). -/
  isWhite : Bool
  /-- Leaf input: whether this voxel is the start voxel `M.start`. -/
  isStart : Bool
  /-- Leaf input: whether this voxel is the finish voxel `M.finish`. -/
  isFinish : Bool
  /-- Leaf output: whether this voxel is marked on the computed shortest path. -/
  marked : Bool
  /-- Level-`r` portal shortest distance stored at `portalPos c r (p₁, p₂)`. -/
  portalDist : MazeWeight
  /-- Level-`r` portal activity bit stored at diagonal `portalPos c r (p₁, p₁)`. -/
  portalActRow : Bool
  /-- Level-`r` top-down active-pair bit stored at `portalPos c r (p₁, p₂)`. -/
  portalActivePair : Bool
  /-- Workspace gathered intra-octant child distance at `wsPos c r (u₁, u₂)`. -/
  wsChildDist : MazeWeight
  /-- Workspace gathered diagonal portal activity bit at `wsPos c r (u, u)`. -/
  wsDiagAct : Bool
  /-- Workspace row-broadcast activity bit `act u₁` at `wsPos c r (u₁, u₂)`. -/
  wsActRow : Bool
  /-- Workspace column-broadcast activity bit `act u₂` at `wsPos c r (u₁, u₂)`. -/
  wsActCol : Bool
  /-- Workspace saved all-pairs union shortest distance `DU u₁ u₂`. -/
  wsUnionDist : MazeWeight
  /-- Workspace top-down active-pair bit `S u₁ u₂`. -/
  wsActive : Bool
  /-- Workspace halving midpoint `midMatrix DU s u₁ u₂`. -/
  wsMid : Option (ℕ × ℕ)
  /-- First workspace scratch bit for halving and inter-octant matmuls. -/
  wsBitL : Bool
  /-- Second workspace scratch bit for halving and inter-octant matmuls. -/
  wsBitR : Bool
  /-- Workspace child active-pair bit prepared for scatter to children. -/
  wsChildAct : Bool
  /-- Algorithm A scratch register bank for `MazeWeight` (`algARepeatSquare`). -/
  algW : Fin 60 → Option MazeWeight
  /-- Algorithm A scratch register bank for `Option (ℕ × ℕ)` (Matmul 1). -/
  algM : Fin 60 → Option (Option (ℕ × ℕ))
  /-- Algorithm A scratch register bank for `Bool × Option ℕ` (Matmuls 2, 3 & broadcasts). -/
  algB : Fin 60 → Option (Bool × Option ℕ)
  /-- Oblivious routing slot moved by `Mesh3D.routePerm3D`. -/
  routeSlot : RoutePacket

/-- Default blank processor state with booleans `false`, distances `0` (`∞`), and empty banks. -/
def MazeState.blank : MazeState where
  isWhite := false
  isStart := false
  isFinish := false
  marked := false
  portalDist := 0
  portalActRow := false
  portalActivePair := false
  wsChildDist := 0
  wsDiagAct := false
  wsActRow := false
  wsActCol := false
  wsUnionDist := 0
  wsActive := false
  wsMid := none
  wsBitL := false
  wsBitR := false
  wsChildAct := false
  algW := fun _ => none
  algM := fun _ => none
  algB := fun _ => none
  routeSlot := (0, false, false, false)

/-- Static oblivious partial-permutation transfer on `Mesh3D L MazeState`:
1. Loads `read p (cfg p)` into `routeSlot` at every processor `p` (1 local step).
2. Moves `routeSlot` along `extendPartialPerm P src dst hsrc hdst` (`14 * L` steps).
3. At each `dst x` (`P x = true`), applies `write x s s.routeSlot` (1 local step), leaving all
   other processors untouched outside `routeSlot`. -/
noncomputable def routeTransfer {L : ℕ} {D : Type*} [Fintype D]
    (P : D → Bool) (src dst : D → Coord3D L)
    (hsrc : ∀ a b, P a = true → P b = true → src a = src b → a = b)
    (hdst : ∀ a b, P a = true → P b = true → dst a = dst b → a = b)
    (read : Coord3D L → MazeState → RoutePacket)
    (write : D → MazeState → RoutePacket → MazeState) : Mesh3D L MazeState :=
  let π := extendPartialPerm P src dst hsrc hdst
  let stepLoad : Mesh3D L MazeState :=
    Mesh3D.localStep fun p s => { s with routeSlot := read p s }
  let stepRoute : Mesh3D L MazeState :=
    (Mesh3D.routePerm3D (State := RoutePacket) π).liftLens
      (·.routeSlot) (fun s v => { s with routeSlot := v })
  let stepWrite : Mesh3D L MazeState := by
    classical
    exact Mesh3D.localStep fun p s =>
      if h : ∃ x : D, P x = true ∧ dst x = p then
        write (Classical.choose h) s s.routeSlot
      else s
  (stepLoad.seq stepRoute).seq stepWrite

/-- Exact step count `14 * L + 2` of `routeTransfer`. -/
@[simp] theorem steps_routeTransfer {L : ℕ} {D : Type*} [Fintype D]
    (P : D → Bool) (src dst : D → Coord3D L)
    (hsrc : ∀ a b, P a = true → P b = true → src a = src b → a = b)
    (hdst : ∀ a b, P a = true → P b = true → dst a = dst b → a = b)
    (read : Coord3D L → MazeState → RoutePacket)
    (write : D → MazeState → RoutePacket → MazeState) :
    (routeTransfer P src dst hsrc hdst read write).steps = 14 * L + 2 := by
  dsimp only [routeTransfer]
  simp only [Mesh3D.steps_seq, Mesh3D.steps_localStep, Mesh3D.steps_liftLens,
    Mesh3D.steps_routePerm3D]
  ring

/-- Execution semantics of `routeTransfer`:
- At every `dst x` with `P x = true`, applies `write x { cfg (dst x) with routeSlot := ... }
  (read (src x) (cfg (src x)))`.
- At every `p` not in `{ dst x | P x = true }`, preserves every field except `routeSlot`. -/
theorem run_routeTransfer {L : ℕ} {D : Type*} [Fintype D]
    (P : D → Bool) (src dst : D → Coord3D L)
    (hsrc : ∀ a b, P a = true → P b = true → src a = src b → a = b)
    (hdst : ∀ a b, P a = true → P b = true → dst a = dst b → a = b)
    (read : Coord3D L → MazeState → RoutePacket)
    (write : D → MazeState → RoutePacket → MazeState)
    (cfg : Coord3D L → MazeState) :
    (∀ x : D, P x = true →
      (routeTransfer P src dst hsrc hdst read write).run cfg (dst x) =
        write x { cfg (dst x) with routeSlot := read (src x) (cfg (src x)) }
          (read (src x) (cfg (src x)))) ∧
    (∀ p : Coord3D L, (∀ x : D, P x = true → dst x ≠ p) →
      (routeTransfer P src dst hsrc hdst read write).run cfg p =
        { cfg p with
          routeSlot := read ((extendPartialPerm P src dst hsrc hdst).symm p)
            (cfg ((extendPartialPerm P src dst hsrc hdst).symm p)) }) := by
  classical
  dsimp only [routeTransfer]
  simp only [Mesh3D.run_seq, Mesh3D.run_localStep]
  have hmid : ∀ q : Coord3D L,
      ((Mesh3D.routePerm3D (State := RoutePacket)
        (extendPartialPerm P src dst hsrc hdst)).liftLens
          (·.routeSlot) (fun s v => { s with routeSlot := v })).run
        (fun r => { cfg r with routeSlot := read r (cfg r) }) q =
      { cfg q with
        routeSlot := read ((extendPartialPerm P src dst hsrc hdst).symm q)
          (cfg ((extendPartialPerm P src dst hsrc hdst).symm q)) } := fun q => by
    rw [Mesh3D.run_liftLens (fun s : MazeState => s.routeSlot)
      (fun (s : MazeState) (v : RoutePacket) => { s with routeSlot := v })
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl), Mesh3D.run_routePerm3D]
  constructor
  · intro x hx
    rw [hmid (dst x)]
    have hex : ∃ y : D, P y = true ∧ dst y = dst x := ⟨x, hx, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hy : Classical.choose hex = x :=
      hdst _ _ (Classical.choose_spec hex).1 hx (Classical.choose_spec hex).2
    rw [hy, extendPartialPerm_symm_apply P src dst hsrc hdst x hx]
  · intro p hp
    rw [hmid p]
    have hnex : ¬ ∃ y : D, P y = true ∧ dst y = p := by
      rintro ⟨y, hy, hdy⟩
      exact hp y hy hdy
    simp only [hnex, dite_false]

/-- Embed an `AlgebraicMesh3D` program over carrier `β` into level `r + 1`'s workspace
`[2 * H_r, 2 * H_r + S_{r+1}) × [0, S_{r+1}) × [0, S_{r+1})`, modifying ONLY the register bank
`(get, set)` inside the workspace. -/
noncomputable def embedWsAlg {β : Type*} (c : ℝ) (r : ℕ)
    (get : MazeState → Fin 60 → Option β)
    (set : MazeState → (Fin 60 → Option β) → MazeState)
    (opAdd opMul : β → β → β)
    (P : AlgebraicMesh3D (algASide (c / 2) (unionCount r)) 60 9) :
    Mesh3D (mazeBoxSide c (r + 1)) MazeState :=
  (Mesh3D.embedBlock (L := mazeBoxSide c (r + 1)) (2 * mazeBoxSide c r) 0 0
    (P.toMesh3D opAdd opMul)).liftLens get set

/-- Step count of `embedWsAlg`. -/
@[simp] theorem steps_embedWsAlg {β : Type*} (c : ℝ) (r : ℕ)
    (get : MazeState → Fin 60 → Option β)
    (set : MazeState → (Fin 60 → Option β) → MazeState)
    (opAdd opMul : β → β → β)
    (P : AlgebraicMesh3D (algASide (c / 2) (unionCount r)) 60 9) :
    (embedWsAlg c r get set opAdd opMul P).steps = P.steps := by
  dsimp only [embedWsAlg]
  rw [Mesh3D.steps_liftLens, Mesh3D.steps_embedBlock, AlgebraicMesh3D.steps_toMesh3D]

/-- Execution semantics of `embedWsAlg`:
- Inside the workspace (`shiftCoord3D (2 * H_r) 0 0 (wsFit c r) lp`), updates ONLY the `(get, set)`
  bank according to `P.toMesh3D opAdd opMul`.
- Outside the workspace (in particular for all child coordinates `x < 2 * H_r`), leaves the entire
  `MazeState` unchanged! -/
theorem run_embedWsAlg {β : Type*} (c : ℝ) (r : ℕ)
    (get : MazeState → Fin 60 → Option β)
    (set : MazeState → (Fin 60 → Option β) → MazeState)
    (hget : ∀ s x, get (set s x) = x)
    (hset : ∀ s x y, set (set s x) y = set s y)
    (hid : ∀ s, set s (get s) = s)
    (opAdd opMul : β → β → β)
    (P : AlgebraicMesh3D (algASide (c / 2) (unionCount r)) 60 9)
    (cfg : Coord3D (mazeBoxSide c (r + 1)) → MazeState) :
    (∀ lp : Coord3D (algASide (c / 2) (unionCount r)),
      (embedWsAlg c r get set opAdd opMul P).run cfg
          (shiftCoord3D (2 * mazeBoxSide c r) 0 0 (wsFit c r) lp) =
        set (cfg (shiftCoord3D (2 * mazeBoxSide c r) 0 0 (wsFit c r) lp))
          ((P.toMesh3D opAdd opMul).run
            (fun q => get (cfg (shiftCoord3D (2 * mazeBoxSide c r) 0 0 (wsFit c r) q))) lp)) ∧
    (∀ p : Coord3D (mazeBoxSide c (r + 1)), p.1.val < 2 * mazeBoxSide c r →
      (embedWsAlg c r get set opAdd opMul P).run cfg p = cfg p) := by
  have hblk := Mesh3D.runSteps_embedBlock (2 * mazeBoxSide c r) 0 0 (wsFit c r)
    (P.toMesh3D opAdd opMul) P.steps (fun q => get (cfg q))
  constructor
  · intro lp
    dsimp only [embedWsAlg]
    rw [Mesh3D.run_liftLens get set hget hset hid]
    congr 1
    rw [Mesh3D.run_eq_runSteps, Mesh3D.run_eq_runSteps, Mesh3D.steps_embedBlock,
      AlgebraicMesh3D.steps_toMesh3D]
    exact hblk.1 lp
  · intro p hx
    dsimp only [embedWsAlg]
    rw [Mesh3D.run_liftLens get set hget hset hid]
    have hout : (Mesh3D.embedBlock (L := mazeBoxSide c (r + 1)) (2 * mazeBoxSide c r) 0 0
        (P.toMesh3D opAdd opMul)).run (fun q => get (cfg q)) p = get (cfg p) := by
      rw [Mesh3D.run_eq_runSteps, Mesh3D.steps_embedBlock, AlgebraicMesh3D.steps_toMesh3D]
      exact hblk.2 p (by omega)
    rw [hout, hid]

/-- Helper: Boolean-OR semantics of `foldOpt bcastAdd` (for broadcast and inter-octant matmuls). -/
theorem foldOpt_bcastAdd_eq {n : ℕ} (hn : 0 < n) (f : Fin n → Bool × Option ℕ) :
    ∃ v, foldOpt bcastAdd (fun k => some (f k)) = some v ∧
      (v.1 = true ↔ ∃ k, (f k).1 = true) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨f 0, foldOpt_one bcastAdd _, ?_⟩
      constructor
      · intro h; exact ⟨0, h⟩
      · rintro ⟨k, hk⟩; rwa [Fin.eq_zero k] at hk
    | succ m =>
      obtain ⟨v, hv, hiff⟩ := ih (Nat.succ_pos m) (fun k => f k.castSucc)
      rw [foldOpt_succ, hv]
      refine ⟨bcastAdd v (f (Fin.last (m + 1))), rfl, ?_⟩
      simp only [bcastAdd_fst, Bool.or_eq_true, hiff]
      constructor
      · rintro (⟨k, hk⟩ | hlast)
        · exact ⟨k.castSucc, hk⟩
        · exact ⟨Fin.last (m + 1), hlast⟩
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · intro h; exact Or.inr h
        · intro h; exact Or.inl ⟨k', h⟩

/-! ### Base-Level (`r = 0`) Mesh Broadcast (Phase 1) -/

/-- One step shifting `routeSlot` in the `+x` direction (each `x > 0` copies from `xm`). -/
private def shiftPlusX8 : Mesh3D 8 MazeState where
  steps := 1
  trans := fun _ p s nbr =>
    if 0 < p.1.val then
      match nbr .xm with
      | some ns => { s with routeSlot := ns.routeSlot }
      | none => s
    else s

/-- One step shifting `routeSlot` in the `+y` direction (each `y > 0` copies from `ym`). -/
private def shiftPlusY8 : Mesh3D 8 MazeState where
  steps := 1
  trans := fun _ p s nbr =>
    if 0 < p.2.1.val then
      match nbr .ym with
      | some ns => { s with routeSlot := ns.routeSlot }
      | none => s
    else s

private theorem run_repeat_shiftPlusX8 (k : ℕ) (cfg : Coord3D 8 → MazeState)
    (p : Coord3D 8) :
    (shiftPlusX8.repeatProg k).run cfg p =
      if p.1.val ≤ k then
        { cfg p with routeSlot := (cfg (0, p.2.1, p.2.2)).routeSlot }
      else
        { cfg p with routeSlot := (cfg (⟨p.1.val - k, by omega⟩, p.2.1, p.2.2)).routeSlot } := by
  induction k generalizing p with
  | zero =>
    simp only [Mesh3D.run_repeatProg, Function.iterate_zero_apply, Nat.le_zero, Nat.sub_zero]
    split_ifs with h0
    · have hp : (0, p.2.1, p.2.2) = p := Prod.ext (Fin.ext h0.symm) rfl
      rw [hp]
    · rfl
  | succ k ih =>
    rw [Mesh3D.run_repeatProg, Function.iterate_succ_apply', ← Mesh3D.run_repeatProg]
    set prev := (shiftPlusX8.repeatProg k).run cfg
    change shiftPlusX8.trans 0 p (prev p) (fun d => (neighbor3D p d).map prev) = _
    dsimp only [shiftPlusX8]
    by_cases h0 : 0 < p.1.val
    · have hnbr : neighbor3D p .xm = some (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2) := by
        simp [h0]
      simp only [h0, ite_true, hnbr, Option.map_some]
      have hp1 : prev p = _ := ih p
      have hp2 : prev (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2) = _ :=
        ih (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2)
      rw [hp1, hp2]
      by_cases hle : p.1.val ≤ k + 1
      · have hle1 : p.1.val - 1 ≤ k := by omega
        simp only [hle, hle1, ite_true]
        split_ifs <;> rfl
      · have hle1 : ¬ (p.1.val - 1 ≤ k) := by omega
        have hle0 : ¬ (p.1.val ≤ k) := by omega
        simp only [hle, hle1, hle0, ite_false]
        have hsub : p.1.val - 1 - k = p.1.val - (k + 1) := by omega
        simp only [hsub]
    · have hp0 : p.1.val = 0 := by omega
      have hle : p.1.val ≤ k + 1 := by omega
      have hle0 : p.1.val ≤ k := by omega
      have hp1 : prev p = _ := ih p
      simp only [h0, ite_false, hp1, hle, hle0, ite_true]

private theorem run_repeat_shiftPlusY8 (k : ℕ) (cfg : Coord3D 8 → MazeState)
    (p : Coord3D 8) :
    (shiftPlusY8.repeatProg k).run cfg p =
      if p.2.1.val ≤ k then
        { cfg p with routeSlot := (cfg (p.1, 0, p.2.2)).routeSlot }
      else
        { cfg p with routeSlot := (cfg (p.1, ⟨p.2.1.val - k, by omega⟩, p.2.2)).routeSlot } := by
  induction k generalizing p with
  | zero =>
    simp only [Mesh3D.run_repeatProg, Function.iterate_zero_apply, Nat.le_zero, Nat.sub_zero]
    split_ifs with h0
    · have hp : (p.1, 0, p.2.2) = p := Prod.ext rfl (Prod.ext (Fin.ext h0.symm) rfl)
      rw [hp]
    · rfl
  | succ k ih =>
    rw [Mesh3D.run_repeatProg, Function.iterate_succ_apply', ← Mesh3D.run_repeatProg]
    set prev := (shiftPlusY8.repeatProg k).run cfg
    change shiftPlusY8.trans 0 p (prev p) (fun d => (neighbor3D p d).map prev) = _
    dsimp only [shiftPlusY8]
    by_cases h0 : 0 < p.2.1.val
    · have hnbr : neighbor3D p .ym = some (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2) := by
        simp [h0]
      simp only [h0, ite_true, hnbr, Option.map_some]
      have hp1 : prev p = _ := ih p
      have hp2 : prev (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2) = _ :=
        ih (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2)
      rw [hp1, hp2]
      by_cases hle : p.2.1.val ≤ k + 1
      · have hle1 : p.2.1.val - 1 ≤ k := by omega
        simp only [hle, hle1, ite_true]
        split_ifs <;> rfl
      · have hle1 : ¬ (p.2.1.val - 1 ≤ k) := by omega
        have hle0 : ¬ (p.2.1.val ≤ k) := by omega
        simp only [hle, hle1, hle0, ite_false]
        have hsub : p.2.1.val - 1 - k = p.2.1.val - (k + 1) := by omega
        simp only [hsub]
    · have hp0 : p.2.1.val = 0 := by omega
      have hle : p.2.1.val ≤ k + 1 := by omega
      have hle0 : p.2.1.val ≤ k := by omega
      have hp1 : prev p = _ := ih p
      simp only [h0, ite_false, hp1, hle, hle0, ite_true]

/-- Local activity predicate for a level-0 portal given the leaf voxel flags `(w, s, f)`. -/
@[expose] def basePortalAct (w s f : Bool) (p : Portal 0) : Bool :=
  if p.val < 6 then w else if p.val = 6 then s else f

/-- Level-0 (`r = 0`) Phase 1 program (`16` steps) broadcasting `(isWhite, isStart, isFinish)`
from `(0, 0, 0)` across the `z = 0` plane and computing `portalDist` and `portalActRow`. -/
def basePhase1 : Mesh3D 8 MazeState :=
  let stepLoad : Mesh3D 8 MazeState :=
    Mesh3D.localStep fun _ s => { s with routeSlot := (0, s.isWhite, s.isStart, s.isFinish) }
  let stepSet : Mesh3D 8 MazeState :=
    Mesh3D.localStep fun p s =>
      if p.2.2.val = 0 then
        let w := s.routeSlot.2.1
        let st := s.routeSlot.2.2.1
        let fi := s.routeSlot.2.2.2
        let a₁ := basePortalAct w st fi ⟨p.1.val, p.1.isLt⟩
        let a₂ := basePortalAct w st fi ⟨p.2.1.val, p.2.1.isLt⟩
        { s with
          portalDist := if a₁ && a₂ then mkMazeWeight 0 0 else 0
          portalActRow := a₁ }
      else s
  ((stepLoad.seq (shiftPlusX8.repeatProg 7)).seq (shiftPlusY8.repeatProg 7)).seq stepSet

/-- Exact step count `16` of `basePhase1`. -/
theorem steps_basePhase1 : basePhase1.steps = 16 := by
  dsimp only [basePhase1]
  simp only [Mesh3D.steps_seq, Mesh3D.steps_localStep, Mesh3D.steps_repeatProg]
  rfl

/-- Exact activity equivalence between `basePortalAct` and `portalVoxel` at level `0`. -/
theorem basePortalAct_eq {q : ℕ} (M : Maze3D (2 ^ q)) (ox oy oz : ℕ)
    (hfit : ox + 2 ^ 0 ≤ 2 ^ q ∧ oy + 2 ^ 0 ≤ 2 ^ q ∧ oz + 2 ^ 0 ≤ 2 ^ q) (p : Portal 0) :
    let v : Coord3D (2 ^ q) := (⟨ox, by omega⟩, ⟨oy, by omega⟩, ⟨oz, by omega⟩)
    basePortalAct (M.isWhite v) (decide (v = M.start)) (decide (v = M.finish)) p =
      (portalVoxel M 0 ox oy oz hfit p).isSome := by
  intro v
  rw [portalVoxel_zero_isSome M ox oy oz hfit p]
  rfl

/-- Execution semantics of `basePhase1` on `(p₁, p₂, 0) : Coord3D 8`. -/
theorem run_basePhase1 (cfg : Coord3D 8 → MazeState) (p₁ p₂ : Portal 0) :
    let w := (cfg (0, 0, 0)).isWhite
    let st := (cfg (0, 0, 0)).isStart
    let fi := (cfg (0, 0, 0)).isFinish
    let res := basePhase1.run cfg (⟨p₁.val, p₁.isLt⟩, ⟨p₂.val, p₂.isLt⟩, 0)
    res.portalDist = (if basePortalAct w st fi p₁ && basePortalAct w st fi p₂ then
      mkMazeWeight 0 0 else 0) ∧
    res.portalActRow = basePortalAct w st fi p₁ := by
  dsimp only [basePhase1]
  simp only [Mesh3D.run_seq, Mesh3D.run_localStep]
  have hy7 : p₂.val ≤ 7 := Nat.lt_succ_iff.mp p₂.isLt
  have hx7 : p₁.val ≤ 7 := Nat.lt_succ_iff.mp p₁.isLt
  have hrt : ((shiftPlusY8.repeatProg 7).run ((shiftPlusX8.repeatProg 7).run
      (fun r => { cfg r with routeSlot := (0, (cfg r).isWhite, (cfg r).isStart,
        (cfg r).isFinish) })) (⟨p₁.val, p₁.isLt⟩, ⟨p₂.val, p₂.isLt⟩, 0)).routeSlot =
      (0, (cfg (0, 0, 0)).isWhite, (cfg (0, 0, 0)).isStart, (cfg (0, 0, 0)).isFinish) := by
    rw [run_repeat_shiftPlusY8]
    simp only [hy7, ite_true]
    rw [run_repeat_shiftPlusX8]
    simp only [hx7, ite_true]
  simp only [Fin.val_zero, ite_true, hrt, and_self]

/-- Equation lemma for `portalPos c 0`. -/
theorem portalPos_zero (c : ℝ) (p₁ p₂ : Portal 0) :
    portalPos c 0 (p₁, p₂) = ((⟨p₁.val, p₁.isLt⟩, ⟨p₂.val, p₂.isLt⟩, (0 : Fin 8)) : Coord3D 8) := by
  rfl

/-- Equation lemma for `mazeVoxelPos c 0`. -/
theorem mazeVoxelPos_zero (c : ℝ) (v : Coord3D (2 ^ 0)) :
    mazeVoxelPos c 0 v = (((0 : Fin 8), (0 : Fin 8), (0 : Fin 8)) : Coord3D 8) := by rfl

/-- Equation lemma for `mazeVoxelPos c (r + 1)` on a subcube coordinate `oct * 2^r + lv`. -/
theorem mazeVoxelPos_succ_child (c : ℝ) (r : ℕ) (oct : Coord3D 2) (lv : Coord3D (2 ^ r))
    (hx : oct.1.val * 2 ^ r + lv.1.val < 2 ^ (r + 1))
    (hy : oct.2.1.val * 2 ^ r + lv.2.1.val < 2 ^ (r + 1))
    (hz : oct.2.2.val * 2 ^ r + lv.2.2.val < 2 ^ (r + 1)) :
    mazeVoxelPos c (r + 1)
      (⟨oct.1.val * 2 ^ r + lv.1.val, hx⟩,
       ⟨oct.2.1.val * 2 ^ r + lv.2.1.val, hy⟩,
       ⟨oct.2.2.val * 2 ^ r + lv.2.2.val, hz⟩) =
      childGridPos c r oct (mazeVoxelPos c r lv) := by
  have h2pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hd : ∀ (a : Fin 2) (b : Fin (2 ^ r)), (a.val * 2 ^ r + b.val) / 2 ^ r = a.val := by
    intro a b
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2pos, Nat.div_eq_of_lt b.isLt, zero_add]
  have hm : ∀ (a : Fin 2) (b : Fin (2 ^ r)), (a.val * 2 ^ r + b.val) % 2 ^ r = b.val := by
    intro a b
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  dsimp only [mazeVoxelPos]
  congr 1
  · exact Prod.ext (Fin.ext (hd oct.1 lv.1))
      (Prod.ext (Fin.ext (hd oct.2.1 lv.2.1)) (Fin.ext (hd oct.2.2 lv.2.2)))
  · congr 1
    exact Prod.ext (Fin.ext (hm oct.1 lv.1))
      (Prod.ext (Fin.ext (hm oct.2.1 lv.2.1)) (Fin.ext (hm oct.2.2 lv.2.2)))


end Papers.arxiv_2412_14441
