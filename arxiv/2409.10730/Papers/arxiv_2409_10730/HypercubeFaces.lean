module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Hypercubes,
   $n$-groupoids, and mixtures", arXiv:2409.10730, https://arxiv.org/abs/2409.10730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Solid Unit Hypercubes and Geometric Faces

This module formalizes the geometric foundations of solid $n$-dimensional unit hypercubes
$Q_n = J^n \subset \mathbb{R}^n$ and their $h$-dimensional faces $F_h$ from Marcelo Epstein,
*Hypercubes, $n$-groupoids, and mixtures* (`arXiv:2409.10730`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_10730.unitSegment`, `Papers.arxiv_2409_10730.unitHypercube`:
  the closed unit segment $J = [0, 1]$ and the solid unit $n$-cube
  $Q_n = J^n \subset \mathbb{R}^n$ realized in `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2409_10730.subcubeGeom`, `Papers.arxiv_2409_10730.subcubeMidpoint`:
  Euclidean realization of a combinatorial subcube `Subcube (Fin n)` and its barycentric midpoint
  witness proving `subcubeGeom_nonempty` and `subcubeGeom_injective`.
- `Papers.arxiv_2409_10730.IsHFace`, `Papers.arxiv_2409_10730.hFaces`,
  `Papers.arxiv_2409_10730.isHFace_iff_exists_finset`: geometric $h$-faces obtained by fixing
  $n - h$ coordinates to $0$ or $1$.
- `Papers.arxiv_2409_10730.subcubeGeomIsometryEquiv`,
  `Papers.arxiv_2409_10730.IsHFace.isometryEquivUnitHypercube`,
  `Papers.arxiv_2409_10730.embeddedUnitHypercube`,
  `Papers.arxiv_2409_10730.IsHFace.exists_ambient_isometryEquiv`:
  intrinsic and ambient Euclidean congruence of every $h$-face of $Q_n$ with $Q_h$.
- `Papers.arxiv_2409_10730.ncard_hFaces`,
  `Papers.arxiv_2409_10730.ncard_hFaces_eq_factorial`: exact face count
  $N_h = 2^{n - h} \binom{n}{h} = 2^{n - h} \frac{n!}{h!(n - h)!}$.
- `Papers.arxiv_2409_10730.exampleFourFace`,
  `Papers.arxiv_2409_10730.isHFace_exampleFourFace`: concrete $4$-face
  $\{0\} \times J \times \{1\} \times \{0\} \times J \times J \times J$ of $Q_7$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2409.10730`):

- `\label{sec:hypercubes}` (Section 2, eqs. (1)–(3)):
  `unitSegment`, `unitHypercube`, `subcubeGeom`, `subcubeMidpoint`, `subcubeGeom_nonempty`,
  `subcubeGeom_injective`, `IsHFace`, `hFaces`, `isHFace_iff_exists_finset`,
  `subcubeGeomIsometryEquiv`, `IsHFace.isometryEquivUnitHypercube`, `embeddedUnitHypercube`,
  `IsHFace.exists_ambient_isometryEquiv`, `ncard_hFaces`, `ncard_hFaces_eq_factorial`,
  `exampleFourFace`, `isHFace_exampleFourFace`.

## Formalization Notes

None.
-/

public section

open Function

namespace Papers.arxiv_2409_10730

section UnitHypercubeAndFaces

/-- The closed unit segment $J = [0, 1] \subset \mathbb{R}$. -/
def unitSegment : Set ℝ := Set.Icc 0 1

/-- Definitional expansion of `unitSegment`. -/
theorem unitSegment_def : unitSegment = Set.Icc 0 1 := by rfl

@[simp, grind =]
theorem mem_unitSegment_iff {t : ℝ} : t ∈ unitSegment ↔ 0 ≤ t ∧ t ≤ 1 := Iff.rfl

/-- Zero belongs to `unitSegment`. -/
theorem zero_mem_unitSegment : (0 : ℝ) ∈ unitSegment := ⟨le_rfl, zero_le_one⟩

/-- One belongs to `unitSegment`. -/
theorem one_mem_unitSegment : (1 : ℝ) ∈ unitSegment := ⟨zero_le_one, le_rfl⟩

/-- The midpoint `1 / 2` belongs to `unitSegment`. -/
theorem half_mem_unitSegment : (1 / 2 : ℝ) ∈ unitSegment := by
  rw [mem_unitSegment_iff]
  norm_num

/-- The real indicator `if b then 1 else 0` of a Boolean belongs to `unitSegment`. -/
theorem ite_bool_mem_unitSegment (b : Bool) : (if b then (1 : ℝ) else 0) ∈ unitSegment := by
  cases b
  · exact zero_mem_unitSegment
  · exact one_mem_unitSegment

/-- Two Boolean values have equal real indicators `if b then 1 else 0` iff they are equal. -/
theorem ite_bool_real_inj {b₁ b₂ : Bool} :
    (if b₁ then (1 : ℝ) else 0) = (if b₂ then 1 else 0) ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> norm_num

/-- The solid $n$-dimensional unit hypercube $Q_n = J^n \subset \mathbb{R}^n$, realized in
`EuclideanSpace ℝ (Fin n)`. -/
def unitHypercube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ unitSegment}

/-- Definitional expansion of `unitHypercube`. -/
theorem unitHypercube_def (n : ℕ) : unitHypercube n = {x | ∀ i, x i ∈ unitSegment} := by rfl

@[simp, grind =]
theorem mem_unitHypercube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitHypercube n ↔ ∀ i, x i ∈ unitSegment := Iff.rfl

/-- Geometric realization of a combinatorial subcube `c : Subcube (Fin n)` inside
`EuclideanSpace ℝ (Fin n)`, fixing each coordinate with `c i = some b` to `1` or `0` and allowing
free coordinates (`c i = none`) to range over `unitSegment`. -/
def subcubeGeom {n : ℕ} (c : Subcube (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ unitHypercube n | ∀ i b, c i = some b → x i = if b then 1 else 0}

/-- Definitional expansion of `subcubeGeom`. -/
theorem subcubeGeom_def {n : ℕ} (c : Subcube (Fin n)) :
    subcubeGeom c =
      {x ∈ unitHypercube n | ∀ i b, c i = some b → x i = if b then 1 else 0} := by rfl

@[simp, grind =]
theorem mem_subcubeGeom_iff {n : ℕ} {c : Subcube (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ subcubeGeom c ↔
      x ∈ unitHypercube n ∧ ∀ i b, c i = some b → x i = if b then 1 else 0 := Iff.rfl

/-- Every geometric subcube `subcubeGeom c` is a subset of `unitHypercube n`. -/
theorem subcubeGeom_subset_unitHypercube {n : ℕ} (c : Subcube (Fin n)) :
    subcubeGeom c ⊆ unitHypercube n := fun _ hx ↦ hx.1

/-- The geometric realization of `⊤ : Subcube (Fin n)` is `unitHypercube n`. -/
@[simp]
theorem subcubeGeom_top (n : ℕ) : subcubeGeom (⊤ : Subcube (Fin n)) = unitHypercube n := by
  ext x
  simp

/-- The barycentric midpoint of `subcubeGeom c`, taking value `1 / 2` on free coordinates
(`c i = none`) and `1` or `0` on fixed coordinates (`c i = some b`). -/
noncomputable def subcubeMidpoint {n : ℕ} (c : Subcube (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ match c i with | none => (1 / 2 : ℝ) | some b => if b then 1 else 0

/-- Definitional expansion of `subcubeMidpoint`. -/
theorem subcubeMidpoint_def {n : ℕ} (c : Subcube (Fin n)) :
    subcubeMidpoint c =
      WithLp.toLp 2 fun i ↦
        match c i with | none => (1 / 2 : ℝ) | some b => if b then 1 else 0 := by
  rfl

@[simp, grind =]
theorem subcubeMidpoint_apply {n : ℕ} (c : Subcube (Fin n)) (i : Fin n) :
    subcubeMidpoint c i =
      match c i with | none => (1 / 2 : ℝ) | some b => if b then 1 else 0 := by
  rfl

/-- The midpoint `subcubeMidpoint c` belongs to `subcubeGeom c`. -/
theorem subcubeMidpoint_mem_subcubeGeom {n : ℕ} (c : Subcube (Fin n)) :
    subcubeMidpoint c ∈ subcubeGeom c := by
  refine ⟨fun i ↦ ?_, fun i b hci ↦ ?_⟩
  · rw [subcubeMidpoint_apply]
    cases c i with
    | none => exact half_mem_unitSegment
    | some b => exact ite_bool_mem_unitSegment b
  · rw [subcubeMidpoint_apply, hci]

/-- Every geometric subcube `subcubeGeom c` is nonempty. -/
theorem subcubeGeom_nonempty {n : ℕ} (c : Subcube (Fin n)) : (subcubeGeom c).Nonempty :=
  ⟨subcubeMidpoint c, subcubeMidpoint_mem_subcubeGeom c⟩

/-- Inclusion of geometric subcubes coincides with the face partial order on `Subcube (Fin n)`. -/
@[simp]
theorem subcubeGeom_subset_iff {n : ℕ} {c₁ c₂ : Subcube (Fin n)} :
    subcubeGeom c₁ ⊆ subcubeGeom c₂ ↔ c₁ ≤ c₂ := by
  refine ⟨fun hsub ↦ Subcube.le_iff.mpr fun i b hc₂ ↦ ?_, fun hle x hx ↦
    ⟨hx.1, fun i b hc₂ ↦ hx.2 i b (Subcube.le_iff.mp hle i b hc₂)⟩⟩
  have hmid := (hsub (subcubeMidpoint_mem_subcubeGeom c₁)).2 i b hc₂
  rw [subcubeMidpoint_apply] at hmid
  cases hc₁ : c₁ i with
  | none => rw [hc₁] at hmid; cases b <;> norm_num at hmid
  | some b' => rw [hc₁, ite_bool_real_inj] at hmid; exact congrArg some hmid

/-- Distinct combinatorial subcubes in `Subcube (Fin n)` have distinct geometric realizations in
`EuclideanSpace ℝ (Fin n)`. -/
theorem subcubeGeom_injective (n : ℕ) : Function.Injective (subcubeGeom (n := n)) :=
  fun _ _ h ↦ le_antisymm (subcubeGeom_subset_iff.mp h.subset)
    (subcubeGeom_subset_iff.mp h.symm.subset)

/-- Predicate characterizing geometric $h$-faces of the unit $n$-cube $Q_n$: `h ≤ n` and `F` is
the geometric realization of an $h$-dimensional subcube of `Fin n`. -/
def IsHFace (n h : ℕ) (F : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  h ≤ n ∧ ∃ c : Subcube (Fin n), c.dim = h ∧ F = subcubeGeom c

/-- Definitional expansion of `IsHFace`. -/
theorem isHFace_def (n h : ℕ) (F : Set (EuclideanSpace ℝ (Fin n))) :
    IsHFace n h F = (h ≤ n ∧ ∃ c : Subcube (Fin n), c.dim = h ∧ F = subcubeGeom c) := by rfl

@[simp, grind =]
theorem isHFace_iff {n h : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} :
    IsHFace n h F ↔ h ≤ n ∧ ∃ c : Subcube (Fin n), c.dim = h ∧ F = subcubeGeom c := Iff.rfl

private lemma dim_le_card_fin {n : ℕ} (c : Subcube (Fin n)) : c.dim ≤ n := by
  have hle := (Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin n))).dim_mono (le_top (a := c))
  rwa [Subcube.dim_top, Fintype.card_fin] at hle

/-- `IsHFace n h F` holds iff `F = subcubeGeom c` for some `c : Subcube (Fin n)` of dimension `h`.
-/
theorem isHFace_iff_exists_subcube {n h : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} :
    IsHFace n h F ↔ ∃ c : Subcube (Fin n), c.dim = h ∧ F = subcubeGeom c :=
  ⟨fun hF ↦ hF.2, fun ⟨c, hc, hF⟩ ↦ ⟨hc ▸ dim_le_card_fin c, c, hc, hF⟩⟩

/-- When `h ≤ n`, a subset `F` of `EuclideanSpace ℝ (Fin n)` is an $h$-face of $Q_n$ if and only
if it is obtained from `unitHypercube n` by fixing a set `S` of `n - h` coordinates to `0` or
`1`. -/
theorem isHFace_iff_exists_finset {n h : ℕ} (hh : h ≤ n) {F : Set (EuclideanSpace ℝ (Fin n))} :
    IsHFace n h F ↔
      ∃ (S : Finset (Fin n)) (ε : Fin n → Bool),
        S.card = n - h ∧ F = {x ∈ unitHypercube n | ∀ i ∈ S, x i = if ε i then 1 else 0} := by
  rw [isHFace_iff]
  constructor
  · rintro ⟨_, c, hdim, rfl⟩
    have hc : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
    let S : Finset (Fin n) := hc.freeFinsetᶜ
    refine ⟨S, c.lowerVertex, ?_, ?_⟩
    · have hsum : S.card + hc.freeFinset.card = n := by simp [S, Fintype.card_fin]
      rw [hc.card_freeFinset, hdim] at hsum
      omega
    · ext x
      refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, fun i hiS ↦ ?_⟩,
        fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, fun i b hci ↦ ?_⟩⟩
      · have hnf : i ∉ hc.freeFinset := Finset.mem_compl.mp hiS
        rw [Subcube.mem_freeFinset_iff hc] at hnf
        cases hci : c i with
        | none => exact absurd hci hnf
        | some b => simpa [Subcube.lowerVertex_apply, hci] using hx₂ i b hci
      · have hiS : i ∈ S := by simp [S, Subcube.mem_freeFinset_iff hc, hci]
        simpa [Subcube.lowerVertex_apply, hci] using hx₂ i hiS
  · rintro ⟨S, ε, hcard, rfl⟩
    refine ⟨hh, Subcube.ofVertexFinset ε Sᶜ, ?_, ?_⟩
    · have hsum : Sᶜ.card + S.card = n := by simp [Fintype.card_fin]
      rw [Subcube.dim_ofVertexFinset]
      omega
    · ext x
      refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, fun i b hci ↦ ?_⟩,
        fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, fun i hiS ↦ ?_⟩⟩
      · by_cases hiS : i ∈ S
        · rw [Subcube.ofVertexFinset_apply_of_notMem (Finset.notMem_compl.mpr hiS),
            Option.some.injEq] at hci
          exact hci ▸ hx₂ i hiS
        · rw [Subcube.ofVertexFinset_apply_of_mem (Finset.mem_compl.mpr hiS)] at hci
          cases hci
      · exact hx₂ i (ε i) (Subcube.ofVertexFinset_apply_of_notMem (Finset.notMem_compl.mpr hiS))

/-- Specialization of `isHFace_iff_exists_finset` to proper faces `h < n`. -/
theorem isHFace_iff_exists_finset_of_lt {n h : ℕ} (hh : h < n)
    {F : Set (EuclideanSpace ℝ (Fin n))} :
    IsHFace n h F ↔
      ∃ (S : Finset (Fin n)) (ε : Fin n → Bool),
        S.card = n - h ∧ F = {x ∈ unitHypercube n | ∀ i ∈ S, x i = if ε i then 1 else 0} :=
  isHFace_iff_exists_finset hh.le

/-- The collection of all $h$-faces of the unit $n$-cube $Q_n$. -/
def hFaces (n h : ℕ) : Set (Set (EuclideanSpace ℝ (Fin n))) := {F | IsHFace n h F}

/-- Definitional expansion of `hFaces`. -/
theorem hFaces_def (n h : ℕ) : hFaces n h = {F | IsHFace n h F} := by rfl

@[simp, grind =]
theorem mem_hFaces_iff {n h : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} :
    F ∈ hFaces n h ↔ IsHFace n h F := Iff.rfl

/-- Explicit Euclidean isometric equivalence between `subcubeGeom c` for an $h$-dimensional
subcube `c : Subcube (Fin n)` and `unitHypercube h`, projecting onto the `h` free coordinates of
`c`. -/
noncomputable def subcubeGeomIsometryEquiv {n h : ℕ} (c : Subcube (Fin n)) (hdim : c.dim = h) :
    subcubeGeom c ≃ᵢ unitHypercube h := by
  classical
  let hc : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  have hcard : hc.freeFinset.card = h := hc.card_freeFinset.trans hdim
  let e : Fin h ≃ hc.freeFinset := (hc.freeFinset.orderIsoOfFin hcard).toEquiv
  refine
    { toFun := fun x ↦ ⟨WithLp.toLp 2 (fun k : Fin h ↦ x.1 (e k).1), fun k ↦ x.2.1 (e k).1⟩
      invFun := fun y ↦
        ⟨WithLp.toLp 2 (fun i : Fin n ↦
          if hi : i ∈ hc.freeFinset then y.1 (e.symm ⟨i, hi⟩)
          else if c.lowerVertex i then 1 else 0), by
          refine ⟨fun i ↦ ?_, fun i b hci ↦ ?_⟩
          · dsimp only [WithLp.ofLp_toLp]
            by_cases hi : i ∈ hc.freeFinset
            · rw [dite_eq_left hi]; exact y.2 (e.symm ⟨i, hi⟩)
            · rw [dite_eq_right hi]; exact ite_bool_mem_unitSegment _
          · have hni : i ∉ hc.freeFinset := by simp [Subcube.mem_freeFinset_iff hc, hci]
            dsimp only [WithLp.ofLp_toLp]
            rw [dite_eq_right hni, Subcube.lowerVertex_apply, hci, Option.getD_some]⟩
      left_inv := fun x ↦ by
        ext i
        dsimp only [WithLp.ofLp_toLp]
        by_cases hi : i ∈ hc.freeFinset
        · rw [dite_eq_left hi]
          have heq : (e (e.symm ⟨i, hi⟩)).1 = i :=
            congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
          rw [heq]
        · rw [dite_eq_right hi]
          rw [Subcube.mem_freeFinset_iff hc] at hi
          cases hci : c i with
          | none => exact absurd hci hi
          | some b =>
            rw [Subcube.lowerVertex_apply, hci, Option.getD_some, x.2.2 i b hci]
      right_inv := fun y ↦ by
        ext k
        dsimp only [WithLp.ofLp_toLp]
        rw [dite_eq_left (e k).2]
        have heq : (⟨(e k).1, (e k).2⟩ : hc.freeFinset) = e k := Subtype.ext rfl
        rw [heq, e.symm_apply_apply]
      isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
        refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
        change dist (WithLp.toLp 2 fun k : Fin h ↦ x₁.1 (e k).1)
            (WithLp.toLp 2 fun k : Fin h ↦ x₂.1 (e k).1) ^ 2 = dist x₁.1 x₂.1 ^ 2
        rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
        dsimp only [WithLp.ofLp_toLp]
        rw [Fintype.sum_equiv e _ (fun j : hc.freeFinset ↦ dist (x₁.1 j.1) (x₂.1 j.1) ^ 2)
            (fun _ ↦ rfl),
          Finset.sum_coe_sort hc.freeFinset (fun i ↦ dist (x₁.1 i) (x₂.1 i) ^ 2)]
        refine Finset.sum_subset (Finset.subset_univ hc.freeFinset) fun i _ hni ↦ ?_
        rw [Subcube.mem_freeFinset_iff hc] at hni
        cases hci : c i with
        | none => exact absurd hci hni
        | some b =>
          rw [x₁.2.2 i b hci, x₂.2.2 i b hci, dist_self, sq_eq_zero_iff] }

/-- Every $h$-face `F` of the unit $n$-cube $Q_n$ is isometric (`IsometryEquiv`) to the standard
unit $h$-cube `unitHypercube h`. -/
noncomputable def IsHFace.isometryEquivUnitHypercube {n h : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsHFace n h F) :
    F ≃ᵢ unitHypercube h :=
  hF.2.choose_spec.2 ▸ subcubeGeomIsometryEquiv hF.2.choose hF.2.choose_spec.1

/-- Canonical coordinate embedding of the standard unit $h$-cube inside
`EuclideanSpace ℝ (Fin n)`, letting the first `h` coordinates range over `unitSegment` and
setting the remaining coordinates to `0`. -/
def embeddedUnitHypercube (n h : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin n, i.1 < h → x i ∈ unitSegment) ∧ (∀ i : Fin n, h ≤ i.1 → x i = 0)}

/-- Definitional expansion of `embeddedUnitHypercube`. -/
theorem embeddedUnitHypercube_def (n h : ℕ) :
    embeddedUnitHypercube n h =
      {x | (∀ i : Fin n, i.1 < h → x i ∈ unitSegment) ∧
        (∀ i : Fin n, h ≤ i.1 → x i = 0)} := by rfl

@[simp, grind =]
theorem mem_embeddedUnitHypercube_iff {n h : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ embeddedUnitHypercube n h ↔
      (∀ i : Fin n, i.1 < h → x i ∈ unitSegment) ∧ (∀ i : Fin n, h ≤ i.1 → x i = 0) := Iff.rfl

private noncomputable def signedPermIsometryEquiv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ if ε i then 1 - x (σ.symm i) else x (σ.symm i)
  invFun y := WithLp.toLp 2 fun j ↦ if ε (σ j) then 1 - y (σ j) else y (σ j)
  left_inv x := by
    ext j; dsimp only [WithLp.ofLp_toLp]; rw [σ.symm_apply_apply]; cases ε (σ j) <;> simp
  right_inv y := by
    ext i; dsimp only [WithLp.ofLp_toLp]
    have hε : ε (σ (σ.symm i)) = ε i := congrArg ε (σ.apply_symm_apply i)
    rw [hε, σ.apply_symm_apply]; cases ε i <;> simp
  isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
    dsimp only [WithLp.ofLp_toLp]
    have hterm : ∀ i : Fin n,
        dist (if ε i then 1 - x₁ (σ.symm i) else x₁ (σ.symm i))
            (if ε i then 1 - x₂ (σ.symm i) else x₂ (σ.symm i)) ^ 2 =
          dist (x₁ (σ.symm i)) (x₂ (σ.symm i)) ^ 2 := fun i ↦ by
      cases ε i
      · simp
      · simp only [↓reduceIte, Real.dist_eq, sq_abs]; ring
    simp_rw [hterm]
    exact Equiv.sum_comp σ.symm fun j ↦ dist (x₁ j) (x₂ j) ^ 2

/-- Every $h$-face `F` of $Q_n$ is congruent by an ambient Euclidean isometry of
`EuclideanSpace ℝ (Fin n)` to the standard embedded $h$-cube `embeddedUnitHypercube n h`. -/
theorem IsHFace.exists_ambient_isometryEquiv {n h : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : IsHFace n h F) :
    ∃ φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
      φ '' embeddedUnitHypercube n h = F := by
  classical
  obtain ⟨hh, c, hdim, rfl⟩ := hF
  let hc : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < h
  have hT_card : T.card = h := by
    have himg : T = Finset.univ.map (Fin.castLEEmb hh) := by
      ext i
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [himg, Finset.card_map, Finset.card_fin]
  have hS_card : hc.freeFinset.card = h := hc.card_freeFinset.trans hdim
  have heq_sub : Fintype.card {i : Fin n // i ∈ T} =
      Fintype.card {i : Fin n // i ∈ hc.freeFinset} := by
    rw [Fintype.card_coe, Fintype.card_coe, hT_card, hS_card]
  have heq_compl : Fintype.card {i : Fin n // i ∉ T} =
      Fintype.card {i : Fin n // i ∉ hc.freeFinset} := by
    have h₁ := Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ T)
    have h₂ := Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ hc.freeFinset)
    change Fintype.card {i : Fin n // i ∉ T} = Fintype.card (Fin n) - Fintype.card T at h₁
    change Fintype.card {i : Fin n // i ∉ hc.freeFinset} =
      Fintype.card (Fin n) - Fintype.card hc.freeFinset at h₂
    rw [h₁, h₂, heq_sub]
  let e₁ : {i : Fin n // i ∈ T} ≃ {i : Fin n // i ∈ hc.freeFinset} :=
    Fintype.equivOfCardEq heq_sub
  let e₂ : {i : Fin n // i ∉ T} ≃ {i : Fin n // i ∉ hc.freeFinset} :=
    Fintype.equivOfCardEq heq_compl
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦ if hj : j ∈ T then (e₁ ⟨j, hj⟩).1 else (e₂ ⟨j, hj⟩).1
      invFun := fun i ↦
        if hi : i ∈ hc.freeFinset then (e₁.symm ⟨i, hi⟩).1 else (e₂.symm ⟨i, hi⟩).1
      left_inv := fun j ↦ by
        by_cases hj : j ∈ T
        · dsimp only; rw [dite_eq_left hj, dite_eq_left (e₁ ⟨j, hj⟩).2]
          exact congrArg Subtype.val (e₁.symm_apply_apply ⟨j, hj⟩)
        · dsimp only; rw [dite_eq_right hj, dite_eq_right (e₂ ⟨j, hj⟩).2]
          exact congrArg Subtype.val (e₂.symm_apply_apply ⟨j, hj⟩)
      right_inv := fun i ↦ by
        by_cases hi : i ∈ hc.freeFinset
        · dsimp only; rw [dite_eq_left hi, dite_eq_left (e₁.symm ⟨i, hi⟩).2]
          exact congrArg Subtype.val (e₁.apply_symm_apply ⟨i, hi⟩)
        · dsimp only; rw [dite_eq_right hi, dite_eq_right (e₂.symm ⟨i, hi⟩).2]
          exact congrArg Subtype.val (e₂.apply_symm_apply ⟨i, hi⟩) }
  have hσ_mem : ∀ j : Fin n, j.1 < h ↔ c (σ j) = none := by
    intro j
    have hjT : j.1 < h ↔ j ∈ T := by simp [T]
    rw [hjT, ← Subcube.mem_freeFinset_iff hc]
    by_cases hj : j ∈ T
    · simp only [hj, true_iff, σ, Equiv.coe_fn_mk]; exact (e₁ ⟨j, hj⟩).2
    · simp only [hj, false_iff, σ, Equiv.coe_fn_mk]; exact (e₂ ⟨j, hj⟩).2
  let φ := signedPermIsometryEquiv σ c.lowerVertex
  refine ⟨φ, ?_⟩
  ext y
  have himg_iff :
      y ∈ φ '' embeddedUnitHypercube n h ↔ φ.symm y ∈ embeddedUnitHypercube n h :=
    ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (φ.symm_apply_apply x).symm ▸ hx,
      fun hy ↦ ⟨φ.symm y, hy, φ.apply_symm_apply y⟩⟩
  rw [himg_iff, mem_embeddedUnitHypercube_iff, mem_subcubeGeom_iff, mem_unitHypercube_iff]
  have hsymm : ∀ j : Fin n,
      (φ.symm y) j = if c.lowerVertex (σ j) then 1 - y (σ j) else y (σ j) := fun _ ↦ rfl
  constructor
  · rintro ⟨hlow, hhigh⟩
    refine ⟨fun i ↦ ?_, fun i b hci ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := σ.surjective i
      by_cases hj : j.1 < h
      · have hnone : c (σ j) = none := (hσ_mem j).mp hj
        simpa [hsymm j, hnone] using hlow j hj
      · have hz := hhigh j (Nat.le_of_not_lt hj)
        rw [hsymm j] at hz
        cases hlv : c.lowerVertex (σ j)
        · simp only [hlv, Bool.false_eq_true, ↓reduceIte] at hz
          rw [hz]; exact zero_mem_unitSegment
        · simp only [hlv, ↓reduceIte, sub_eq_zero] at hz
          rw [← hz]; exact one_mem_unitSegment
    · obtain ⟨j, rfl⟩ := σ.surjective i
      have hj : ¬ j.1 < h := by rw [hσ_mem, hci]; exact Option.some_ne_none b
      have hz := hhigh j (Nat.le_of_not_lt hj)
      rw [hsymm j, Subcube.lowerVertex_apply, hci, Option.getD_some] at hz
      cases b
      · simpa using hz
      · simp only [↓reduceIte] at hz ⊢; linarith
  · rintro ⟨hy_unit, hy_fixed⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hnone : c (σ j) = none := (hσ_mem j).mp hj
      simpa [hsymm j, Subcube.lowerVertex_apply, hnone] using hy_unit (σ j)
    · have hne_none : c (σ j) ≠ none := mt (hσ_mem j).mpr (not_lt.mpr hj)
      cases hci : c (σ j) with
      | none => exact absurd hci hne_none
      | some b =>
        rw [hsymm j, Subcube.lowerVertex_apply, hci, Option.getD_some, hy_fixed (σ j) b hci]
        cases b <;> norm_num

/-- For `h ≤ n`, the number of $h$-faces of the unit $n$-cube $Q_n$ is
`2 ^ (n - h) * n.choose h`. -/
theorem ncard_hFaces {n h : ℕ} (hh : h ≤ n) :
    (hFaces n h).ncard = 2 ^ (n - h) * n.choose h := by
  have himg : hFaces n h = subcubeGeom '' {c : Subcube (Fin n) | c.dim = h} := by
    ext F
    simp only [mem_hFaces_iff, isHFace_iff, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, c, hc, hF⟩ ↦ ⟨c, hc, hF.symm⟩, fun ⟨c, hc, hF⟩ ↦ ⟨hh, c, hc, hF.symm⟩⟩
  have hcoe : ({c : Subcube (Fin n) | c.dim = h} : Set (Subcube (Fin n))) =
      ((Finset.univ.filter fun c : Subcube (Fin n) ↦ c.dim = h) : Set (Subcube (Fin n))) := by
    ext c; simp
  rw [himg, Set.ncard_image_of_injective _ (subcubeGeom_injective n), hcoe, Set.ncard_coe_finset,
    Subcube.card_filter_dim_eq, Fintype.card_fin, mul_comm]

/-- Factorial form of the $h$-face count of $Q_n$ for `h ≤ n`, together with exact divisibility
`h.factorial * (n - h).factorial ∣ n.factorial`. -/
theorem ncard_hFaces_eq_factorial {n h : ℕ} (hh : h ≤ n) :
    h.factorial * (n - h).factorial ∣ n.factorial ∧
      (hFaces n h).ncard = 2 ^ (n - h) * (n.factorial / (h.factorial * (n - h).factorial)) :=
  ⟨Nat.factorial_mul_factorial_dvd_factorial hh,
    (ncard_hFaces hh).trans (by rw [Nat.choose_eq_factorial_div_factorial hh])⟩

/-- The concrete $4$-face $\{0\} \times J \times \{1\} \times \{0\} \times J \times J \times J$
of the unit $7$-cube $Q_7$. -/
def exampleFourFace : Set (EuclideanSpace ℝ (Fin 7)) :=
  {x | x 0 = 0 ∧ x 1 ∈ unitSegment ∧ x 2 = 1 ∧ x 3 = 0 ∧
    x 4 ∈ unitSegment ∧ x 5 ∈ unitSegment ∧ x 6 ∈ unitSegment}

/-- Definitional expansion of `exampleFourFace`. -/
theorem exampleFourFace_def :
    exampleFourFace =
      {x : EuclideanSpace ℝ (Fin 7) | x 0 = 0 ∧ x 1 ∈ unitSegment ∧ x 2 = 1 ∧ x 3 = 0 ∧
        x 4 ∈ unitSegment ∧ x 5 ∈ unitSegment ∧ x 6 ∈ unitSegment} := by rfl

@[simp, grind =]
theorem mem_exampleFourFace_iff {x : EuclideanSpace ℝ (Fin 7)} :
    x ∈ exampleFourFace ↔
      x 0 = 0 ∧ x 1 ∈ unitSegment ∧ x 2 = 1 ∧ x 3 = 0 ∧
        x 4 ∈ unitSegment ∧ x 5 ∈ unitSegment ∧ x 6 ∈ unitSegment := Iff.rfl

/-- Verification that `{0} × J × {1} × {0} × J × J × J` is a $4$-face of $Q_7$. -/
theorem isHFace_exampleFourFace : IsHFace 7 4 exampleFourFace := by
  rw [isHFace_iff_exists_finset (by decide : 4 ≤ 7)]
  refine ⟨({0, 2, 3} : Finset (Fin 7)), (fun i : Fin 7 ↦ decide (i = 2)), by decide, ?_⟩
  ext x
  simp only [mem_exampleFourFace_iff, mem_unitHypercube_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6⟩
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i
      · exact hx0 ▸ zero_mem_unitSegment
      · exact hx1
      · exact hx2 ▸ one_mem_unitSegment
      · exact hx3 ▸ zero_mem_unitSegment
      · exact hx4
      · exact hx5
      · exact hx6
    · rcases hi with rfl | rfl | rfl <;> simp [hx0, hx2, hx3]
  · rintro ⟨hx_unit, hx_fixed⟩
    refine ⟨?_, hx_unit 1, ?_, ?_, hx_unit 4, hx_unit 5, hx_unit 6⟩
    · simpa using hx_fixed 0 (Or.inl rfl)
    · simpa using hx_fixed 2 (Or.inr (Or.inl rfl))
    · simpa using hx_fixed 3 (Or.inr (Or.inr rfl))

/-- The concrete $4$-face `exampleFourFace` belongs to `hFaces 7 4`. -/
theorem exampleFourFace_mem_hFaces : exampleFourFace ∈ hFaces 7 4 :=
  isHFace_exampleFourFace

end UnitHypercubeAndFaces

end Papers.arxiv_2409_10730
