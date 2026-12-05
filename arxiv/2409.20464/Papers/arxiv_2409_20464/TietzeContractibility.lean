module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Gavrilovich, "Finite combinatorics
   implicit in the basic definitions of topology", arXiv:2409.20464,
   https://arxiv.org/abs/2409.20464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20464.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Tietze–Urysohn Extension and Contractibility via Finite Subdivision Spaces

This module formalizes the finite-space diagram-chasing proof of the Tietze–Urysohn extension
theorem for `[-1, 1]` and `ℝ` via dyadic subdivision spaces `Λ_n` and their inverse limit `Λ_ω`.
All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_20464

open CategoryTheory Topology Set

universe u

/-! ### Auxiliary lifting-property combinators -/

private lemma hasLiftingProperty_comp_right {A B X Y Z : TopCat.{u}}
    {f : A ⟶ B} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z}
    (h₁ : HasLiftingProperty f g₁) (h₂ : HasLiftingProperty f g₂) :
    HasLiftingProperty f (g₁ ≫ g₂) := by
  rw [hasLiftingProperty_topCat_iff] at h₁ h₂ ⊢
  intro t b hsq
  obtain ⟨k, hk1, hk2⟩ := h₂ (t ≫ g₁) b fun a ↦ hsq a
  obtain ⟨l, hl1, hl2⟩ := h₁ t k fun a ↦ (hk1 a).symm
  refine ⟨l, hl1, fun x ↦ ?_⟩
  change g₂ (g₁ (l x)) = b x
  rw [hl2, hk2]

private lemma hasLiftingProperty_id_right {A B X : TopCat.{u}} (f : A ⟶ B) :
    HasLiftingProperty f (𝟙 X) := by
  rw [hasLiftingProperty_topCat_iff]
  intro t b hsq
  exact ⟨b, fun a ↦ (hsq a).symm, fun _ ↦ rfl⟩

private lemma hasLiftingProperty_of_homeo_right {A B : TopCat.{u}}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : A ⟶ B} (e : X ≃ₜ Y) :
    HasLiftingProperty f (TopCat.ofHom ⟨e, e.continuous⟩ : TopCat.of X ⟶ TopCat.of Y) := by
  rw [hasLiftingProperty_topCat_iff]
  intro t b hsq
  refine ⟨TopCat.ofHom ⟨fun x ↦ e.symm (b x), e.symm.continuous.comp b.hom.continuous⟩,
    fun a ↦ ?_, fun x ↦ ?_⟩
  · change e.symm (b (f a)) = t a
    rw [← hsq a]
    exact e.symm_apply_apply (t a)
  · change e (e.symm (b x)) = b x
    exact e.apply_symm_apply (b x)

private lemma hasLiftingProperty_toPt_of_homeo {A B : TopCat.{u}}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : A ⟶ B} (e : X ≃ₜ Y)
    (h : HasLiftingProperty f (toPt (TopCat.of X))) :
    HasLiftingProperty f (toPt (TopCat.of Y)) :=
  hasLiftingProperty_of_retract_right
    (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩) (TopCat.ofHom ⟨e, e.continuous⟩)
    (𝟙 ptTop.{u}) (𝟙 ptTop.{u})
    (fun y ↦ e.apply_symm_apply y) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) h

private def uliftHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ULift.{u} X ≃ₜ ULift.{u} Y where
  toFun x := ULift.up (e x.down)
  invFun y := ULift.up (e.symm y.down)
  left_inv := fun ⟨x⟩ ↦ congrArg ULift.up (e.left_inv x)
  right_inv := fun ⟨y⟩ ↦ congrArg ULift.up (e.right_inv y)
  continuous_toFun := continuous_uliftUp.comp (e.continuous.comp continuous_uliftDown)
  continuous_invFun := continuous_uliftUp.comp (e.symm.continuous.comp continuous_uliftDown)

private def uliftZeroHomeo (X : Type) [TopologicalSpace X] : ULift.{0} X ≃ₜ X :=
  ⟨⟨ULift.down, ULift.up, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩, continuous_uliftDown, continuous_uliftUp⟩

/-! ### Zigzag finite spaces and dyadic subdivisions -/

/-- A finite zigzag topological space with `k` open intervals and `k + 1` closed points,
represented on `Fin (2 * k + 1)` with even indices closed and odd indices open. -/
@[ext]
structure Zigzag (k : ℕ) : Type where
  /-- Index in `Fin (2 * k + 1)`. -/
  idx : Fin (2 * k + 1)
  deriving DecidableEq

/-- Specialization preorder on `Zigzag k`: odd points specialize to their immediate even
neighbors, plus reflexivity. -/
def zigzagRel {k : ℕ} (x y : Zigzag k) : Prop :=
  x = y ∨ (x.idx.val % 2 = 1 ∧ (y.idx.val + 1 = x.idx.val ∨ y.idx.val = x.idx.val + 1))

private lemma zigzagRel_refl {k : ℕ} (x : Zigzag k) : zigzagRel x x :=
  Or.inl rfl

private lemma zigzagRel_trans {k : ℕ} {x y z : Zigzag k}
    (hxy : zigzagRel x y) (hyz : zigzagRel y z) : zigzagRel x z := by
  rcases hxy with rfl | ⟨hxodd, hxy'⟩
  · exact hyz
  · rcases hyz with rfl | ⟨hyodd, _⟩
    · exact Or.inr ⟨hxodd, hxy'⟩
    · omega

instance (k : ℕ) : TopologicalSpace (Zigzag k) :=
  specializationTopology zigzagRel

lemma isOpen_zigzag_iff {k : ℕ} (s : Set (Zigzag k)) :
    IsOpen s ↔ ∀ ⦃x y : Zigzag k⦄, zigzagRel x y → y ∈ s → x ∈ s :=
  isOpen_specializationTopology_iff zigzagRel s

private lemma isOpen_zigzagMinOpen {k : ℕ} (c : Zigzag k) :
    IsOpen {x : Zigzag k | zigzagRel x c} := by
  rw [isOpen_zigzag_iff]
  exact fun _ _ hxy hyc ↦ zigzagRel_trans hxy hyc

private lemma isClosed_zigzag_le {k : ℕ} (m : ℕ) (hm : m % 2 = 0) :
    IsClosed {x : Zigzag k | x.idx.val ≤ m} := by
  rw [isClosed_specializationTopology_iff]
  rintro x y (rfl | ⟨hodd, hrel⟩) hx
  · exact hx
  · change y.idx.val ≤ m; change x.idx.val ≤ m at hx; omega

private lemma isClosed_zigzag_ge {k : ℕ} (m : ℕ) (hm : m % 2 = 0) :
    IsClosed {x : Zigzag k | m ≤ x.idx.val} := by
  rw [isClosed_specializationTopology_iff]
  rintro x y (rfl | ⟨hodd, hrel⟩) hx
  · exact hx
  · change m ≤ y.idx.val; change m ≤ x.idx.val at hx; omega

private lemma isOpen_zigzag_lt {k : ℕ} (m : ℕ) (hm : m % 2 = 0) :
    IsOpen {x : Zigzag k | x.idx.val < m} := by
  have h := (isClosed_zigzag_ge (k := k) m hm).isOpen_compl
  convert h using 1; ext x; simp [not_le]

private lemma isOpen_zigzag_gt {k : ℕ} (m : ℕ) (hm : m % 2 = 0) :
    IsOpen {x : Zigzag k | m < x.idx.val} := by
  have h := (isClosed_zigzag_le (k := k) m hm).isOpen_compl
  convert h using 1; ext x; simp [not_le]

private lemma continuous_to_zigzag_iff {X : Type*} [TopologicalSpace X] {k : ℕ}
    (f : X → Zigzag k) :
    Continuous f ↔ ∀ c : Zigzag k, IsOpen (f ⁻¹' {x : Zigzag k | zigzagRel x c}) := by
  constructor
  · intro hf c; exact (isOpen_zigzagMinOpen c).preimage hf
  · intro h
    rw [continuous_def]
    intro s hs
    have heq : f ⁻¹' s = ⋃ c ∈ s, f ⁻¹' {x : Zigzag k | zigzagRel x c} := by
      ext z
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
      exact ⟨fun hz ↦ ⟨f z, hz, zigzagRel_refl _⟩,
        fun ⟨c, hc, hzc⟩ ↦ (isOpen_zigzag_iff s).mp hs hzc hc⟩
    rw [heq]
    exact isOpen_biUnion fun c _ ↦ h c

private lemma continuous_zigzag_iff {k l : ℕ} (f : Zigzag k → Zigzag l) :
    Continuous f ↔ ∀ x y : Zigzag k, zigzagRel x y → zigzagRel (f x) (f y) :=
  continuous_specializationTopology_iff zigzagRel zigzagRel
    (fun _ _ _ h1 h2 ↦ zigzagRel_trans h1 h2) zigzagRel_refl f

/-- The `n`-th dyadic subdivision space `Λ_n` with `2 * 2^n + 1` points. -/
abbrev SubdivSpace (n : ℕ) : Type := Zigzag (2 ^ n)

/-- Universe-lifted `TopCat` object of the `n`-th dyadic subdivision space `Λ_n`. -/
abbrev subdivTop (n : ℕ) : TopCat.{u} := TopCat.of (ULift.{u} (SubdivSpace n))

/-- Homeomorphism identifying the `0`-th subdivision space `Λ_0` with `Λ`. -/
def subdiv0HomeoLambda3 : SubdivSpace 0 ≃ₜ Lambda3 where
  toFun x := match x.idx.val with | 0 => .a | 1 => .u | _ => .b
  invFun | .a => ⟨⟨0, by decide⟩⟩ | .u => ⟨⟨1, by decide⟩⟩ | .b => ⟨⟨2, by decide⟩⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega
  right_inv := by rintro (_ | _ | _) <;> rfl
  continuous_toFun := by
    rw [continuous_to_lambda3_iff]
    constructor
    · convert isClosed_zigzag_le (k := 2 ^ 0) 0 (by decide) using 1
      ext ⟨⟨i, hi⟩⟩
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      match i with | 0 => simp | 1 => simp | 2 => simp | _ + 3 => omega
    · convert isClosed_zigzag_ge (k := 2 ^ 0) 2 (by decide) using 1
      ext ⟨⟨i, hi⟩⟩
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      match i with | 0 => simp | 1 => simp | 2 => simp | _ + 3 => omega
  continuous_invFun := by
    rw [continuous_def]
    intro s hs
    rw [isOpen_lambda3_iff]
    rintro (ha | hb)
    · exact (isOpen_zigzag_iff s).mp hs (Or.inr ⟨by decide, Or.inl rfl⟩) ha
    · exact (isOpen_zigzag_iff s).mp hs (Or.inr ⟨by decide, Or.inr rfl⟩) hb

/-- Homeomorphism identifying the `1`-st subdivision space `Λ_1` with `M`. -/
def subdiv1HomeoM5 : SubdivSpace 1 ≃ₜ M5 where
  toFun x := match x.idx.val with | 0 => .a | 1 => .u | 2 => .x | 3 => .v | _ => .b
  invFun
    | .a => ⟨⟨0, by decide⟩⟩
    | .u => ⟨⟨1, by decide⟩⟩
    | .x => ⟨⟨2, by decide⟩⟩
    | .v => ⟨⟨3, by decide⟩⟩
    | .b => ⟨⟨4, by decide⟩⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩⟩
    match i with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  continuous_toFun := by
    rw [continuous_to_m5_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert isClosed_zigzag_le (k := 2 ^ 1) 0 (by decide) using 1
      ext ⟨⟨i, hi⟩⟩
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | _ + 5 => omega
    · convert isClosed_zigzag_ge (k := 2 ^ 1) 4 (by decide) using 1
      ext ⟨⟨i, hi⟩⟩
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | _ + 5 => omega
    · convert isOpen_zigzag_lt (k := 2 ^ 1) 2 (by decide) using 1
      ext ⟨⟨i, hi⟩⟩
      simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
      match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | _ + 5 => omega
    · convert isOpen_zigzag_gt (k := 2 ^ 1) 2 (by decide) using 1
      ext ⟨⟨i, hi⟩⟩
      simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
      match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | _ + 5 => omega
  continuous_invFun := by
    rw [continuous_def]
    intro s hs
    rw [isOpen_m5_iff]
    refine ⟨fun ha ↦ (isOpen_zigzag_iff s).mp hs (Or.inr ⟨by decide, Or.inl rfl⟩) ha,
      fun hb ↦ (isOpen_zigzag_iff s).mp hs (Or.inr ⟨by decide, Or.inr rfl⟩) hb,
      fun hx ↦ ⟨(isOpen_zigzag_iff s).mp hs (Or.inr ⟨by decide, Or.inr rfl⟩) hx,
        (isOpen_zigzag_iff s).mp hs (Or.inr ⟨by decide, Or.inl rfl⟩) hx⟩⟩

/-! ### Single-interval subdivision as a pullback of `M → Λ` -/

private def m5MinOpen : M5 → Set M5
  | .a => {.a, .u}
  | .u => {.u}
  | .x => {.u, .x, .v}
  | .v => {.v}
  | .b => {.b, .v}

private lemma isOpen_m5MinOpen (m : M5) : IsOpen (m5MinOpen m) := by
  cases m <;> rw [isOpen_m5_iff] <;> simp [m5MinOpen]

private lemma mem_m5MinOpen_self (m : M5) : m ∈ m5MinOpen m := by
  cases m <;> simp [m5MinOpen]

private def collapseAt (N j : ℕ) (hj : j < N) (i : Zigzag (N + 1)) : Zigzag N :=
  if h1 : i.idx.val ≤ 2 * j then ⟨⟨i.idx.val, by omega⟩⟩
  else if h2 : i.idx.val ≤ 2 * j + 3 then ⟨⟨2 * j + 1, by omega⟩⟩
  else ⟨⟨i.idx.val - 2, by omega⟩⟩

private lemma collapseAt_val (N j : ℕ) (hj : j < N) (i : Zigzag (N + 1)) :
    (collapseAt N j hj i).idx.val =
      if i.idx.val ≤ 2 * j then i.idx.val
      else if i.idx.val ≤ 2 * j + 3 then 2 * j + 1
      else i.idx.val - 2 := by
  dsimp only [collapseAt]
  split_ifs <;> rfl

private def collapseQX (N j : ℕ) (i : Zigzag (N + 1)) : M5 :=
  if i.idx.val ≤ 2 * j then .a
  else if i.idx.val = 2 * j + 1 then .u
  else if i.idx.val = 2 * j + 2 then .x
  else if i.idx.val = 2 * j + 3 then .v
  else .b

private def collapseQY (N j : ℕ) (i : Zigzag N) : Lambda3 :=
  if i.idx.val ≤ 2 * j then .a
  else if i.idx.val = 2 * j + 1 then .u
  else .b

private lemma continuous_collapseAt (N j : ℕ) (hj : j < N) :
    Continuous (collapseAt N j hj) := by
  rw [continuous_zigzag_iff]
  rintro x y (rfl | ⟨hxodd, hrel⟩)
  · exact zigzagRel_refl _
  · by_cases heq : collapseAt N j hj x = collapseAt N j hj y
    · exact Or.inl heq
    · right
      have hne : (collapseAt N j hj x).idx.val ≠ (collapseAt N j hj y).idx.val :=
        fun h ↦ heq (Zigzag.ext (Fin.ext h))
      rw [collapseAt_val, collapseAt_val] at hne ⊢
      split_ifs at hne ⊢ <;> omega

private lemma continuous_collapseQX (N j : ℕ) : Continuous (collapseQX N j) := by
  rw [continuous_to_m5_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert isClosed_zigzag_le (k := N + 1) (2 * j) (by omega) using 1
    ext x; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, collapseQX]
    split_ifs <;> simp <;> omega
  · convert isClosed_zigzag_ge (k := N + 1) (2 * j + 4) (by omega) using 1
    ext x; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, collapseQX]
    split_ifs <;> simp <;> omega
  · convert isOpen_zigzag_lt (k := N + 1) (2 * j + 2) (by omega) using 1
    ext x; simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, collapseQX]
    split_ifs <;> simp <;> omega
  · convert isOpen_zigzag_gt (k := N + 1) (2 * j + 2) (by omega) using 1
    ext x; simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, collapseQX]
    split_ifs <;> simp <;> omega

private lemma continuous_collapseQY (N j : ℕ) : Continuous (collapseQY N j) := by
  rw [continuous_to_lambda3_iff]
  constructor
  · convert isClosed_zigzag_le (k := N) (2 * j) (by omega) using 1
    ext x; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, collapseQY]
    split_ifs <;> simp <;> omega
  · convert isClosed_zigzag_ge (k := N) (2 * j + 2) (by omega) using 1
    ext x; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, collapseQY]
    split_ifs <;> simp <;> omega

private lemma collapse_comm (N j : ℕ) (hj : j < N) (x : Zigzag (N + 1)) :
    (m5ToLambda3.{u} (ULift.up (collapseQX N j x))).down =
      collapseQY N j (collapseAt N j hj x) := by
  rw [m5ToLambda3_apply]
  dsimp only [collapseQX, collapseQY]
  rw [collapseAt_val]
  split_ifs <;> first | rfl | omega

private lemma collapse_zigzagRel_of_proj (N j : ℕ) (hj : j < N) (x y : Zigzag (N + 1))
    (hm : collapseQX N j x ∈ m5MinOpen (collapseQX N j y))
    (hz : zigzagRel (collapseAt N j hj x) (collapseAt N j hj y)) :
    zigzagRel x y := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  · right
    have hne : x.idx.val ≠ y.idx.val := fun h ↦ hxy (Zigzag.ext (Fin.ext h))
    simp only [collapseQX] at hm
    rcases hz with heq | ⟨hodd, hrel⟩
    · have hval : (collapseAt N j hj x).idx.val = (collapseAt N j hj y).idx.val :=
        congrArg (fun z : Zigzag N ↦ z.idx.val) heq
      rw [collapseAt_val, collapseAt_val] at hval
      split_ifs at hval hm <;>
        simp only [m5MinOpen, mem_insert_iff, mem_singleton_iff] at hm <;>
        first | omega | (simp at hm)
    · rw [collapseAt_val] at hodd
      rw [collapseAt_val, collapseAt_val] at hrel
      split_ifs at hodd hrel hm <;>
        simp only [m5MinOpen, mem_insert_iff, mem_singleton_iff] at hm <;>
        first | omega | (simp at hm)

private lemma collapse_uniq (N j : ℕ) (hj : j < N) {x₁ x₂ : Zigzag (N + 1)}
    (hq : collapseQX N j x₁ = collapseQX N j x₂)
    (hc : collapseAt N j hj x₁ = collapseAt N j hj x₂) : x₁ = x₂ := by
  have hval : (collapseAt N j hj x₁).idx.val = (collapseAt N j hj x₂).idx.val :=
    congrArg (fun z : Zigzag N ↦ z.idx.val) hc
  rw [collapseAt_val, collapseAt_val] at hval
  simp only [collapseQX] at hq
  ext
  split_ifs at hval hq <;> omega

private def collapseAtTop (N j : ℕ) (hj : j < N) :
    TopCat.of (ULift.{u} (Zigzag (N + 1))) ⟶ TopCat.of (ULift.{u} (Zigzag N)) :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (collapseAt N j hj x.down),
    continuous_uliftUp.comp ((continuous_collapseAt N j hj).comp continuous_uliftDown)⟩

private lemma hasLiftingProperty_collapseAtTop {A B : TopCat.{u}} (f : A ⟶ B)
    (hf : HasLiftingProperty f m5ToLambda3.{u}) (N j : ℕ) (hj : j < N) :
    HasLiftingProperty f (collapseAtTop.{u} N j hj) := by
  let qX : TopCat.of (ULift.{u} (Zigzag (N + 1))) ⟶ m5Top.{u} :=
    TopCat.ofHom ⟨fun x ↦ ULift.up (collapseQX N j x.down),
      continuous_uliftUp.comp ((continuous_collapseQX N j).comp continuous_uliftDown)⟩
  let qY : TopCat.of (ULift.{u} (Zigzag N)) ⟶ lambda3Top.{u} :=
    TopCat.ofHom ⟨fun x ↦ ULift.up (collapseQY N j x.down),
      continuous_uliftUp.comp ((continuous_collapseQY N j).comp continuous_uliftDown)⟩
  refine hasLiftingProperty_of_pullback_right qX qY ?_ ?_ ?_ hf
  · intro Z u v hsq
    let wFun : Z → Zigzag (N + 1) := fun z ↦
      if h1 : (v z).down.idx.val ≤ 2 * j then ⟨⟨(v z).down.idx.val, by omega⟩⟩
      else if h2 : (v z).down.idx.val = 2 * j + 1 then
        match (u z).down with
        | .x => ⟨⟨2 * j + 2, by omega⟩⟩
        | .v => ⟨⟨2 * j + 3, by omega⟩⟩
        | _ => ⟨⟨2 * j + 1, by omega⟩⟩
      else ⟨⟨(v z).down.idx.val + 2, by omega⟩⟩
    have hw_qX : ∀ z, collapseQX N j (wFun z) = (u z).down := by
      intro z
      have hsqz : (m5ToLambda3.{u} (u z)).down = collapseQY N j (v z).down :=
        congrArg ULift.down (hsq z)
      rw [m5ToLambda3_apply] at hsqz
      dsimp only [collapseQY] at hsqz
      by_cases h1 : (v z).down.idx.val ≤ 2 * j
      · simp only [h1, ↓reduceIte] at hsqz
        have hwz : wFun z = ⟨⟨(v z).down.idx.val, by omega⟩⟩ := by simp [wFun, h1]
        rw [hwz]
        cases hu : (u z).down <;> simp [hu] at hsqz
        simp [collapseQX, h1]
      · by_cases h2 : (v z).down.idx.val = 2 * j + 1
        · simp only [h2, ↓reduceIte] at hsqz
          have hwz : wFun z = match (u z).down with
              | .x => ⟨⟨2 * j + 2, by omega⟩⟩
              | .v => ⟨⟨2 * j + 3, by omega⟩⟩
              | _ => ⟨⟨2 * j + 1, by omega⟩⟩ := by simp [wFun, h2]
          rw [hwz]
          cases hu : (u z).down <;> simp [hu] at hsqz <;>
            simp only [collapseQX] <;> split_ifs <;> first | rfl | omega
        · simp only [h1, h2, ↓reduceIte] at hsqz
          have hwz : wFun z = ⟨⟨(v z).down.idx.val + 2, by omega⟩⟩ := by simp [wFun, h1, h2]
          rw [hwz]
          cases hu : (u z).down <;> simp [hu] at hsqz
          simp only [collapseQX]; split_ifs <;> first | rfl | omega
    have hw_col : ∀ z, collapseAt N j hj (wFun z) = (v z).down := by
      intro z
      ext
      rw [collapseAt_val]
      by_cases h1 : (v z).down.idx.val ≤ 2 * j
      · have hwz : (wFun z).idx.val = (v z).down.idx.val := by simp [wFun, h1]
        rw [hwz]; simp [h1]
      · by_cases h2 : (v z).down.idx.val = 2 * j + 1
        · have hwz : wFun z = match (u z).down with
              | .x => ⟨⟨2 * j + 2, by omega⟩⟩
              | .v => ⟨⟨2 * j + 3, by omega⟩⟩
              | _ => ⟨⟨2 * j + 1, by omega⟩⟩ := by simp [wFun, h2]
          rw [hwz]
          cases (u z).down <;> dsimp only <;> split_ifs <;> omega
        · have hwz : (wFun z).idx.val = (v z).down.idx.val + 2 := by simp [wFun, h1, h2]
          rw [hwz]; split_ifs <;> omega
    have hw_cont : Continuous wFun := by
      rw [continuous_def]
      intro s hs
      have heq : wFun ⁻¹' s =
          ⋃ c ∈ s, ((fun z ↦ (u z).down) ⁻¹' m5MinOpen (collapseQX N j c) ∩
            (fun z ↦ (v z).down) ⁻¹' {y | zigzagRel y (collapseAt N j hj c)}) := by
        ext z
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
        constructor
        · intro hz
          exact ⟨wFun z, hz, hw_qX z ▸ mem_m5MinOpen_self _, hw_col z ▸ zigzagRel_refl _⟩
        · rintro ⟨c, hc, hmu, hzv⟩
          rw [← hw_qX z] at hmu
          rw [← hw_col z] at hzv
          exact (isOpen_zigzag_iff s).mp hs (collapse_zigzagRel_of_proj N j hj _ c hmu hzv) hc
      rw [heq]
      refine isOpen_biUnion fun c _ ↦ IsOpen.inter ?_ ?_
      · exact (isOpen_m5MinOpen _).preimage (continuous_uliftDown.comp u.hom.continuous)
      · exact (isOpen_zigzagMinOpen _).preimage (continuous_uliftDown.comp v.hom.continuous)
    exact ⟨TopCat.ofHom ⟨fun z ↦ ULift.up (wFun z), continuous_uliftUp.comp hw_cont⟩,
      fun z ↦ ULift.ext (hw_qX z), fun z ↦ ULift.ext (hw_col z)⟩
  · intro x₁ x₂ hq hc
    exact ULift.ext (collapse_uniq N j hj (congrArg ULift.down hq) (congrArg ULift.down hc))
  · intro x
    exact ULift.ext (collapse_comm.{u} N j hj x.down)

/-! ### Dyadic bonding maps `subdivBond n : Λ_{n+1} → Λ_n` -/

/-- Bonding map `Λ_{n+1} → Λ_n` collapsing each subdivided interval `{4k+1, 4k+2, 4k+3}` to
`2k+1` and sending `4k ↦ 2k`. -/
def subdivBond (n : ℕ) (i : SubdivSpace (n + 1)) : SubdivSpace n :=
  ⟨⟨if i.idx.val % 4 = 0 then 2 * (i.idx.val / 4) else 2 * (i.idx.val / 4) + 1, by
    have hi : i.idx.val < 2 * 2 ^ (n + 1) + 1 := i.idx.isLt
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    split_ifs <;> omega⟩⟩

lemma subdivBond_idx_val (n : ℕ) (i : SubdivSpace (n + 1)) :
    (subdivBond n i).idx.val =
      if i.idx.val % 4 = 0 then 2 * (i.idx.val / 4) else 2 * (i.idx.val / 4) + 1 := by
  rfl

lemma continuous_subdivBond (n : ℕ) : Continuous (subdivBond n) := by
  rw [continuous_zigzag_iff]
  rintro x y (rfl | ⟨hxodd, hrel⟩)
  · exact zigzagRel_refl _
  · by_cases heq : subdivBond n x = subdivBond n y
    · exact Or.inl heq
    · right
      have hne : (subdivBond n x).idx.val ≠ (subdivBond n y).idx.val :=
        fun h ↦ heq (Zigzag.ext (Fin.ext h))
      rw [subdivBond_idx_val, subdivBond_idx_val] at hne ⊢
      split_ifs at hne ⊢ <;> omega

/-- The bonding map `Λ_{n+1} ⟶ Λ_n` in `TopCat.{u}`. -/
def subdivBondTop (n : ℕ) : subdivTop.{u} (n + 1) ⟶ subdivTop.{u} n :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (subdivBond n x.down),
    continuous_uliftUp.comp ((continuous_subdivBond n).comp continuous_uliftDown)⟩

@[simp]
lemma subdivBondTop_apply (n : ℕ) (x : subdivTop.{u} (n + 1)) :
    subdivBondTop.{u} n x = ULift.up (subdivBond n x.down) := by
  rfl

private def partialBond (K m : ℕ) (hm : m ≤ K) (i : Zigzag (K + m)) : Zigzag K :=
  if h : i.idx.val < 4 * m then
    ⟨⟨if i.idx.val % 4 = 0 then 2 * (i.idx.val / 4) else 2 * (i.idx.val / 4) + 1, by
      split_ifs <;> omega⟩⟩
  else
    ⟨⟨i.idx.val - 2 * m, by omega⟩⟩

private lemma partialBond_val (K m : ℕ) (hm : m ≤ K) (i : Zigzag (K + m)) :
    (partialBond K m hm i).idx.val =
      if i.idx.val < 4 * m then
        if i.idx.val % 4 = 0 then 2 * (i.idx.val / 4) else 2 * (i.idx.val / 4) + 1
      else i.idx.val - 2 * m := by
  dsimp only [partialBond]
  split_ifs <;> rfl

private lemma partialBond_zero (K : ℕ) (i : Zigzag (K + 0)) :
    partialBond K 0 (Nat.zero_le K) i = i := by
  ext; rw [partialBond_val]; simp

private lemma partialBond_succ (K m : ℕ) (hm : m + 1 ≤ K) (i : Zigzag (K + m + 1)) :
    partialBond K (m + 1) hm i =
      partialBond K m (Nat.le_of_succ_le hm)
        (collapseAt (K + m) (2 * m) (by omega) i) := by
  ext
  rw [partialBond_val, partialBond_val, collapseAt_val]
  split_ifs <;> omega

private lemma continuous_partialBond (K : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ K), Continuous (partialBond K m hm)
  | 0, _ => by
      rw [show partialBond K 0 (Nat.zero_le K) = id from funext (partialBond_zero K)]
      exact continuous_id
  | m + 1, hm => by
      have heq : partialBond K (m + 1) hm =
          partialBond K m (Nat.le_of_succ_le hm) ∘ collapseAt (K + m) (2 * m) (by omega) :=
        funext (partialBond_succ K m hm)
      rw [heq]
      exact (continuous_partialBond K m (Nat.le_of_succ_le hm)).comp
        (continuous_collapseAt (K + m) (2 * m) (by omega))

private def partialBondTop (K m : ℕ) (hm : m ≤ K) :
    TopCat.of (ULift.{u} (Zigzag (K + m))) ⟶ TopCat.of (ULift.{u} (Zigzag K)) :=
  TopCat.ofHom ⟨fun x ↦ ULift.up (partialBond K m hm x.down),
    continuous_uliftUp.comp ((continuous_partialBond K m hm).comp continuous_uliftDown)⟩

private lemma hasLiftingProperty_partialBondTop {A B : TopCat.{u}} (f : A ⟶ B)
    (hf : HasLiftingProperty f m5ToLambda3.{u}) (K : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ K), HasLiftingProperty f (partialBondTop.{u} K m hm)
  | 0, _ => by
      have heq : partialBondTop.{u} K 0 (Nat.zero_le K) = 𝟙 _ := by
        apply TopCat.ext; intro ⟨x⟩; exact ULift.ext (partialBond_zero K x)
      rw [heq]
      exact hasLiftingProperty_id_right f
  | m + 1, hm => by
      have heq : partialBondTop.{u} K (m + 1) hm =
          collapseAtTop.{u} (K + m) (2 * m) (by omega) ≫
            partialBondTop.{u} K m (Nat.le_of_succ_le hm) := by
        apply TopCat.ext; intro ⟨x⟩; exact ULift.ext (partialBond_succ K m hm x)
      rw [heq]
      exact hasLiftingProperty_comp_right
        (hasLiftingProperty_collapseAtTop f hf (K + m) (2 * m) (by omega))
        (hasLiftingProperty_partialBondTop f hf K m (Nat.le_of_succ_le hm))

/-- Every dyadic bonding map `Λ_{n+1} ⟶ Λ_n` lies in `{M → Λ}^{lr}`. -/
theorem subdivBondTop_mem_rlp_llp (n : ℕ) :
    m5ToLambda3Prop.{u}.llp.rlp (subdivBondTop.{u} n) := by
  intro A B f hf
  rw [llp_m5ToLambda3Prop_iff] at hf
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  let eZig : Zigzag (2 ^ (n + 1)) ≃ₜ Zigzag (2 ^ n + 2 ^ n) :=
    { toFun := fun x ↦ ⟨⟨x.idx.val, by omega⟩⟩
      invFun := fun x ↦ ⟨⟨x.idx.val, by omega⟩⟩
      left_inv := fun ⟨⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩⟩ ↦ rfl
      continuous_toFun := (continuous_zigzag_iff _).mpr fun _ _ h ↦ by
        rcases h with rfl | ⟨h1, h2⟩; · exact zigzagRel_refl _
        · exact Or.inr ⟨h1, h2⟩
      continuous_invFun := (continuous_zigzag_iff _).mpr fun _ _ h ↦ by
        rcases h with rfl | ⟨h1, h2⟩; · exact zigzagRel_refl _
        · exact Or.inr ⟨h1, h2⟩ }
  let eLift := uliftHomeo.{u} eZig
  have hfac : subdivBondTop.{u} n =
      (TopCat.ofHom ⟨eLift, eLift.continuous⟩ : subdivTop.{u} (n + 1) ⟶ _) ≫
        partialBondTop.{u} (2 ^ n) (2 ^ n) le_rfl := by
    apply TopCat.ext; intro ⟨x⟩
    apply ULift.ext
    ext
    change (subdivBond n x).idx.val = (partialBond (2 ^ n) (2 ^ n) le_rfl (eZig x)).idx.val
    rw [subdivBond_idx_val, partialBond_val]
    have hx : x.idx.val < 2 * 2 ^ (n + 1) + 1 := x.idx.isLt
    change _ = if x.idx.val < 4 * 2 ^ n then
      if x.idx.val % 4 = 0 then 2 * (x.idx.val / 4) else 2 * (x.idx.val / 4) + 1
      else x.idx.val - 2 * 2 ^ n
    split_ifs <;> omega
  rw [hfac]
  exact hasLiftingProperty_comp_right
    (hasLiftingProperty_of_homeo_right eLift)
    (hasLiftingProperty_partialBondTop f hf (2 ^ n) (2 ^ n) le_rfl)

/-! ### The inverse limit `Λ_ω` and its lifting properties -/

/-- The inverse limit `Λ_ω = lim (⋯ → Λ_{n+1} → Λ_n → ⋯ → Λ_0)` of dyadic subdivisions. -/
@[ext]
structure LambdaOmega : Type where
  /-- Component in `Λ_n` for each `n : ℕ`. -/
  val : ∀ n : ℕ, SubdivSpace n
  /-- Compatibility with the dyadic bonding maps. -/
  compat : ∀ n : ℕ, subdivBond n (val (n + 1)) = val n

instance : TopologicalSpace LambdaOmega :=
  TopologicalSpace.induced LambdaOmega.val inferInstance

lemma continuous_lambdaOmega_val (n : ℕ) : Continuous (fun s : LambdaOmega ↦ s.val n) :=
  (continuous_apply n).comp continuous_induced_dom

lemma continuous_to_lambdaOmega_iff {X : Type*} [TopologicalSpace X] (f : X → LambdaOmega) :
    Continuous f ↔ ∀ n : ℕ, Continuous (fun x ↦ (f x).val n) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

/-- Universe-lifted `TopCat` object of `Λ_ω`. -/
abbrev lambdaOmegaTop : TopCat.{u} := TopCat.of (ULift.{u} LambdaOmega)

/-- Canonical projection `Λ_ω ⟶ Λ_k` in `TopCat.{u}`. -/
def lambdaOmegaProj (k : ℕ) : lambdaOmegaTop.{u} ⟶ subdivTop.{u} k :=
  TopCat.ofHom ⟨fun s ↦ ULift.up (s.down.val k),
    continuous_uliftUp.comp ((continuous_lambdaOmega_val k).comp continuous_uliftDown)⟩

@[simp]
lemma lambdaOmegaProj_apply (k : ℕ) (s : lambdaOmegaTop.{u}) :
    lambdaOmegaProj.{u} k s = ULift.up (s.down.val k) := by
  rfl

private def subdivBondTo {n m : ℕ} (h : n ≤ m) (x : SubdivSpace m) : SubdivSpace n :=
  if heq : n = m then heq ▸ x
  else subdivBond n (subdivBondTo (Nat.succ_le_of_lt (lt_of_le_of_ne h heq)) x)
termination_by m - n

private lemma subdivBondTo_self {n : ℕ} (x : SubdivSpace n) :
    subdivBondTo (le_refl n) x = x := by
  rw [subdivBondTo]; simp

private lemma subdivBondTo_step {n m : ℕ} (h : n + 1 ≤ m) (x : SubdivSpace m) :
    subdivBond n (subdivBondTo h x) = subdivBondTo (Nat.le_of_succ_le h) x := by
  conv_rhs => rw [subdivBondTo]
  have hne : n ≠ m := by omega
  simp [hne]

private lemma continuous_subdivBondTo {n m : ℕ} (h : n ≤ m) :
    Continuous (subdivBondTo h) := by
  by_cases heq : n = m
  · subst heq
    rw [show subdivBondTo h = id from funext subdivBondTo_self]
    exact continuous_id
  · have hlt : n + 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_ne h heq)
    rw [show subdivBondTo h = subdivBond n ∘ subdivBondTo hlt from
      funext fun x ↦ (subdivBondTo_step hlt x).symm]
    exact (continuous_subdivBond n).comp (continuous_subdivBondTo hlt)
termination_by m - n

private lemma subdivBondTo_compat (s : LambdaOmega) {n m : ℕ} (h : n ≤ m) :
    subdivBondTo h (s.val m) = s.val n := by
  by_cases heq : n = m
  · subst heq; exact subdivBondTo_self _
  · have hlt : n + 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_ne h heq)
    rw [← subdivBondTo_step hlt, subdivBondTo_compat s hlt, s.compat n]
termination_by m - n

private def castSubdiv {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : SubdivSpace n₁) : SubdivSpace n₂ :=
  h ▸ x

private lemma castSubdiv_idx {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : SubdivSpace n₁) :
    (castSubdiv h x).idx.val = x.idx.val := by
  subst h; rfl

private lemma continuous_castSubdiv {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    Continuous (castSubdiv h) := by
  subst h; exact continuous_id

private lemma subdiv_idx_congr {F : ℕ → ℕ} (f : ∀ m : ℕ, SubdivSpace (F m))
    {m₁ m₂ : ℕ} (h : m₁ = m₂) : (f m₁).idx.val = (f m₂).idx.val := by
  subst h; rfl

private lemma subdivBond_idx_congr {n₁ n₂ : ℕ} (x : SubdivSpace (n₁ + 1)) (y : SubdivSpace (n₂ + 1))
    (h : x.idx.val = y.idx.val) : (subdivBond n₁ x).idx.val = (subdivBond n₂ y).idx.val := by
  rw [subdivBond_idx_val, subdivBond_idx_val, h]

/-- Every projection `Λ_ω ⟶ Λ_k` lies in `{M → Λ}^{lr}`. -/
theorem lambdaOmegaProj_mem_rlp_llp (k : ℕ) :
    m5ToLambda3Prop.{u}.llp.rlp (lambdaOmegaProj.{u} k) := by
  intro A B f hf
  rw [hasLiftingProperty_topCat_iff]
  intro t b hsq
  have hbond : ∀ n, HasLiftingProperty f (subdivBondTop.{u} n) :=
    fun n ↦ subdivBondTop_mem_rlp_llp.{u} n f hf
  let Step (m : ℕ) :=
    { l : B ⟶ subdivTop.{u} (k + m) // ∀ a, l (f a) = lambdaOmegaProj.{u} (k + m) (t a) }
  have hstep : ∀ (m : ℕ) (s : Step m),
      ∃ l' : B ⟶ subdivTop.{u} (k + (m + 1)),
        (∀ a, l' (f a) = lambdaOmegaProj.{u} (k + (m + 1)) (t a)) ∧
        (∀ x, subdivBondTop.{u} (k + m) (l' x) = s.1 x) := by
    intro m s
    exact (hasLiftingProperty_topCat_iff f (subdivBondTop.{u} (k + m))).mp (hbond (k + m))
      (t ≫ lambdaOmegaProj.{u} (k + (m + 1))) s.1 fun a ↦ by
        change subdivBondTop.{u} (k + m) (lambdaOmegaProj.{u} (k + (m + 1)) (t a)) = s.1 (f a)
        rw [s.2 a, subdivBondTop_apply, lambdaOmegaProj_apply, lambdaOmegaProj_apply]
        exact congrArg ULift.up ((t a).down.compat (k + m))
  let seq : ∀ m : ℕ, Step m := Nat.rec
    ⟨b, fun a ↦ (hsq a).symm⟩
    (fun m prev ↦ ⟨(hstep m prev).choose, (hstep m prev).choose_spec.1⟩)
  have hseq_compat : ∀ m x,
      subdivBond (k + m) ((seq (m + 1)).1 x).down = ((seq m).1 x).down :=
    fun m x ↦ congrArg ULift.down ((hstep m (seq m)).choose_spec.2 x)
  let hLevel (n : ℕ) (x : B) : SubdivSpace n :=
    if hle : n ≤ k then subdivBondTo hle (b x).down
    else castSubdiv (by omega : k + (n - k) = n) ((seq (n - k)).1 x).down
  have hLevel_cont : ∀ n : ℕ, Continuous (hLevel n) := by
    intro n
    dsimp only [hLevel]
    split_ifs with hle
    · exact (continuous_subdivBondTo hle).comp (continuous_uliftDown.comp b.hom.continuous)
    · exact (continuous_castSubdiv _).comp
        (continuous_uliftDown.comp (seq (n - k)).1.hom.continuous)
  have hLevel_compat : ∀ n x, subdivBond n (hLevel (n + 1) x) = hLevel n x := by
    intro n x
    dsimp only [hLevel]
    by_cases h1 : n + 1 ≤ k
    · have h0 : n ≤ k := Nat.le_of_succ_le h1
      simp only [h1, h0, ↓reduceDIte]
      exact subdivBondTo_step h1 (b x).down
    · by_cases h0 : n ≤ k
      · have hnk : n = k := by omega
        subst hnk
        simp only [h1, h0, ↓reduceDIte, subdivBondTo_self]
        ext
        have hidx : (castSubdiv (by omega : n + (n + 1 - n) = n + 1)
            ((seq (n + 1 - n)).1 x).down).idx.val = ((seq 1).1 x).down.idx.val := by
          rw [castSubdiv_idx]
          exact subdiv_idx_congr (F := fun m ↦ n + m)
            (fun m ↦ ((seq m).1 x).down) (show n + 1 - n = 1 by omega)
        calc
          (subdivBond n _).idx.val = (subdivBond (n + 0) ((seq 1).1 x).down).idx.val :=
            subdivBond_idx_congr _ _ hidx
          _ = ((seq 0).1 x).down.idx.val := congrArg (fun z : SubdivSpace n ↦ z.idx.val)
            (hseq_compat 0 x)
          _ = (b x).down.idx.val := rfl
      · simp only [h1, h0, ↓reduceDIte]
        ext
        have hidx : (castSubdiv (by omega : k + (n + 1 - k) = n + 1)
            ((seq (n + 1 - k)).1 x).down).idx.val = ((seq ((n - k) + 1)).1 x).down.idx.val := by
          rw [castSubdiv_idx]
          exact subdiv_idx_congr (fun m ↦ ((seq m).1 x).down) (by omega)
        calc
          (subdivBond n _).idx.val =
              (subdivBond (k + (n - k)) ((seq ((n - k) + 1)).1 x).down).idx.val :=
            subdivBond_idx_congr _ _ hidx
          _ = ((seq (n - k)).1 x).down.idx.val :=
            congrArg (fun z : SubdivSpace (k + (n - k)) ↦ z.idx.val) (hseq_compat (n - k) x)
          _ = (castSubdiv (by omega : k + (n - k) = n) ((seq (n - k)).1 x).down).idx.val :=
            (castSubdiv_idx _ _).symm
  let hMap : B ⟶ lambdaOmegaTop.{u} :=
    TopCat.ofHom ⟨fun x ↦ ULift.up ⟨fun n ↦ hLevel n x, fun n ↦ hLevel_compat n x⟩,
      continuous_uliftUp.comp ((continuous_to_lambdaOmega_iff _).mpr hLevel_cont)⟩
  refine ⟨hMap, fun a ↦ ?_, fun x ↦ ?_⟩
  · apply ULift.ext
    apply LambdaOmega.ext
    funext n
    change hLevel n (f a) = (t a).down.val n
    dsimp only [hLevel]
    split_ifs with hle
    · have hba : (b (f a)).down = (t a).down.val k := congrArg ULift.down (hsq a).symm
      rw [hba, subdivBondTo_compat]
    · have hfa : ((seq (n - k)).1 (f a)).down = (t a).down.val (k + (n - k)) :=
        congrArg ULift.down ((seq (n - k)).2 a)
      rw [hfa]
      ext
      rw [castSubdiv_idx]
      exact subdiv_idx_congr (fun m ↦ (t a).down.val m) (by omega)
  · apply ULift.ext
    change hLevel k x = (b x).down
    dsimp only [hLevel]
    simp [subdivBondTo_self]

/-- The terminal map `Λ_ω ⟶ {•}` lies in `{M → Λ, Λ → •}^{lr}`. -/
theorem lambdaOmegaToPt_mem_rlp_llp :
    contractibleGenProp.{u}.llp.rlp (toPt lambdaOmegaTop.{u}) := by
  intro A B f hf
  rw [llp_contractibleGenProp_iff] at hf
  have hproj : HasLiftingProperty f (lambdaOmegaProj.{u} 0) :=
    lambdaOmegaProj_mem_rlp_llp.{u} 0 f ((llp_m5ToLambda3Prop_iff f).mpr hf.1)
  let eLift := uliftHomeo.{u} subdiv0HomeoLambda3
  have hcomp : toPt lambdaOmegaTop.{u} =
      lambdaOmegaProj.{u} 0 ≫
        (TopCat.ofHom ⟨eLift, eLift.continuous⟩ : subdivTop.{u} 0 ⟶ lambda3Top.{u}) ≫
        lambda3ToPt.{u} :=
    (toPt_eq _).symm
  rw [hcomp]
  exact hasLiftingProperty_comp_right hproj
    (hasLiftingProperty_comp_right (hasLiftingProperty_of_homeo_right eLift) hf.2)

/-! ### Dyadic intervals and retraction `[-1, 1] → Λ_ω → [-1, 1]` -/

/-- The `k`-th dyadic subdivision point `-1 + 2k / 2^n` of `[-1, 1]` at level `n`. -/
noncomputable def dyadicPt (n k : ℕ) : ℝ := -1 + 2 * (k : ℝ) / (2 : ℝ) ^ n

private lemma two_pow_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n

private lemma dyadicPt_zero (n : ℕ) : dyadicPt n 0 = -1 := by simp [dyadicPt]

private lemma dyadicPt_pow (n : ℕ) : dyadicPt n (2 ^ n) = 1 := by
  have hpos : (2 : ℝ) ^ n ≠ 0 := ne_of_gt (two_pow_pos n)
  simp only [dyadicPt, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hpos]; ring

private lemma dyadicPt_le_iff (n k₁ k₂ : ℕ) : dyadicPt n k₁ ≤ dyadicPt n k₂ ↔ k₁ ≤ k₂ := by
  simp only [dyadicPt, add_le_add_iff_left]
  rw [div_le_div_iff_of_pos_right (two_pow_pos n)]; norm_cast; omega

private lemma dyadicPt_succ_two_mul (n k : ℕ) : dyadicPt (n + 1) (2 * k) = dyadicPt n k := by
  have hpos : (2 : ℝ) ^ n ≠ 0 := ne_of_gt (two_pow_pos n)
  simp only [dyadicPt, Nat.cast_mul, Nat.cast_ofNat, pow_succ]; field_simp [hpos]

private lemma dyadicPt_diff (n k : ℕ) : dyadicPt n (k + 1) - dyadicPt n k = 2 / (2 : ℝ) ^ n := by
  have hpos : (2 : ℝ) ^ n ≠ 0 := ne_of_gt (two_pow_pos n)
  simp only [dyadicPt, Nat.cast_add, Nat.cast_one]; field_simp [hpos]; ring

/-- Left endpoint of the closed dyadic interval represented by `c ∈ Λ_n`. -/
noncomputable def subdivLeft (n : ℕ) (c : SubdivSpace n) : ℝ := dyadicPt n (c.idx.val / 2)

/-- Right endpoint of the closed dyadic interval represented by `c ∈ Λ_n`. -/
noncomputable def subdivRight (n : ℕ) (c : SubdivSpace n) : ℝ := dyadicPt n ((c.idx.val + 1) / 2)

private lemma neg_one_le_subdivLeft (n : ℕ) (c : SubdivSpace n) : -1 ≤ subdivLeft n c := by
  rw [subdivLeft, ← dyadicPt_zero n, dyadicPt_le_iff]; exact Nat.zero_le _

private lemma subdivLeft_le_subdivRight (n : ℕ) (c : SubdivSpace n) :
    subdivLeft n c ≤ subdivRight n c := by
  rw [subdivLeft, subdivRight, dyadicPt_le_iff]; omega

private lemma subdivRight_le_one (n : ℕ) (c : SubdivSpace n) : subdivRight n c ≤ 1 := by
  rw [subdivRight, ← dyadicPt_pow n, dyadicPt_le_iff]; have := c.idx.isLt; omega

private lemma subdivRight_sub_subdivLeft_le (n : ℕ) (c : SubdivSpace n) :
    subdivRight n c - subdivLeft n c ≤ 2 / (2 : ℝ) ^ n := by
  simp only [subdivRight, subdivLeft]
  by_cases heven : c.idx.val % 2 = 0
  · rw [show (c.idx.val + 1) / 2 = c.idx.val / 2 by omega, sub_self]
    exact div_nonneg (by norm_num) (le_of_lt (two_pow_pos n))
  · rw [show (c.idx.val + 1) / 2 = c.idx.val / 2 + 1 by omega, dyadicPt_diff]

private lemma subdivLeft_subdivBond_le (n : ℕ) (c : SubdivSpace (n + 1)) :
    subdivLeft n (subdivBond n c) ≤ subdivLeft (n + 1) c := by
  rw [subdivLeft, subdivLeft, ← dyadicPt_succ_two_mul n, dyadicPt_le_iff, subdivBond_idx_val]
  split_ifs <;> omega

private lemma subdivRight_le_subdivRight_subdivBond (n : ℕ) (c : SubdivSpace (n + 1)) :
    subdivRight (n + 1) c ≤ subdivRight n (subdivBond n c) := by
  rw [subdivRight, subdivRight, ← dyadicPt_succ_two_mul n, dyadicPt_le_iff, subdivBond_idx_val]
  split_ifs <;> omega

private noncomputable def dyadicCoord (n : ℕ) (t : Set.Icc (-1 : ℝ) 1) : ℝ :=
  (t.1 + 1) / 2 * (2 : ℝ) ^ n

private lemma continuous_dyadicCoord (n : ℕ) : Continuous (dyadicCoord n) :=
  ((continuous_subtype_val.add continuous_const).div_const 2).mul continuous_const

private lemma dyadicCoord_nonneg (n : ℕ) (t : Set.Icc (-1 : ℝ) 1) : 0 ≤ dyadicCoord n t :=
  mul_nonneg (by linarith [t.2.1]) (le_of_lt (two_pow_pos n))

private lemma dyadicCoord_le (n : ℕ) (t : Set.Icc (-1 : ℝ) 1) :
    dyadicCoord n t ≤ (2 ^ n : ℕ) := by
  have h1 : (t.1 + 1) / 2 ≤ 1 := by linarith [t.2.2]
  simpa [dyadicCoord] using mul_le_mul_of_nonneg_right h1 (le_of_lt (two_pow_pos n))

private lemma dyadicCoord_succ (n : ℕ) (t : Set.Icc (-1 : ℝ) 1) :
    dyadicCoord (n + 1) t = 2 * dyadicCoord n t := by
  simp only [dyadicCoord, pow_succ]; ring

private lemma dyadicCoord_eq_iff (n k : ℕ) (t : Set.Icc (-1 : ℝ) 1) :
    dyadicCoord n t = (k : ℝ) ↔ t.1 = dyadicPt n k := by
  have hne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt (two_pow_pos n)
  simp only [dyadicCoord, dyadicPt]
  constructor
  · intro h; field_simp [hne] at h ⊢; linarith
  · intro h; rw [h]; field_simp [hne]; ring

private lemma dyadicPt_le_of_le_dyadicCoord (n k : ℕ) (t : Set.Icc (-1 : ℝ) 1)
    (h : (k : ℝ) ≤ dyadicCoord n t) : dyadicPt n k ≤ t.1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := two_pow_pos n
  simp only [dyadicCoord] at h
  have h1 : 2 * (k : ℝ) ≤ (t.1 + 1) * (2 : ℝ) ^ n := by linarith
  have h2 : 2 * (k : ℝ) / (2 : ℝ) ^ n ≤ t.1 + 1 := (div_le_iff₀ hpos).mpr h1
  simp only [dyadicPt]; linarith

private lemma le_dyadicPt_of_dyadicCoord_le (n k : ℕ) (t : Set.Icc (-1 : ℝ) 1)
    (h : dyadicCoord n t ≤ (k : ℝ)) : t.1 ≤ dyadicPt n k := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := two_pow_pos n
  simp only [dyadicCoord] at h
  have h1 : (t.1 + 1) * (2 : ℝ) ^ n ≤ 2 * (k : ℝ) := by linarith
  have h2 : t.1 + 1 ≤ 2 * (k : ℝ) / (2 : ℝ) ^ n := (le_div_iff₀ hpos).mpr h1
  simp only [dyadicPt]; linarith

/-- Canonical quotient map `[-1, 1] → Λ_n` sending `d_{n,k}` to `2k` and `(d_{n,k}, d_{n,k+1})`
to `2k + 1`. -/
noncomputable def intervalToSubdiv (n : ℕ) (t : Set.Icc (-1 : ℝ) 1) : SubdivSpace n :=
  let y := dyadicCoord n t
  let k := Nat.floor y
  if h : y = (k : ℝ) then
    ⟨⟨2 * k, by
      have hle : (k : ℝ) ≤ (2 ^ n : ℕ) := by rw [← h]; exact dyadicCoord_le n t
      have hk : k ≤ 2 ^ n := by exact_mod_cast hle
      omega⟩⟩
  else
    ⟨⟨2 * k + 1, by
      have hklt : (k : ℝ) < (2 ^ n : ℕ) :=
        lt_of_lt_of_le (lt_of_le_of_ne (Nat.floor_le (dyadicCoord_nonneg n t)) (Ne.symm h))
          (dyadicCoord_le n t)
      have hk : k < 2 ^ n := by exact_mod_cast hklt
      omega⟩⟩

private lemma intervalToSubdiv_eq_even_iff (n : ℕ) (t : Set.Icc (-1 : ℝ) 1)
    (k : ℕ) (hk : k ≤ 2 ^ n) :
    intervalToSubdiv n t = ⟨⟨2 * k, by omega⟩⟩ ↔ dyadicCoord n t = (k : ℝ) := by
  dsimp only [intervalToSubdiv]
  split_ifs with h
  · constructor
    · intro heq
      have hval : 2 * Nat.floor (dyadicCoord n t) = 2 * k :=
        congrArg (fun z : SubdivSpace n ↦ z.idx.val) heq
      rw [h, show Nat.floor (dyadicCoord n t) = k by omega]
    · intro hyk
      ext; dsimp only
      rw [hyk, Nat.floor_natCast]
  · constructor
    · intro heq
      have hval : 2 * Nat.floor (dyadicCoord n t) + 1 = 2 * k :=
        congrArg (fun z : SubdivSpace n ↦ z.idx.val) heq
      omega
    · intro hyk
      exfalso
      exact h (by rw [hyk, Nat.floor_natCast])

private lemma intervalToSubdiv_eq_odd_iff (n : ℕ) (t : Set.Icc (-1 : ℝ) 1)
    (k : ℕ) (hk : k < 2 ^ n) :
    intervalToSubdiv n t = ⟨⟨2 * k + 1, by omega⟩⟩ ↔
      (k : ℝ) < dyadicCoord n t ∧ dyadicCoord n t < (k : ℝ) + 1 := by
  have hy0 := dyadicCoord_nonneg n t
  dsimp only [intervalToSubdiv]
  split_ifs with h
  · constructor
    · intro heq
      have hval : 2 * Nat.floor (dyadicCoord n t) = 2 * k + 1 :=
        congrArg (fun z : SubdivSpace n ↦ z.idx.val) heq
      omega
    · rintro ⟨h1, h2⟩
      have hfl : Nat.floor (dyadicCoord n t) = k :=
        (Nat.floor_eq_iff hy0).mpr ⟨le_of_lt h1, h2⟩
      rw [hfl] at h; linarith
  · constructor
    · intro heq
      have hval : 2 * Nat.floor (dyadicCoord n t) + 1 = 2 * k + 1 :=
        congrArg (fun z : SubdivSpace n ↦ z.idx.val) heq
      have hfl : Nat.floor (dyadicCoord n t) = k := by omega
      have hle : (k : ℝ) ≤ dyadicCoord n t := hfl ▸ Nat.floor_le hy0
      have hne : dyadicCoord n t ≠ (k : ℝ) := hfl ▸ h
      exact ⟨lt_of_le_of_ne hle (Ne.symm hne), hfl ▸ Nat.lt_floor_add_one _⟩
    · rintro ⟨h1, h2⟩
      ext; dsimp only
      have hfl : Nat.floor (dyadicCoord n t) = k :=
        (Nat.floor_eq_iff hy0).mpr ⟨le_of_lt h1, h2⟩
      rw [hfl]

private lemma subdivLeft_le_val_of_intervalToSubdiv (n : ℕ) (t : Set.Icc (-1 : ℝ) 1) :
    subdivLeft n (intervalToSubdiv n t) ≤ t.1 ∧ t.1 ≤ subdivRight n (intervalToSubdiv n t) := by
  have hy0 := dyadicCoord_nonneg n t
  dsimp only [subdivLeft, subdivRight, intervalToSubdiv]
  split_ifs with h
  · dsimp only
    have hdiv1 : 2 * Nat.floor (dyadicCoord n t) / 2 = Nat.floor (dyadicCoord n t) := by omega
    have hdiv2 : (2 * Nat.floor (dyadicCoord n t) + 1) / 2 = Nat.floor (dyadicCoord n t) := by
      omega
    rw [hdiv1, hdiv2, (dyadicCoord_eq_iff n _ t).mp h]
    exact ⟨le_rfl, le_rfl⟩
  · dsimp only
    have hdiv1 : (2 * Nat.floor (dyadicCoord n t) + 1) / 2 = Nat.floor (dyadicCoord n t) := by
      omega
    have hdiv2 : (2 * Nat.floor (dyadicCoord n t) + 1 + 1) / 2 =
        Nat.floor (dyadicCoord n t) + 1 := by omega
    rw [hdiv1, hdiv2]
    exact ⟨dyadicPt_le_of_le_dyadicCoord n _ t (Nat.floor_le hy0),
      le_dyadicPt_of_dyadicCoord_le n _ t (by
        have := Nat.lt_floor_add_one (dyadicCoord n t); push_cast; linarith)⟩

lemma continuous_intervalToSubdiv (n : ℕ) : Continuous (intervalToSubdiv n) := by
  rw [continuous_to_zigzag_iff]
  intro c
  by_cases heven : c.idx.val % 2 = 0
  · set k := c.idx.val / 2
    have hk : k ≤ 2 ^ n := by have := c.idx.isLt; omega
    have hceq : c = ⟨⟨2 * k, by omega⟩⟩ := by ext; dsimp only; omega
    have hpre : intervalToSubdiv n ⁻¹' {x : SubdivSpace n | zigzagRel x c} =
        {t : Set.Icc (-1 : ℝ) 1 | (k : ℝ) - 1 < dyadicCoord n t} ∩
          {t : Set.Icc (-1 : ℝ) 1 | dyadicCoord n t < (k : ℝ) + 1} := by
      ext t
      simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff]
      rw [hceq]
      constructor
      · rintro (h0 | ⟨hodd, h1 | h2⟩)
        · have hy := (intervalToSubdiv_eq_even_iff n t k hk).mp h0
          constructor <;> linarith
        · dsimp only at h1
          have hlt : (intervalToSubdiv n t).idx.val < 2 * 2 ^ n + 1 :=
            (intervalToSubdiv n t).idx.isLt
          have heq' : intervalToSubdiv n t = ⟨⟨2 * k + 1, by omega⟩⟩ := by
            ext; dsimp only; omega
          have hy := (intervalToSubdiv_eq_odd_iff n t k (by omega)).mp heq'
          constructor <;> linarith
        · dsimp only at h2
          have hkpos : 0 < k := by omega
          have heq' : intervalToSubdiv n t = ⟨⟨2 * (k - 1) + 1, by omega⟩⟩ := by
            ext; dsimp only; omega
          have hy := (intervalToSubdiv_eq_odd_iff n t (k - 1) (by omega)).mp heq'
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.succ_le_of_lt hkpos), Nat.cast_one]
          rw [hcast] at hy
          constructor <;> linarith
      · rintro ⟨hL, hR⟩
        rcases lt_trichotomy (dyadicCoord n t) (k : ℝ) with hlt | heq | hgt
        · have hkpos : 0 < k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            have := dyadicCoord_nonneg n t
            rw [hk0, Nat.cast_zero] at hlt; linarith
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.succ_le_of_lt hkpos), Nat.cast_one]
          have heq' : intervalToSubdiv n t = ⟨⟨2 * (k - 1) + 1, by omega⟩⟩ :=
            (intervalToSubdiv_eq_odd_iff n t (k - 1) (by omega)).mpr ⟨by linarith, by linarith⟩
          rw [heq']
          exact Or.inr ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
        · exact Or.inl ((intervalToSubdiv_eq_even_iff n t k hk).mpr heq)
        · have hklt : k < 2 ^ n := by
            by_contra hge
            have hkeq : k = 2 ^ n := by omega
            have := dyadicCoord_le n t
            rw [hkeq] at hgt; linarith
          have heq' : intervalToSubdiv n t = ⟨⟨2 * k + 1, by omega⟩⟩ :=
            (intervalToSubdiv_eq_odd_iff n t k hklt).mpr ⟨hgt, hR⟩
          rw [heq']
          exact Or.inr ⟨by dsimp only; omega, Or.inl rfl⟩
    rw [hpre]
    exact (isOpen_lt continuous_const (continuous_dyadicCoord n)).inter
      (isOpen_lt (continuous_dyadicCoord n) continuous_const)
  · set k := c.idx.val / 2
    have hk : k < 2 ^ n := by have := c.idx.isLt; omega
    have hceq : c = ⟨⟨2 * k + 1, by omega⟩⟩ := by ext; dsimp only; omega
    have hpre : intervalToSubdiv n ⁻¹' {x : SubdivSpace n | zigzagRel x c} =
        {t : Set.Icc (-1 : ℝ) 1 | (k : ℝ) < dyadicCoord n t} ∩
          {t : Set.Icc (-1 : ℝ) 1 | dyadicCoord n t < (k : ℝ) + 1} := by
      ext t
      simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff]
      rw [← intervalToSubdiv_eq_odd_iff n t k hk, ← hceq]
      constructor
      · rintro (rfl | ⟨hodd, hrel⟩); · rfl
        · omega
      · exact Or.inl
    rw [hpre]
    exact (isOpen_lt continuous_const (continuous_dyadicCoord n)).inter
      (isOpen_lt (continuous_dyadicCoord n) continuous_const)

private lemma intervalToSubdiv_idx_val (n : ℕ) (t : Set.Icc (-1 : ℝ) 1) :
    (intervalToSubdiv n t).idx.val =
      if dyadicCoord n t = (Nat.floor (dyadicCoord n t) : ℝ) then
        2 * Nat.floor (dyadicCoord n t)
      else 2 * Nat.floor (dyadicCoord n t) + 1 := by
  dsimp only [intervalToSubdiv]
  split_ifs <;> rfl

lemma subdivBond_intervalToSubdiv (n : ℕ) (t : Set.Icc (-1 : ℝ) 1) :
    subdivBond n (intervalToSubdiv (n + 1) t) = intervalToSubdiv n t := by
  set y := dyadicCoord n t with hy_def
  set k := Nat.floor y
  have hy0 : 0 ≤ y := dyadicCoord_nonneg n t
  have hy1 : dyadicCoord (n + 1) t = 2 * y := dyadicCoord_succ n t
  have hle : (k : ℝ) ≤ y := Nat.floor_le hy0
  have hlt : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
  have hm_ge : 2 * k ≤ Nat.floor (2 * y) := by
    rw [Nat.le_floor_iff (by linarith)]; push_cast; linarith
  have hm_lt : Nat.floor (2 * y) < 2 * k + 2 := by
    rw [Nat.floor_lt (by linarith)]; push_cast; linarith
  ext
  rw [subdivBond_idx_val, intervalToSubdiv_idx_val, intervalToSubdiv_idx_val, hy1, ← hy_def]
  by_cases hyk : y = (k : ℝ)
  · have h2y : 2 * y = ((2 * k : ℕ) : ℝ) := by push_cast; linarith
    have hfl : Nat.floor (2 * y) = 2 * k := by rw [h2y, Nat.floor_natCast]
    have h2eq : 2 * y = (Nat.floor (2 * y) : ℝ) := by rw [hfl, h2y]
    have hL : (if 2 * y = (Nat.floor (2 * y) : ℝ) then 2 * Nat.floor (2 * y)
        else 2 * Nat.floor (2 * y) + 1) = 4 * k := by
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h2eq), hfl]; omega
    have hR : (if y = (Nat.floor y : ℝ) then 2 * Nat.floor y
        else 2 * Nat.floor y + 1) = 2 * k := by
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hyk)]
    rw [hL, hR]
    split_ifs <;> omega
  · have hR : (if y = (Nat.floor y : ℝ) then 2 * Nat.floor y
        else 2 * Nat.floor y + 1) = 2 * k + 1 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (hyk h)
    rw [hR]
    by_cases h2eq : 2 * y = (Nat.floor (2 * y) : ℝ)
    · have hm : Nat.floor (2 * y) = 2 * k + 1 := by
        have hne : Nat.floor (2 * y) ≠ 2 * k := by
          intro h; rw [h] at h2eq; push_cast at h2eq; exact hyk (by linarith)
        omega
      have hL : (if 2 * y = (Nat.floor (2 * y) : ℝ) then 2 * Nat.floor (2 * y)
          else 2 * Nat.floor (2 * y) + 1) = 4 * k + 2 := by
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h2eq), hm]; omega
      rw [hL]
      split_ifs <;> omega
    · have hL : (if 2 * y = (Nat.floor (2 * y) : ℝ) then 2 * Nat.floor (2 * y)
          else 2 * Nat.floor (2 * y) + 1) = 2 * Nat.floor (2 * y) + 1 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (h2eq h)
      rw [hL]
      have hm : Nat.floor (2 * y) = 2 * k ∨ Nat.floor (2 * y) = 2 * k + 1 := by omega
      rcases hm with h0 | h1
      · rw [h0]; split_ifs <;> omega
      · rw [h1]; split_ifs <;> omega

/-- Continuous map `[-1, 1] → Λ_ω` assembling the dyadic quotient maps `[-1, 1] → Λ_n`. -/
noncomputable def intervalToLambdaOmega : C(Set.Icc (-1 : ℝ) 1, LambdaOmega) where
  toFun t := ⟨fun n ↦ intervalToSubdiv n t, fun n ↦ subdivBond_intervalToSubdiv n t⟩
  continuous_toFun :=
    (continuous_to_lambdaOmega_iff _).mpr fun n ↦ continuous_intervalToSubdiv n

@[simp]
lemma intervalToLambdaOmega_val (t : Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    (intervalToLambdaOmega t).val n = intervalToSubdiv n t := by
  rfl

private noncomputable def lambdaOmegaVal (s : LambdaOmega) : ℝ :=
  ⨆ n : ℕ, subdivLeft n (s.val n)

private lemma subdivLeft_monotone (s : LambdaOmega) :
    Monotone (fun n : ℕ ↦ subdivLeft n (s.val n)) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [← s.compat n]; exact subdivLeft_subdivBond_le n (s.val (n + 1))

private lemma subdivRight_antitone (s : LambdaOmega) :
    Antitone (fun n : ℕ ↦ subdivRight n (s.val n)) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [← s.compat n]; exact subdivRight_le_subdivRight_subdivBond n (s.val (n + 1))

private lemma subdivLeft_le_subdivRight_all (s : LambdaOmega) (m n : ℕ) :
    subdivLeft m (s.val m) ≤ subdivRight n (s.val n) := by
  let N := max m n
  exact le_trans (subdivLeft_monotone s (le_max_left m n))
    (le_trans (subdivLeft_le_subdivRight N (s.val N))
      (subdivRight_antitone s (le_max_right m n)))

private lemma subdivLeft_le_lambdaOmegaVal (s : LambdaOmega) (n : ℕ) :
    subdivLeft n (s.val n) ≤ lambdaOmegaVal s :=
  le_ciSup (f := fun m : ℕ ↦ subdivLeft m (s.val m))
    ⟨1, by
      rintro _ ⟨m, rfl⟩
      exact le_trans (subdivLeft_le_subdivRight m _) (subdivRight_le_one m _)⟩ n

private lemma lambdaOmegaVal_le_subdivRight (s : LambdaOmega) (n : ℕ) :
    lambdaOmegaVal s ≤ subdivRight n (s.val n) :=
  ciSup_le fun m ↦ subdivLeft_le_subdivRight_all s m n

private lemma lambdaOmegaVal_mem_Icc (s : LambdaOmega) :
    lambdaOmegaVal s ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_trans (neg_one_le_subdivLeft 0 (s.val 0)) (subdivLeft_le_lambdaOmegaVal s 0),
    le_trans (lambdaOmegaVal_le_subdivRight s 0) (subdivRight_le_one 0 (s.val 0))⟩

private lemma abs_lambdaOmegaVal_sub_le_of_zigzagRel (s s' : LambdaOmega) (n : ℕ)
    (hrel : zigzagRel (s'.val n) (s.val n)) :
    |lambdaOmegaVal s' - lambdaOmegaVal s| ≤ 2 / (2 : ℝ) ^ n := by
  have hsL := subdivLeft_le_lambdaOmegaVal s n
  have hsR := lambdaOmegaVal_le_subdivRight s n
  have hs'L := subdivLeft_le_lambdaOmegaVal s' n
  have hs'R := lambdaOmegaVal_le_subdivRight s' n
  have hwidth := subdivRight_sub_subdivLeft_le n (s'.val n)
  rcases hrel with heq | ⟨hodd, h1 | h2⟩
  · rw [heq] at hs'L hs'R hwidth
    rw [abs_le]; constructor <;> linarith
  · have hL : subdivLeft n (s.val n) = subdivLeft n (s'.val n) := by
      simp only [subdivLeft]; congr 1; omega
    have hR : subdivRight n (s.val n) = subdivLeft n (s'.val n) := by
      simp only [subdivRight, subdivLeft]; congr 1; omega
    have hsEq : lambdaOmegaVal s = subdivLeft n (s'.val n) :=
      le_antisymm (hR ▸ hsR) (hL ▸ hsL)
    rw [hsEq, abs_le]; constructor <;> linarith
  · have hL : subdivLeft n (s.val n) = subdivRight n (s'.val n) := by
      simp only [subdivLeft, subdivRight]; congr 1; omega
    have hR : subdivRight n (s.val n) = subdivRight n (s'.val n) := by
      simp only [subdivRight]; congr 1; omega
    have hsEq : lambdaOmegaVal s = subdivRight n (s'.val n) :=
      le_antisymm (hR ▸ hsR) (hL ▸ hsL)
    rw [hsEq, abs_le]; constructor <;> linarith

private lemma exists_two_div_pow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 2 / (2 : ℝ) ^ n < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  refine ⟨n, ?_⟩
  have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2lt : 2 / ε < (2 : ℝ) ^ n := lt_trans hn hlt
  rw [div_lt_iff₀ (two_pow_pos n)]
  rw [div_lt_iff₀ hε] at h2lt
  linarith

private lemma continuous_lambdaOmegaVal : Continuous lambdaOmegaVal := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨n, hn⟩ := exists_two_div_pow_lt hε
  have hopen : IsOpen ((fun s' : LambdaOmega ↦ s'.val n) ⁻¹'
      {x : SubdivSpace n | zigzagRel x (s.val n)}) :=
    (isOpen_zigzagMinOpen (s.val n)).preimage (continuous_lambdaOmega_val n)
  filter_upwards [hopen.mem_nhds (zigzagRel_refl (s.val n))] with s' hs'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_lambdaOmegaVal_sub_le_of_zigzagRel s s' n hs') hn

/-- Continuous retraction `Λ_ω → [-1, 1]` taking each compatible sequence to the unique point
in the intersection of its nested dyadic intervals. -/
noncomputable def lambdaOmegaToInterval : C(LambdaOmega, Set.Icc (-1 : ℝ) 1) where
  toFun s := ⟨lambdaOmegaVal s, lambdaOmegaVal_mem_Icc s⟩
  continuous_toFun := continuous_lambdaOmegaVal.subtype_mk _

lemma subdivLeft_le_lambdaOmegaToInterval (s : LambdaOmega) (n : ℕ) :
    subdivLeft n (s.val n) ≤ (lambdaOmegaToInterval s).1 :=
  subdivLeft_le_lambdaOmegaVal s n

lemma lambdaOmegaToInterval_le_subdivRight (s : LambdaOmega) (n : ℕ) :
    (lambdaOmegaToInterval s).1 ≤ subdivRight n (s.val n) :=
  lambdaOmegaVal_le_subdivRight s n

/-- `[-1, 1]` is a retract of `Λ_ω`. -/
theorem lambdaOmegaToInterval_intervalToLambdaOmega (t : Set.Icc (-1 : ℝ) 1) :
    lambdaOmegaToInterval (intervalToLambdaOmega t) = t := by
  ext
  change lambdaOmegaVal (intervalToLambdaOmega t) = t.1
  by_contra hne
  obtain ⟨n, hn⟩ := exists_two_div_pow_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
  have h1 := subdivLeft_le_lambdaOmegaVal (intervalToLambdaOmega t) n
  have h2 := lambdaOmegaVal_le_subdivRight (intervalToLambdaOmega t) n
  have h3 := subdivLeft_le_val_of_intervalToSubdiv n t
  have h4 := subdivRight_sub_subdivLeft_le n (intervalToSubdiv n t)
  simp only [intervalToLambdaOmega_val] at h1 h2
  have habs : |lambdaOmegaVal (intervalToLambdaOmega t) - t.1| ≤ 2 / (2 : ℝ) ^ n := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-! ### Tietze–Urysohn extension for `[-1, 1]` -/

/-- The closed interval `[-1, 1] ⟶ {•}` lies in `{M → Λ, Λ → •}^{lr}`. -/
theorem Icc_neg_one_one_mem_rlp_llp_contractibleGenProp :
    contractibleGenProp.{u}.llp.rlp (toPt (TopCat.of (ULift.{u} (Set.Icc (-1 : ℝ) 1)))) := by
  intro A B f hf
  let iX : TopCat.of (ULift.{u} (Set.Icc (-1 : ℝ) 1)) ⟶ lambdaOmegaTop.{u} :=
    TopCat.ofHom ⟨fun t ↦ ULift.up (intervalToLambdaOmega t.down),
      continuous_uliftUp.comp (intervalToLambdaOmega.continuous.comp continuous_uliftDown)⟩
  let rX : lambdaOmegaTop.{u} ⟶ TopCat.of (ULift.{u} (Set.Icc (-1 : ℝ) 1)) :=
    TopCat.ofHom ⟨fun s ↦ ULift.up (lambdaOmegaToInterval s.down),
      continuous_uliftUp.comp (lambdaOmegaToInterval.continuous.comp continuous_uliftDown)⟩
  exact hasLiftingProperty_of_retract_right iX rX (𝟙 ptTop.{u}) (𝟙 ptTop.{u})
    (fun t ↦ ULift.ext (lambdaOmegaToInterval_intervalToLambdaOmega t.down))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (lambdaOmegaToPt_mem_rlp_llp.{u} f hf)

/-- Universe-`0` specialization of the Tietze–Urysohn lifting property for `[-1, 1]`. -/
theorem Icc_neg_one_one_mem_rlp_llp :
    contractibleGenProp.{0}.llp.rlp (toPt (TopCat.of (Set.Icc (-1 : ℝ) 1))) := fun _ _ _ hf ↦
  hasLiftingProperty_toPt_of_homeo (uliftZeroHomeo (Set.Icc (-1 : ℝ) 1))
    (Icc_neg_one_one_mem_rlp_llp_contractibleGenProp.{0} _ hf)

/-- Explicit diagram-chasing construction of the tower of finite-space approximations
`g_n : X ⟶ Λ_n` and the limiting continuous extension `g : X ⟶ [-1, 1]`. -/
theorem thm_Thm2_diagrams {A X : TopCat.{u}} (f : A ⟶ X)
    (hf : contractibleGenProp.{u}.llp f)
    (φ : A ⟶ TopCat.of (ULift.{u} (Set.Icc (-1 : ℝ) 1))) :
    ∃ (g_seq : ∀ n : ℕ, X ⟶ subdivTop.{u} n)
      (g : X ⟶ TopCat.of (ULift.{u} (Set.Icc (-1 : ℝ) 1))),
      (∀ n a, g_seq n (f a) = ULift.up (intervalToSubdiv n (φ a).down)) ∧
      (∀ n x, subdivBondTop.{u} n (g_seq (n + 1) x) = g_seq n x) ∧
      (∀ a, g (f a) = φ a) ∧
      (∀ n x, subdivLeft n (g_seq n x).down ≤ (g x).down.1 ∧
        (g x).down.1 ≤ subdivRight n (g_seq n x).down) := by
  let t : A ⟶ lambdaOmegaTop.{u} :=
    TopCat.ofHom ⟨fun a ↦ ULift.up (intervalToLambdaOmega (φ a).down),
      continuous_uliftUp.comp
        (intervalToLambdaOmega.continuous.comp (continuous_uliftDown.comp φ.hom.continuous))⟩
  obtain ⟨gω, hgω⟩ := (hasLiftingProperty_toPt_iff f).mp (lambdaOmegaToPt_mem_rlp_llp.{u} f hf) t
  let rX : lambdaOmegaTop.{u} ⟶ TopCat.of (ULift.{u} (Set.Icc (-1 : ℝ) 1)) :=
    TopCat.ofHom ⟨fun s ↦ ULift.up (lambdaOmegaToInterval s.down),
      continuous_uliftUp.comp (lambdaOmegaToInterval.continuous.comp continuous_uliftDown)⟩
  refine ⟨fun n ↦ gω ≫ lambdaOmegaProj.{u} n, gω ≫ rX, ?_, ?_, ?_, ?_⟩
  · intro n a
    change lambdaOmegaProj.{u} n (gω (f a)) = ULift.up (intervalToSubdiv n (φ a).down)
    rw [hgω a]; rfl
  · intro n x
    change subdivBondTop.{u} n (lambdaOmegaProj.{u} (n + 1) (gω x)) = lambdaOmegaProj.{u} n (gω x)
    rw [subdivBondTop_apply, lambdaOmegaProj_apply, lambdaOmegaProj_apply]
    exact congrArg ULift.up ((gω x).down.compat n)
  · intro a
    change rX (gω (f a)) = φ a
    rw [hgω a]
    exact ULift.ext (lambdaOmegaToInterval_intervalToLambdaOmega (φ a).down)
  · intro n x
    exact ⟨subdivLeft_le_lambdaOmegaToInterval (gω x).down n,
      lambdaOmegaToInterval_le_subdivRight (gω x).down n⟩

/-! ### Corollary: extension into `(-1, 1)` and `ℝ` -/

/-- Homeomorphism `ℝ ≃ₜ (-1, 1)` given by `t ↦ t / (1 + |t|)`. -/
noncomputable def realHomeoIooNegOneOne : ℝ ≃ₜ Set.Ioo (-1 : ℝ) 1 where
  toFun t :=
    ⟨t / (1 + |t|), by
      have hpos : 0 < 1 + |t| := by linarith [abs_nonneg t]
      exact ⟨(lt_div_iff₀ hpos).mpr (by linarith [neg_abs_le t]),
        (div_lt_iff₀ hpos).mpr (by linarith [le_abs_self t])⟩⟩
  invFun y := y.1 / (1 - |y.1|)
  left_inv t := by
    have hpos : 0 < 1 + |t| := by linarith [abs_nonneg t]
    have habs : |t / (1 + |t|)| = |t| / (1 + |t|) := by rw [abs_div, abs_of_pos hpos]
    have hden : 1 - |t| / (1 + |t|) = 1 / (1 + |t|) := by field_simp [ne_of_gt hpos]; ring
    dsimp only; rw [habs, hden]; field_simp [ne_of_gt hpos]
  right_inv y := by
    ext
    have hpos : 0 < 1 - |y.1| := by linarith [abs_lt.mpr y.2]
    have habs : |y.1 / (1 - |y.1|)| = |y.1| / (1 - |y.1|) := by rw [abs_div, abs_of_pos hpos]
    have hden : 1 + |y.1| / (1 - |y.1|) = 1 / (1 - |y.1|) := by field_simp [ne_of_gt hpos]; ring
    dsimp only; rw [habs, hden]; field_simp [ne_of_gt hpos]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_id.div (continuous_const.add continuous_abs) fun t ↦ by
      linarith [abs_nonneg t]
  continuous_invFun :=
    continuous_subtype_val.div (continuous_const.sub (continuous_abs.comp continuous_subtype_val))
      fun y ↦ by linarith [abs_lt.mpr y.2]

private def alphaSubdiv1 (c : SubdivSpace 1) : SubdivSpace 1 :=
  match c.idx.val with
  | 1 => ⟨⟨1, by decide⟩⟩
  | 3 => ⟨⟨3, by decide⟩⟩
  | _ => ⟨⟨2, by decide⟩⟩

private lemma continuous_alphaSubdiv1 : Continuous alphaSubdiv1 := by
  rw [continuous_zigzag_iff]
  rintro ⟨⟨x, hx⟩⟩ ⟨⟨y, hy⟩⟩ (heq | ⟨hodd, hrel⟩)
  · exact heq ▸ zigzagRel_refl _
  · dsimp only at hodd hrel
    match x, y with
    | 1, 0 | 1, 2 => exact Or.inr ⟨by simp [alphaSubdiv1], Or.inr (by simp [alphaSubdiv1])⟩
    | 3, 2 | 3, 4 => exact Or.inr ⟨by simp [alphaSubdiv1], Or.inl (by simp [alphaSubdiv1])⟩
    | 0, _ | 2, _ | 4, _ | _ + 5, _ | _, _ + 5 => omega
    | 1, 1 | 1, 3 | 1, 4 | 3, 0 | 3, 1 | 3, 3 => omega

/-- The open interval `(-1, 1) ⟶ {•}` lies in `{M → Λ, Λ → •}^{lr}`. -/
theorem Ioo_neg_one_one_mem_rlp_llp_contractibleGenProp :
    contractibleGenProp.{u}.llp.rlp (toPt (TopCat.of (ULift.{u} (Set.Ioo (-1 : ℝ) 1)))) := by
  intro A B f hf
  rw [hasLiftingProperty_toPt_iff]
  intro φ
  let incl : C(Set.Ioo (-1 : ℝ) 1, Set.Icc (-1 : ℝ) 1) :=
    ⟨fun y ↦ ⟨y.1, le_of_lt y.2.1, le_of_lt y.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  let φ_icc : A ⟶ TopCat.of (ULift.{u} (Set.Icc (-1 : ℝ) 1)) :=
    TopCat.ofHom ⟨fun a ↦ ULift.up (incl (φ a).down),
      continuous_uliftUp.comp (incl.continuous.comp (continuous_uliftDown.comp φ.hom.continuous))⟩
  obtain ⟨g₁, hg₁⟩ := (hasLiftingProperty_toPt_iff f).mp
    (Icc_neg_one_one_mem_rlp_llp_contractibleGenProp.{u} f hf) φ_icc
  let t : A ⟶ lambdaOmegaTop.{u} :=
    TopCat.ofHom ⟨fun a ↦ ULift.up (intervalToLambdaOmega (incl (φ a).down)),
      continuous_uliftUp.comp
        (intervalToLambdaOmega.continuous.comp
          (incl.continuous.comp (continuous_uliftDown.comp φ.hom.continuous)))⟩
  let b : B ⟶ subdivTop.{u} 1 :=
    TopCat.ofHom ⟨fun x ↦ ULift.up (alphaSubdiv1 (intervalToSubdiv 1 (g₁ x).down)),
      continuous_uliftUp.comp
        (continuous_alphaSubdiv1.comp
          ((continuous_intervalToSubdiv 1).comp (continuous_uliftDown.comp g₁.hom.continuous)))⟩
  have hsq : ∀ a, lambdaOmegaProj.{u} 1 (t a) = b (f a) := by
    intro a
    apply ULift.ext
    change intervalToSubdiv 1 (incl (φ a).down) = alphaSubdiv1 (intervalToSubdiv 1 (g₁ (f a)).down)
    rw [show (g₁ (f a)).down = incl (φ a).down from congrArg ULift.down (hg₁ a)]
    set c := intervalToSubdiv 1 (incl (φ a).down) with hc_def
    have hne0 : c.idx.val ≠ 0 := by
      intro h0
      have hc0 : intervalToSubdiv 1 (incl (φ a).down) = ⟨⟨0, by decide⟩⟩ := by
        rw [← hc_def]; exact Zigzag.ext (Fin.ext h0)
      have hv := (dyadicCoord_eq_iff 1 0 _).mp
        ((intervalToSubdiv_eq_even_iff 1 _ 0 (by decide)).mp hc0)
      rw [dyadicPt_zero] at hv
      exact ne_of_gt (φ a).down.2.1 hv
    have hne4 : c.idx.val ≠ 4 := by
      intro h4
      have hc4 : intervalToSubdiv 1 (incl (φ a).down) = ⟨⟨4, by decide⟩⟩ := by
        rw [← hc_def]; exact Zigzag.ext (Fin.ext h4)
      have hv := (dyadicCoord_eq_iff 1 2 _).mp
        ((intervalToSubdiv_eq_even_iff 1 _ 2 (by decide)).mp hc4)
      rw [show dyadicPt 1 2 = 1 from dyadicPt_pow 1] at hv
      exact ne_of_lt (φ a).down.2.2 hv
    rcases c with ⟨⟨i, hi⟩⟩
    match i with
    | 0 => exact False.elim (hne0 rfl)
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => exact False.elim (hne4 rfl)
    | _ + 5 => omega
  have hf_m5 : m5ToLambda3Prop.{u}.llp f :=
    (llp_m5ToLambda3Prop_iff f).mpr ((llp_contractibleGenProp_iff f).mp hf).1
  obtain ⟨g₂', hg₂'_top, hg₂'_bot⟩ :=
    (hasLiftingProperty_topCat_iff f (lambdaOmegaProj.{u} 1)).mp
      (lambdaOmegaProj_mem_rlp_llp.{u} 1 f hf_m5) t b hsq
  let g₂ : B → Set.Icc (-1 : ℝ) 1 := fun x ↦ lambdaOmegaToInterval (g₂' x).down
  have hg₂_cont : Continuous g₂ :=
    lambdaOmegaToInterval.continuous.comp (continuous_uliftDown.comp g₂'.hom.continuous)
  have hg₂_zero : ∀ x, ((g₁ x).down.1 = -1 ∨ (g₁ x).down.1 = 1) → (g₂ x).1 = 0 := by
    intro x hbd
    have hval1 : (g₂' x).down.val 1 = alphaSubdiv1 (intervalToSubdiv 1 (g₁ x).down) :=
      congrArg ULift.down (hg₂'_bot x)
    have hmid : (g₂' x).down.val 1 = ⟨⟨2, by decide⟩⟩ := by
      rw [hval1]
      rcases hbd with hneg | hpos
      · rw [(intervalToSubdiv_eq_even_iff 1 (g₁ x).down 0 (by decide)).mpr
          ((dyadicCoord_eq_iff 1 0 _).mpr (by rw [dyadicPt_zero]; exact hneg))]
        rfl
      · rw [(intervalToSubdiv_eq_even_iff 1 (g₁ x).down 2 (by decide)).mpr
          ((dyadicCoord_eq_iff 1 2 _).mpr
            (by rw [show dyadicPt 1 2 = 1 from dyadicPt_pow 1]; exact hpos))]
        rfl
    have hL := subdivLeft_le_lambdaOmegaToInterval (g₂' x).down 1
    have hR := lambdaOmegaToInterval_le_subdivRight (g₂' x).down 1
    rw [hmid] at hL hR
    have hd : dyadicPt 1 1 = 0 := by norm_num [dyadicPt]
    simp only [subdivLeft, subdivRight, hd] at hL hR
    exact le_antisymm hR hL
  have hmem : ∀ x, ((g₁ x).down.1 + (g₂ x).1) / 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro x
    have h1 := (g₁ x).down.2
    have h2 := (g₂ x).2
    by_cases hneg : (g₁ x).down.1 = -1
    · have hz := hg₂_zero x (Or.inl hneg); constructor <;> linarith
    · by_cases hpos : (g₁ x).down.1 = 1
      · have hz := hg₂_zero x (Or.inr hpos); constructor <;> linarith
      · have hgt : -1 < (g₁ x).down.1 := lt_of_le_of_ne h1.1 (Ne.symm hneg)
        have hlt : (g₁ x).down.1 < 1 := lt_of_le_of_ne h1.2 hpos
        constructor <;> linarith [h2.1, h2.2]
  let gFun : B → Set.Ioo (-1 : ℝ) 1 := fun x ↦ ⟨((g₁ x).down.1 + (g₂ x).1) / 2, hmem x⟩
  have hgFun_cont : Continuous gFun :=
    (((continuous_subtype_val.comp (continuous_uliftDown.comp g₁.hom.continuous)).add
      (continuous_subtype_val.comp hg₂_cont)).div_const 2).subtype_mk hmem
  refine ⟨TopCat.ofHom ⟨fun x ↦ ULift.up (gFun x), continuous_uliftUp.comp hgFun_cont⟩, fun a ↦ ?_⟩
  apply ULift.ext; ext
  change ((g₁ (f a)).down.1 + (lambdaOmegaToInterval (g₂' (f a)).down).1) / 2 = (φ a).down.1
  rw [show (g₁ (f a)).down.1 = (φ a).down.1 from
      congrArg (fun z : ULift (Set.Icc (-1 : ℝ) 1) ↦ z.down.1) (hg₁ a),
    show (g₂' (f a)).down = intervalToLambdaOmega (incl (φ a).down) from
      congrArg ULift.down (hg₂'_top a),
    lambdaOmegaToInterval_intervalToLambdaOmega]
  dsimp [incl]; ring

/-- The real line `ℝ ⟶ {•}` lies in `{M → Λ, Λ → •}^{lr}`. -/
theorem real_mem_rlp_llp_contractibleGenProp :
    contractibleGenProp.{u}.llp.rlp (toPt (TopCat.of (ULift.{u} ℝ))) := fun _ _ _ hf ↦
  hasLiftingProperty_toPt_of_homeo (uliftHomeo.{u} realHomeoIooNegOneOne.symm)
    (Ioo_neg_one_one_mem_rlp_llp_contractibleGenProp.{u} _ hf)

/-- Universe-`0` specialization of the Tietze–Urysohn lifting property for `ℝ`. -/
theorem real_mem_rlp_llp :
    contractibleGenProp.{0}.llp.rlp (toPt (TopCat.of ℝ)) := fun _ _ _ hf ↦
  hasLiftingProperty_toPt_of_homeo (uliftZeroHomeo ℝ)
    (real_mem_rlp_llp_contractibleGenProp.{0} _ hf)

end Papers.arxiv_2409_20464
