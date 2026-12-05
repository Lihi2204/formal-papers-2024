module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.DyadicTree

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Centroid Point and Box Location on Compressed Dyadic Trees

Builds a centroid-decomposition lookup structure (`CentroidTree d`, `DyadicPointLoc d`) over any
finite family `F : Finset (DyadicBox d)` of `d`-dimensional dyadic boxes, achieving:
- Total space `≤ 2 |F| + 2^d` nodes,
- Point-location (`locate`) and enclosing-box (`locateBox`) query time
  `≤ (2^d + 1) (log₂(2 |F| + 1) + 1)` tests,
- Exact deepest-box soundness and completeness (`DyadicTree.IsDeepestIn`, `IsDeepestContaining`).
-/

public section

namespace Papers.arxiv_2407_19304

/-- Exact deepest-enclosing-box specification in a box set `S` for a query dyadic box `Q`. -/
def IsDeepestContaining {d : ℕ} (S : Set (DyadicBox d)) (Q : DyadicBox d) :
    Option (DyadicBox d) → Prop
  | none => ∀ B ∈ S, ¬ Q.subbox B
  | some B => B ∈ S ∧ Q.subbox B ∧ ∀ B' ∈ S, Q.subbox B' → B.scale ≤ B'.scale

theorem isDeepestContaining_none_iff {d : ℕ} {S : Set (DyadicBox d)} {Q : DyadicBox d} :
    IsDeepestContaining S Q none ↔ ∀ B ∈ S, ¬ Q.subbox B := by rfl

theorem isDeepestContaining_some_iff {d : ℕ} {S : Set (DyadicBox d)} {Q B : DyadicBox d} :
    IsDeepestContaining S Q (some B) ↔
      B ∈ S ∧ Q.subbox B ∧ ∀ B' ∈ S, Q.subbox B' → B.scale ≤ B'.scale := by rfl

/-- Centroid decomposition tree for `O((2^d + 1) log N)` deepest-box point and box location on a
compressed dyadic tree. -/
inductive CentroidTree (d : ℕ) where
  | node
      (uBox : DyadicBox d)
      (uBest : Option (DyadicBox d))
      (fallback : Option (DyadicBox d))
      (outside : Option (CentroidTree d))
      (childTrees : List (DyadicBox d × CentroidTree d))

namespace CentroidTree

variable {d : ℕ}

/-- Total number of nodes stored in a centroid tree. -/
def nodeCount : CentroidTree d → ℕ
  | node _ _ _ out chs =>
    1 + (match out with | none => 0 | some t => nodeCount t) + sumChildren chs
where
  sumChildren : List (DyadicBox d × CentroidTree d) → ℕ
    | [] => 0
    | (_, t) :: rest => nodeCount t + sumChildren rest

private theorem sumChildren_eq_map_sum (l : List (DyadicBox d × CentroidTree d)) :
    nodeCount.sumChildren l = (l.map fun p ↦ nodeCount p.2).sum := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, t⟩
    simp [nodeCount.sumChildren, ih]

/-- Deepest-box lookup in a centroid tree for point `x ∈ ℝ^d`. -/
noncomputable def locate (x : EuclideanSpace ℝ (Fin d)) : CentroidTree d → Option (DyadicBox d)
  | node uBox uBest fallback out chs =>
    @ite _ (uBox.mem x) (Classical.propDecidable _) (goChildren uBest x chs)
      (match out with
      | none => fallback
      | some t => locate x t)
where
  goChildren (uBest : Option (DyadicBox d)) (x : EuclideanSpace ℝ (Fin d)) :
      List (DyadicBox d × CentroidTree d) → Option (DyadicBox d)
    | [] => uBest
    | (cBox, ct) :: rest =>
      @ite _ (cBox.mem x) (Classical.propDecidable _) (locate x ct) (goChildren uBest x rest)

/-- Exact number of box-containment tests performed by `locate`. -/
noncomputable def locateSteps (x : EuclideanSpace ℝ (Fin d)) : CentroidTree d → ℕ
  | node uBox _ _ out chs =>
    @ite _ (uBox.mem x) (Classical.propDecidable _) (1 + goSteps x chs)
      (1 + match out with
        | none => 0
        | some t => locateSteps x t)
where
  goSteps (x : EuclideanSpace ℝ (Fin d)) : List (DyadicBox d × CentroidTree d) → ℕ
    | [] => 0
    | (cBox, ct) :: rest =>
      1 + @ite _ (cBox.mem x) (Classical.propDecidable _) (locateSteps x ct) (goSteps x rest)

/-- Deepest enclosing-box lookup in a centroid tree for a query dyadic box `Q`. -/
def locateBox (Q : DyadicBox d) : CentroidTree d → Option (DyadicBox d)
  | node uBox uBest fallback out chs =>
    if Q.subbox uBox then goChildren uBest Q chs
    else
      match out with
      | none => fallback
      | some t => locateBox Q t
where
  goChildren (uBest : Option (DyadicBox d)) (Q : DyadicBox d) :
      List (DyadicBox d × CentroidTree d) → Option (DyadicBox d)
    | [] => uBest
    | (cBox, ct) :: rest =>
      if Q.subbox cBox then locateBox Q ct else goChildren uBest Q rest

/-- Exact number of `subbox` tests performed by `locateBox`. -/
def locateBoxSteps (Q : DyadicBox d) : CentroidTree d → ℕ
  | node uBox _ _ out chs =>
    if Q.subbox uBox then 1 + goSteps Q chs
    else
      1 + match out with
        | none => 0
        | some t => locateBoxSteps Q t
where
  goSteps (Q : DyadicBox d) : List (DyadicBox d × CentroidTree d) → ℕ
    | [] => 0
    | (cBox, ct) :: rest =>
      1 + if Q.subbox cBox then locateBoxSteps Q ct else goSteps Q rest

/-- Build a centroid tree for a valid compressed dyadic tree `T` with deepest enclosing family
ancestor `anc`. Uses strong recursion on `T.size`. -/
def build (T : DyadicTree d) (anc : Option (DyadicBox d)) : CentroidTree d :=
  let res := DyadicTree.extractCentroid T.size anc T
  let U := res.1
  let uBest := res.2.1
  let rem := res.2.2
  let outTree : Option (CentroidTree d) :=
    match rem with
    | none => none
    | some T' =>
      if _h : T'.size < T.size then some (build T' anc) else none
  let chTrees : List (DyadicBox d × CentroidTree d) :=
    U.children.attach.map fun ⟨c, _⟩ ↦
      if _h : c.size < T.size then (c.box, build c uBest)
      else (c.box, node c.box uBest uBest none [])
  node U.box uBest anc outTree chTrees
termination_by T.size

private theorem nat_log2_le_of_two_mul_le {a b : ℕ} (ha : 0 < a) (h : 2 * a ≤ b) :
    Nat.log 2 a + 1 ≤ Nat.log 2 b := by
  have hb : 2 ≤ b := by omega
  have h1 : 2 ^ (Nat.log 2 a + 1) ≤ b := by
    rw [pow_succ']
    have hle : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
    omega
  exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h1

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

private theorem pairwise_ne_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {l : List α} (hpw : l.Pairwise R) :
    ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b := by
  induction hpw with
  | nil => intro _ _ h; exact absurd h List.not_mem_nil
  | @cons x xs hrel _ ih =>
    intro a b ha hb hne
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact hrel b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hsym _ _ (hrel a ha')
      · exact ih ha' hb' hne

private theorem attach_map_build_eq (T : DyadicTree d) (uBest : Option (DyadicBox d))
    (l : List (DyadicTree d)) (hlt : ∀ c ∈ l, c.size < T.size) :
    (l.attach.map fun ⟨c, _⟩ ↦
      if _h : c.size < T.size then (c.box, build c uBest)
      else (c.box, node c.box uBest uBest none [])) =
    l.map fun c ↦ (c.box, build c uBest) := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
    have hc : c.size < T.size := hlt c List.mem_cons_self
    have hrest := ih fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx)
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hc, ↓reduceDIte]
    exact congrArg ((c.box, build c uBest) :: ·) hrest

/-- Complete specification of `CentroidTree.build`: space `≤ T.size`, point-location and
enclosing-box query steps `≤ (2^d + 1) * (Nat.log 2 T.size + 1)`, and exact deepest-box soundness
and completeness for both `locate` and `locateBox`. -/
theorem build_spec (T : DyadicTree d) (anc : Option (DyadicBox d))
    (hval : T.IsValid) (hanc : ∀ A, anc = some A → T.box.strictSubbox A) :
    let ct := build T anc
    ct.nodeCount ≤ T.size ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ct.locateSteps x ≤ (2 ^ d + 1) * (Nat.log 2 T.size + 1)) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), (∀ A, anc = some A → A.mem x) →
      DyadicTree.IsDeepestIn (DyadicTree.ancSet anc ∪ T.famBoxes) x (ct.locate x)) ∧
    (∀ Q : DyadicBox d,
      ct.locateBoxSteps Q ≤ (2 ^ d + 1) * (Nat.log 2 T.size + 1)) ∧
    (∀ Q : DyadicBox d, (∀ A, anc = some A → Q.subbox A) →
      IsDeepestContaining (DyadicTree.ancSet anc ∪ T.famBoxes) Q (ct.locateBox Q)) := by
  have hTpos : 0 < T.size := T.size_pos
  have hbig : T.size < 2 * T.size := by omega
  have hex := DyadicTree.extractCentroid_spec T.size anc T hval hbig hanc
  rcases hres : DyadicTree.extractCentroid T.size anc T with ⟨U, uBest, rem⟩
  dsimp only at hex
  rw [hres] at hex
  dsimp only at hex
  rcases hex with ⟨hUval, hUsubT, hUbig, hUch_le, huBest_sub, hUdeep, hrem_spec⟩
  have hU_len : U.children.length ≤ 2 ^ d := DyadicTree.children_length_le hUval
  have hUch_lt : ∀ c ∈ U.children, c.size < T.size := fun c hc ↦ by
    have := hUch_le c hc; omega
  have hUch_val : ∀ c ∈ U.children, c.box.strictSubbox U.box ∧ c.IsValid :=
    hUval.children_valid
  have hUch_pw : U.children.Pairwise fun c₁ c₂ ↦
      DyadicBox.subOrthant U.box c₁.box ≠ DyadicBox.subOrthant U.box c₂.box :=
    hUval.children_pairwise
  have hUch_anc : ∀ c ∈ U.children, ∀ A, uBest = some A → c.box.strictSubbox A := fun c hc A hA ↦
    DyadicBox.strictSubbox_trans_subbox (hUch_val c hc).1 (huBest_sub A hA)
  have hch_ih : ∀ c ∈ U.children,
      (build c uBest).nodeCount ≤ c.size ∧
      (∀ x, (build c uBest).locateSteps x ≤ (2 ^ d + 1) * (Nat.log 2 c.size + 1)) ∧
      (∀ x, (∀ A, uBest = some A → A.mem x) →
        DyadicTree.IsDeepestIn (DyadicTree.ancSet uBest ∪ c.famBoxes) x
          ((build c uBest).locate x)) ∧
      (∀ Q, (build c uBest).locateBoxSteps Q ≤ (2 ^ d + 1) * (Nat.log 2 c.size + 1)) ∧
      (∀ Q, (∀ A, uBest = some A → Q.subbox A) →
        IsDeepestContaining (DyadicTree.ancSet uBest ∪ c.famBoxes) Q
          ((build c uBest).locateBox Q)) := fun c hc ↦
    have hsz : c.size < T.size := hUch_lt c hc
    build_spec c uBest (hUch_val c hc).2 (hUch_anc c hc)
  have hout_eq : ∀ r : Option (DyadicTree d), (∀ T', r = some T' → T'.size < T.size) →
      (match r with
      | none => none
      | some T' => if _h : T'.size < T.size then some (build T' anc) else none) =
      r.map fun T' ↦ build T' anc := by
    rintro (_ | T') hlt
    · rfl
    · simp only [Option.map_some, hlt T' rfl, ↓reduceDIte]
  have hrem_lt : ∀ T', rem = some T' → T'.size < T.size := by
    rintro T' rfl
    have hUpos : 0 < U.size := U.size_pos
    have := hrem_spec.2.2.1; omega
  have hbuild_eq : build T anc =
      node U.box uBest anc (rem.map fun T' ↦ build T' anc)
        (U.children.map fun c ↦ (c.box, build c uBest)) := by
    conv_lhs => unfold build
    dsimp only
    rw [hres]
    dsimp only
    rw [attach_map_build_eq T uBest U.children hUch_lt, hout_eq rem hrem_lt]
  have hU_sub_Tfam : ∀ B ∈ U.famBoxes, B ∈ T.famBoxes := by
    cases rem with
    | none => intro B hB; exact hrem_spec.1 ▸ hB
    | some T' => rw [hrem_spec.2.2.2.1]; exact fun _ h ↦ Or.inl h
  have hc_sub_Tfam : ∀ c ∈ U.children, ∀ B ∈ c.famBoxes, B ∈ T.famBoxes := fun c hc B hBc ↦
    hU_sub_Tfam B (DyadicTree.mem_famBoxes_iff.mpr (Or.inr ⟨c, hc, hBc⟩))
  -- 1. Node count bound
  have hnc : (build T anc).nodeCount ≤ T.size := by
    rw [hbuild_eq]
    unfold nodeCount
    rw [sumChildren_eq_map_sum, List.map_map]
    have hsum_ch : (U.children.map ((fun p : DyadicBox d × CentroidTree d ↦ p.2.nodeCount) ∘
        fun c ↦ (c.box, build c uBest))).sum ≤ (U.children.map DyadicTree.size).sum :=
      list_sum_map_le U.children _ _ fun c hc ↦ (hch_ih c hc).1
    have hUsize : 1 + (U.children.map DyadicTree.size).sum = U.size := U.size_eq.symm
    cases rem with
    | none =>
      have hUT : U.size = T.size := congrArg DyadicTree.size hrem_spec.1
      simp only [Option.map_none]
      omega
    | some T' =>
      rcases hrem_spec with ⟨hT'_val, hT'_box, hT'_sz, -, -⟩
      have hsz : T'.size < T.size := by have := U.size_pos; omega
      have hT'_ih := build_spec T' anc hT'_val (fun A hA ↦ hT'_box ▸ hanc A hA)
      simp only [Option.map_some]
      have hT'_nc := hT'_ih.1
      omega
  -- 2. Locate steps bound (point)
  have hsteps : ∀ x : EuclideanSpace ℝ (Fin d),
      (build T anc).locateSteps x ≤ (2 ^ d + 1) * (Nat.log 2 T.size + 1) := by
    intro x
    rw [hbuild_eq]
    unfold locateSteps
    by_cases hxU : U.box.mem x
    · simp only [hxU, ↓reduceIte]
      have hgo : ∀ l : List (DyadicTree d),
          (∀ c ∈ l, 2 * c.size ≤ T.size ∧
            (build c uBest).locateSteps x ≤ (2 ^ d + 1) * (Nat.log 2 c.size + 1)) →
          locateSteps.goSteps x (l.map fun c ↦ (c.box, build c uBest)) ≤
            l.length + (2 ^ d + 1) * Nat.log 2 T.size := by
        intro l
        induction l with
        | nil => intro _; simp [locateSteps.goSteps]
        | cons c rest ih =>
          intro hall
          have ⟨hc_half, hc_st⟩ := hall c List.mem_cons_self
          have hlog : Nat.log 2 c.size + 1 ≤ Nat.log 2 T.size :=
            nat_log2_le_of_two_mul_le c.size_pos hc_half
          simp only [List.map_cons, locateSteps.goSteps, List.length_cons]
          by_cases hxc : c.box.mem x
          · simp only [hxc, ↓reduceIte]
            have hmul : (2 ^ d + 1) * (Nat.log 2 c.size + 1) ≤ (2 ^ d + 1) * Nat.log 2 T.size :=
              Nat.mul_le_mul_left _ hlog
            omega
          · simp only [hxc, ↓reduceIte]
            have hrest := ih fun y hy ↦ hall y (List.mem_cons_of_mem _ hy)
            omega
      have h1 := hgo U.children fun c hc ↦ ⟨hUch_le c hc, (hch_ih c hc).2.1 x⟩
      have hmul : (2 ^ d + 1) * (Nat.log 2 T.size + 1) =
          1 + 2 ^ d + (2 ^ d + 1) * Nat.log 2 T.size := by ring
      omega
    · simp only [hxU, ↓reduceIte]
      cases rem with
      | none =>
        simp only [Option.map_none, add_zero]
        have hpos : 1 ≤ 2 ^ d + 1 := by omega
        have hpos2 : 1 ≤ Nat.log 2 T.size + 1 := by omega
        exact le_trans (by omega) (Nat.mul_le_mul hpos hpos2)
      | some T' =>
        rcases hrem_spec with ⟨hT'_val, hT'_box, hT'_sz, -, -⟩
        have hsz : T'.size < T.size := by have := U.size_pos; omega
        have hT'_half : 2 * T'.size ≤ T.size := by omega
        have hT'_ih := build_spec T' anc hT'_val (fun A hA ↦ hT'_box ▸ hanc A hA)
        have hlog : Nat.log 2 T'.size + 1 ≤ Nat.log 2 T.size :=
          nat_log2_le_of_two_mul_le T'.size_pos hT'_half
        simp only [Option.map_some]
        have hst := hT'_ih.2.1 x
        have hmul : (2 ^ d + 1) * (Nat.log 2 T'.size + 1) ≤ (2 ^ d + 1) * Nat.log 2 T.size :=
          Nat.mul_le_mul_left _ hlog
        have heq : (2 ^ d + 1) * (Nat.log 2 T.size + 1) =
            (2 ^ d + 1) * Nat.log 2 T.size + (2 ^ d + 1) := by ring
        omega
  -- 3. Soundness and completeness of `locate` (point)
  have hloc : ∀ x : EuclideanSpace ℝ (Fin d), (∀ A, anc = some A → A.mem x) →
      DyadicTree.IsDeepestIn (DyadicTree.ancSet anc ∪ T.famBoxes) x ((build T anc).locate x) := by
    intro x hxAnc
    rw [hbuild_eq]
    unfold locate
    by_cases hxU : U.box.mem x
    · simp only [hxU, ↓reduceIte]
      have hUdeep_x := hUdeep x hxU
      have hx_uBest : ∀ A, uBest = some A → A.mem x := fun A hA ↦
        DyadicBox.mem_of_subbox (huBest_sub A hA) hxU
      have hsplit_mem : ∀ B, B ∈ DyadicTree.ancSet anc ∪ T.famBoxes → B.mem x →
          (B ∈ DyadicTree.ancSet anc ∪ { C ∈ T.famBoxes | U.box.subbox C }) ∨
          (∃ c ∈ U.children, B ∈ c.famBoxes) := by
        intro B hB hxB
        rcases hB with hA | hT
        · exact Or.inl (Or.inl hA)
        · have hB_in_U_or_rem : B ∈ U.famBoxes ∨ U.box.strictSubbox B := by
            cases rem with
            | none => exact Or.inl (hrem_spec.1.symm ▸ hT)
            | some T' =>
              rw [hrem_spec.2.2.2.1] at hT
              rcases hT with hU' | hT'
              · exact Or.inl hU'
              · exact Or.inr (hrem_spec.2.2.2.2 B hT' x hxU hxB)
          rcases hB_in_U_or_rem with hBU | hUstrictB
          · rcases DyadicTree.mem_famBoxes_iff.mp hBU with ⟨_, rfl⟩ | ⟨c, hc, hBc⟩
            · exact Or.inl (Or.inr ⟨hT, DyadicBox.subbox_refl U.box⟩)
            · exact Or.inr ⟨c, hc, hBc⟩
          · exact Or.inl (Or.inr ⟨hT, DyadicBox.subbox_of_strictSubbox hUstrictB⟩)
      have hgo_spec : ∀ l : List (DyadicTree d),
          (∃ c ∈ l, c.box.mem x ∧
            locate.goChildren uBest x (l.map fun c ↦ (c.box, build c uBest)) =
              (build c uBest).locate x) ∨
          ((∀ c ∈ l, ¬ c.box.mem x) ∧
            locate.goChildren uBest x (l.map fun c ↦ (c.box, build c uBest)) = uBest) := by
        intro l
        induction l with
        | nil => exact Or.inr ⟨fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
        | cons c rest ih =>
          simp only [List.map_cons, locate.goChildren]
          by_cases hxc : c.box.mem x
          · simp only [hxc, ↓reduceIte]
            exact Or.inl ⟨c, List.mem_cons_self, hxc, rfl⟩
          · simp only [hxc, ↓reduceIte]
            rcases ih with ⟨c', hc', hxc', heq⟩ | ⟨hno, heq⟩
            · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', hxc', heq⟩
            · refine Or.inr ⟨fun y hy ↦ ?_, heq⟩
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hxc
              · exact hno y hy'
      rcases hgo_spec U.children with ⟨c, hc, hxc, hgo_eq⟩ | ⟨hno_ch, hgo_eq⟩
      · rw [hgo_eq]
        have hc_deep := (hch_ih c hc).2.2.1 x hx_uBest
        have hno_other : ∀ c' ∈ U.children, c' ≠ c → ¬ c'.box.mem x := by
          intro c' hc' hne hxc'
          have hso_ne : DyadicBox.subOrthant U.box c'.box ≠ DyadicBox.subOrthant U.box c.box :=
            pairwise_ne_of_symm (fun _ _ h ↦ h.symm) hUch_pw hc' hc hne
          exact DyadicBox.subOrthant_ne_disjoint (hUch_val c' hc').1 (hUch_val c hc).1 hso_ne x
            ⟨hxc', hxc⟩
        cases hans : (build c uBest).locate x with
        | none =>
          rw [hans, DyadicTree.isDeepestIn_none_iff] at hc_deep
          rw [DyadicTree.isDeepestIn_none_iff]
          intro B hB hxB
          rcases hsplit_mem B hB hxB with hsup | ⟨c', hc', hBc'⟩
          · cases hu : uBest with
            | none =>
              rw [hu, DyadicTree.isDeepestIn_none_iff] at hUdeep_x
              exact hUdeep_x B hsup hxB
            | some A =>
              have hA_in : A ∈ DyadicTree.ancSet uBest := by
                rw [hu, DyadicTree.ancSet_some]; exact rfl
              exact hc_deep A (Or.inl hA_in) (hx_uBest A hu)
          · by_cases heqc : c' = c
            · subst heqc; exact hc_deep B (Or.inr hBc') hxB
            · exact hno_other c' hc' heqc
                (DyadicBox.mem_of_subbox (DyadicTree.mem_of_mem_famBoxes (hUch_val c' hc').2 hBc')
                  hxB)
        | some B₀ =>
          rw [hans, DyadicTree.isDeepestIn_some_iff] at hc_deep
          rw [DyadicTree.isDeepestIn_some_iff]
          rcases hc_deep with ⟨hB₀_mem, hB₀_x, hB₀_min⟩
          have hB₀_in_all : B₀ ∈ DyadicTree.ancSet anc ∪ T.famBoxes := by
            rcases hB₀_mem with hA | hBc
            · cases hu : uBest with
              | none => simp [hu, DyadicTree.ancSet_none] at hA
              | some A =>
                rw [hu, DyadicTree.ancSet_some] at hA
                rw [hu, DyadicTree.isDeepestIn_some_iff] at hUdeep_x
                have hEq : B₀ = A := Set.mem_singleton_iff.mp hA
                subst hEq
                rcases hUdeep_x.1 with hAnc | hTsup
                · exact Or.inl hAnc
                · exact Or.inr hTsup.1
            · exact Or.inr (hc_sub_Tfam c hc B₀ hBc)
          refine ⟨hB₀_in_all, hB₀_x, fun B' hB' hxB' ↦ ?_⟩
          rcases hsplit_mem B' hB' hxB' with hsup | ⟨c', hc', hBc'⟩
          · cases hu : uBest with
            | none =>
              rw [hu, DyadicTree.isDeepestIn_none_iff] at hUdeep_x
              exact absurd hxB' (hUdeep_x B' hsup)
            | some A =>
              rw [hu, DyadicTree.isDeepestIn_some_iff] at hUdeep_x
              have hA_le_B' : A.scale ≤ B'.scale := hUdeep_x.2.2 B' hsup hxB'
              have hB₀_le_A : B₀.scale ≤ A.scale :=
                hB₀_min A (Or.inl (by rw [hu, DyadicTree.ancSet_some]; rfl)) (hx_uBest A hu)
              exact le_trans hB₀_le_A hA_le_B'
          · by_cases heqc : c' = c
            · subst heqc; exact hB₀_min B' (Or.inr hBc') hxB'
            · exact absurd
                (DyadicBox.mem_of_subbox (DyadicTree.mem_of_mem_famBoxes (hUch_val c' hc').2 hBc')
                  hxB')
                (hno_other c' hc' heqc)
      · rw [hgo_eq]
        cases hu : uBest with
        | none =>
          rw [hu, DyadicTree.isDeepestIn_none_iff] at hUdeep_x
          rw [DyadicTree.isDeepestIn_none_iff]
          intro B hB hxB
          rcases hsplit_mem B hB hxB with hsup | ⟨c', hc', hBc'⟩
          · exact hUdeep_x B hsup hxB
          · exact hno_ch c' hc'
              (DyadicBox.mem_of_subbox (DyadicTree.mem_of_mem_famBoxes (hUch_val c' hc').2 hBc')
                hxB)
        | some B₀ =>
          rw [hu, DyadicTree.isDeepestIn_some_iff] at hUdeep_x
          rw [DyadicTree.isDeepestIn_some_iff]
          refine ⟨?_, hUdeep_x.2.1, fun B' hB' hxB' ↦ ?_⟩
          · rcases hUdeep_x.1 with hAnc | hTsup
            · exact Or.inl hAnc
            · exact Or.inr hTsup.1
          · rcases hsplit_mem B' hB' hxB' with hsup | ⟨c', hc', hBc'⟩
            · exact hUdeep_x.2.2 B' hsup hxB'
            · exact absurd
                (DyadicBox.mem_of_subbox (DyadicTree.mem_of_mem_famBoxes (hUch_val c' hc').2 hBc')
                  hxB')
                (hno_ch c' hc')
    · simp only [hxU, ↓reduceIte]
      have hno_U : ∀ B ∈ U.famBoxes, ¬ B.mem x := fun B hBU hxB ↦
        hxU (DyadicBox.mem_of_subbox (DyadicTree.mem_of_mem_famBoxes hUval hBU) hxB)
      cases rem with
      | none =>
        have hUT : U = T := hrem_spec.1
        simp only [Option.map_none]
        cases hanc_eq : anc with
        | none =>
          rw [DyadicTree.isDeepestIn_none_iff]
          intro B hB hxB
          rcases hB with hA | hBT
          · rw [DyadicTree.ancSet_none] at hA; exact False.elim hA
          · exact hno_U B (hUT.symm ▸ hBT) hxB
        | some A =>
          rw [DyadicTree.isDeepestIn_some_iff]
          refine ⟨Or.inl (by rw [DyadicTree.ancSet_some]; rfl), hxAnc A hanc_eq,
            fun B' hB' hxB' ↦ ?_⟩
          rcases hB' with hA | hBT
          · rw [DyadicTree.ancSet_some] at hA; rw [Set.mem_singleton_iff.mp hA]
          · exact absurd hxB' (hno_U B' (hUT.symm ▸ hBT))
      | some T' =>
        rcases hrem_spec with ⟨hT'_val, hT'_box, hT'_sz, hT'_fam, -⟩
        have hsz : T'.size < T.size := by have := U.size_pos; omega
        have hT'_ih := build_spec T' anc hT'_val (fun A hA ↦ hT'_box ▸ hanc A hA)
        have hT'_loc := hT'_ih.2.2.1 x hxAnc
        simp only [Option.map_some]
        cases hans : (build T' anc).locate x with
        | none =>
          rw [hans, DyadicTree.isDeepestIn_none_iff] at hT'_loc
          rw [DyadicTree.isDeepestIn_none_iff]
          intro B hB hxB
          rcases hB with hA | hBT
          · exact hT'_loc B (Or.inl hA) hxB
          · rw [hT'_fam] at hBT
            rcases hBT with hBU | hBT'
            · exact hno_U B hBU hxB
            · exact hT'_loc B (Or.inr hBT') hxB
        | some B₀ =>
          rw [hans, DyadicTree.isDeepestIn_some_iff] at hT'_loc
          rw [DyadicTree.isDeepestIn_some_iff]
          rcases hT'_loc with ⟨hB₀_mem, hB₀_x, hB₀_min⟩
          refine ⟨?_, hB₀_x, fun B' hB' hxB' ↦ ?_⟩
          · rcases hB₀_mem with hA | hBT'
            · exact Or.inl hA
            · exact Or.inr (by rw [hT'_fam]; exact Or.inr hBT')
          · rcases hB' with hA | hBT
            · exact hB₀_min B' (Or.inl hA) hxB'
            · rw [hT'_fam] at hBT
              rcases hBT with hBU | hBT'
              · exact absurd hxB' (hno_U B' hBU)
              · exact hB₀_min B' (Or.inr hBT') hxB'
  -- 4. LocateBox steps bound
  have hboxSteps : ∀ Q : DyadicBox d,
      (build T anc).locateBoxSteps Q ≤ (2 ^ d + 1) * (Nat.log 2 T.size + 1) := by
    intro Q
    rw [hbuild_eq]
    unfold locateBoxSteps
    by_cases hQU : Q.subbox U.box
    · simp only [hQU, ↓reduceIte]
      have hgo : ∀ l : List (DyadicTree d),
          (∀ c ∈ l, 2 * c.size ≤ T.size ∧
            (build c uBest).locateBoxSteps Q ≤ (2 ^ d + 1) * (Nat.log 2 c.size + 1)) →
          locateBoxSteps.goSteps Q (l.map fun c ↦ (c.box, build c uBest)) ≤
            l.length + (2 ^ d + 1) * Nat.log 2 T.size := by
        intro l
        induction l with
        | nil => intro _; simp [locateBoxSteps.goSteps]
        | cons c rest ih =>
          intro hall
          have ⟨hc_half, hc_st⟩ := hall c List.mem_cons_self
          have hlog : Nat.log 2 c.size + 1 ≤ Nat.log 2 T.size :=
            nat_log2_le_of_two_mul_le c.size_pos hc_half
          simp only [List.map_cons, locateBoxSteps.goSteps, List.length_cons]
          by_cases hQc : Q.subbox c.box
          · simp only [hQc, ↓reduceIte]
            have hmul : (2 ^ d + 1) * (Nat.log 2 c.size + 1) ≤ (2 ^ d + 1) * Nat.log 2 T.size :=
              Nat.mul_le_mul_left _ hlog
            omega
          · simp only [hQc, ↓reduceIte]
            have hrest := ih fun y hy ↦ hall y (List.mem_cons_of_mem _ hy)
            omega
      have h1 := hgo U.children fun c hc ↦ ⟨hUch_le c hc, (hch_ih c hc).2.2.2.1 Q⟩
      have hmul : (2 ^ d + 1) * (Nat.log 2 T.size + 1) =
          1 + 2 ^ d + (2 ^ d + 1) * Nat.log 2 T.size := by ring
      omega
    · simp only [hQU, ↓reduceIte]
      cases rem with
      | none =>
        simp only [Option.map_none, add_zero]
        have hpos : 1 ≤ 2 ^ d + 1 := by omega
        have hpos2 : 1 ≤ Nat.log 2 T.size + 1 := by omega
        exact le_trans (by omega) (Nat.mul_le_mul hpos hpos2)
      | some T' =>
        rcases hrem_spec with ⟨hT'_val, hT'_box, hT'_sz, -, -⟩
        have hsz : T'.size < T.size := by have := U.size_pos; omega
        have hT'_half : 2 * T'.size ≤ T.size := by omega
        have hT'_ih := build_spec T' anc hT'_val (fun A hA ↦ hT'_box ▸ hanc A hA)
        have hlog : Nat.log 2 T'.size + 1 ≤ Nat.log 2 T.size :=
          nat_log2_le_of_two_mul_le T'.size_pos hT'_half
        simp only [Option.map_some]
        have hst := hT'_ih.2.2.2.1 Q
        have hmul : (2 ^ d + 1) * (Nat.log 2 T'.size + 1) ≤ (2 ^ d + 1) * Nat.log 2 T.size :=
          Nat.mul_le_mul_left _ hlog
        have heq : (2 ^ d + 1) * (Nat.log 2 T.size + 1) =
            (2 ^ d + 1) * Nat.log 2 T.size + (2 ^ d + 1) := by ring
        omega
  -- 5. Soundness and completeness of `locateBox`
  have hboxLoc : ∀ Q : DyadicBox d, (∀ A, anc = some A → Q.subbox A) →
      IsDeepestContaining (DyadicTree.ancSet anc ∪ T.famBoxes) Q ((build T anc).locateBox Q) := by
    intro Q hQAnc
    rw [hbuild_eq]
    unfold locateBox
    by_cases hQU : Q.subbox U.box
    · simp only [hQU, ↓reduceIte]
      have hxU : U.box.mem Q.center := DyadicBox.mem_of_subbox hQU Q.center_mem
      have hUdeep_Q := hUdeep Q.center hxU
      have hQ_uBest : ∀ A, uBest = some A → Q.subbox A := fun A hA ↦
        DyadicBox.subbox_trans hQU (huBest_sub A hA)
      have hsplit_sub : ∀ B, B ∈ DyadicTree.ancSet anc ∪ T.famBoxes → Q.subbox B →
          (B ∈ DyadicTree.ancSet anc ∪ { C ∈ T.famBoxes | U.box.subbox C }) ∨
          (∃ c ∈ U.children, B ∈ c.famBoxes) := by
        intro B hB hQB
        rcases hB with hA | hT
        · exact Or.inl (Or.inl hA)
        · have hxB : B.mem Q.center := DyadicBox.mem_of_subbox hQB Q.center_mem
          have hB_in_U_or_rem : B ∈ U.famBoxes ∨ U.box.strictSubbox B := by
            cases rem with
            | none => exact Or.inl (hrem_spec.1.symm ▸ hT)
            | some T' =>
              rw [hrem_spec.2.2.2.1] at hT
              rcases hT with hU' | hT'
              · exact Or.inl hU'
              · exact Or.inr (hrem_spec.2.2.2.2 B hT' Q.center hxU hxB)
          rcases hB_in_U_or_rem with hBU | hUstrictB
          · rcases DyadicTree.mem_famBoxes_iff.mp hBU with ⟨_, rfl⟩ | ⟨c, hc, hBc⟩
            · exact Or.inl (Or.inr ⟨hT, DyadicBox.subbox_refl U.box⟩)
            · exact Or.inr ⟨c, hc, hBc⟩
          · exact Or.inl (Or.inr ⟨hT, DyadicBox.subbox_of_strictSubbox hUstrictB⟩)
      have hgo_spec : ∀ l : List (DyadicTree d),
          (∃ c ∈ l, Q.subbox c.box ∧
            locateBox.goChildren uBest Q (l.map fun c ↦ (c.box, build c uBest)) =
              (build c uBest).locateBox Q) ∨
          ((∀ c ∈ l, ¬ Q.subbox c.box) ∧
            locateBox.goChildren uBest Q (l.map fun c ↦ (c.box, build c uBest)) = uBest) := by
        intro l
        induction l with
        | nil => exact Or.inr ⟨fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
        | cons c rest ih =>
          simp only [List.map_cons, locateBox.goChildren]
          by_cases hQc : Q.subbox c.box
          · simp only [hQc, ↓reduceIte]
            exact Or.inl ⟨c, List.mem_cons_self, hQc, rfl⟩
          · simp only [hQc, ↓reduceIte]
            rcases ih with ⟨c', hc', hQc', heq⟩ | ⟨hno, heq⟩
            · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', hQc', heq⟩
            · refine Or.inr ⟨fun y hy ↦ ?_, heq⟩
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hQc
              · exact hno y hy'
      rcases hgo_spec U.children with ⟨c, hc, hQc, hgo_eq⟩ | ⟨hno_ch, hgo_eq⟩
      · rw [hgo_eq]
        have hc_deep := (hch_ih c hc).2.2.2.2 Q hQ_uBest
        have hno_other : ∀ c' ∈ U.children, c' ≠ c → ¬ Q.subbox c'.box := by
          intro c' hc' hne hQc'
          have hso_ne : DyadicBox.subOrthant U.box c'.box ≠ DyadicBox.subOrthant U.box c.box :=
            pairwise_ne_of_symm (fun _ _ h ↦ h.symm) hUch_pw hc' hc hne
          exact DyadicBox.subOrthant_ne_disjoint (hUch_val c' hc').1 (hUch_val c hc).1 hso_ne
            Q.center ⟨DyadicBox.mem_of_subbox hQc' Q.center_mem,
              DyadicBox.mem_of_subbox hQc Q.center_mem⟩
        cases hans : (build c uBest).locateBox Q with
        | none =>
          rw [hans, isDeepestContaining_none_iff] at hc_deep
          rw [isDeepestContaining_none_iff]
          intro B hB hQB
          rcases hsplit_sub B hB hQB with hsup | ⟨c', hc', hBc'⟩
          · cases hu : uBest with
            | none =>
              rw [hu, DyadicTree.isDeepestIn_none_iff] at hUdeep_Q
              exact hUdeep_Q B hsup (DyadicBox.mem_of_subbox hQB Q.center_mem)
            | some A =>
              have hA_in : A ∈ DyadicTree.ancSet uBest := by
                rw [hu, DyadicTree.ancSet_some]; exact rfl
              exact hc_deep A (Or.inl hA_in) (hQ_uBest A hu)
          · by_cases heqc : c' = c
            · subst heqc; exact hc_deep B (Or.inr hBc') hQB
            · exact hno_other c' hc' heqc
                (DyadicBox.subbox_trans hQB
                  (DyadicTree.mem_of_mem_famBoxes (hUch_val c' hc').2 hBc'))
        | some B₀ =>
          rw [hans, isDeepestContaining_some_iff] at hc_deep
          rw [isDeepestContaining_some_iff]
          rcases hc_deep with ⟨hB₀_mem, hB₀_Q, hB₀_min⟩
          have hB₀_in_all : B₀ ∈ DyadicTree.ancSet anc ∪ T.famBoxes := by
            rcases hB₀_mem with hA | hBc
            · cases hu : uBest with
              | none => simp [hu, DyadicTree.ancSet_none] at hA
              | some A =>
                rw [hu, DyadicTree.ancSet_some] at hA
                rw [hu, DyadicTree.isDeepestIn_some_iff] at hUdeep_Q
                have hEq : B₀ = A := Set.mem_singleton_iff.mp hA
                subst hEq
                rcases hUdeep_Q.1 with hAnc | hTsup
                · exact Or.inl hAnc
                · exact Or.inr hTsup.1
            · exact Or.inr (hc_sub_Tfam c hc B₀ hBc)
          refine ⟨hB₀_in_all, hB₀_Q, fun B' hB' hQB' ↦ ?_⟩
          rcases hsplit_sub B' hB' hQB' with hsup | ⟨c', hc', hBc'⟩
          · cases hu : uBest with
            | none =>
              rw [hu, DyadicTree.isDeepestIn_none_iff] at hUdeep_Q
              exact absurd (DyadicBox.mem_of_subbox hQB' Q.center_mem) (hUdeep_Q B' hsup)
            | some A =>
              rw [hu, DyadicTree.isDeepestIn_some_iff] at hUdeep_Q
              have hA_le_B' : A.scale ≤ B'.scale :=
                hUdeep_Q.2.2 B' hsup (DyadicBox.mem_of_subbox hQB' Q.center_mem)
              have hB₀_le_A : B₀.scale ≤ A.scale :=
                hB₀_min A (Or.inl (by rw [hu, DyadicTree.ancSet_some]; rfl)) (hQ_uBest A hu)
              exact le_trans hB₀_le_A hA_le_B'
          · by_cases heqc : c' = c
            · subst heqc; exact hB₀_min B' (Or.inr hBc') hQB'
            · exact absurd
                (DyadicBox.subbox_trans hQB'
                  (DyadicTree.mem_of_mem_famBoxes (hUch_val c' hc').2 hBc'))
                (hno_other c' hc' heqc)
      · rw [hgo_eq]
        cases hu : uBest with
        | none =>
          rw [hu, DyadicTree.isDeepestIn_none_iff] at hUdeep_Q
          rw [isDeepestContaining_none_iff]
          intro B hB hQB
          rcases hsplit_sub B hB hQB with hsup | ⟨c', hc', hBc'⟩
          · exact hUdeep_Q B hsup (DyadicBox.mem_of_subbox hQB Q.center_mem)
          · exact hno_ch c' hc'
              (DyadicBox.subbox_trans hQB (DyadicTree.mem_of_mem_famBoxes (hUch_val c' hc').2 hBc'))
        | some B₀ =>
          rw [hu, DyadicTree.isDeepestIn_some_iff] at hUdeep_Q
          rw [isDeepestContaining_some_iff]
          refine ⟨?_, hQ_uBest B₀ hu, fun B' hB' hQB' ↦ ?_⟩
          · rcases hUdeep_Q.1 with hAnc | hTsup
            · exact Or.inl hAnc
            · exact Or.inr hTsup.1
          · rcases hsplit_sub B' hB' hQB' with hsup | ⟨c', hc', hBc'⟩
            · exact hUdeep_Q.2.2 B' hsup (DyadicBox.mem_of_subbox hQB' Q.center_mem)
            · exact absurd
                (DyadicBox.subbox_trans hQB'
                  (DyadicTree.mem_of_mem_famBoxes (hUch_val c' hc').2 hBc'))
                (hno_ch c' hc')
    · simp only [hQU, ↓reduceIte]
      have hno_U : ∀ B ∈ U.famBoxes, ¬ Q.subbox B := fun B hBU hQB ↦
        hQU (DyadicBox.subbox_trans hQB (DyadicTree.mem_of_mem_famBoxes hUval hBU))
      cases rem with
      | none =>
        have hUT : U = T := hrem_spec.1
        simp only [Option.map_none]
        cases hanc_eq : anc with
        | none =>
          rw [isDeepestContaining_none_iff]
          intro B hB hQB
          rcases hB with hA | hBT
          · rw [DyadicTree.ancSet_none] at hA; exact False.elim hA
          · exact hno_U B (hUT.symm ▸ hBT) hQB
        | some A =>
          rw [isDeepestContaining_some_iff]
          refine ⟨Or.inl (by rw [DyadicTree.ancSet_some]; rfl), hQAnc A hanc_eq,
            fun B' hB' hQB' ↦ ?_⟩
          rcases hB' with hA | hBT
          · rw [DyadicTree.ancSet_some] at hA; rw [Set.mem_singleton_iff.mp hA]
          · exact absurd hQB' (hno_U B' (hUT.symm ▸ hBT))
      | some T' =>
        rcases hrem_spec with ⟨hT'_val, hT'_box, hT'_sz, hT'_fam, -⟩
        have hsz : T'.size < T.size := by have := U.size_pos; omega
        have hT'_ih := build_spec T' anc hT'_val (fun A hA ↦ hT'_box ▸ hanc A hA)
        have hT'_loc := hT'_ih.2.2.2.2 Q hQAnc
        simp only [Option.map_some]
        cases hans : (build T' anc).locateBox Q with
        | none =>
          rw [hans, isDeepestContaining_none_iff] at hT'_loc
          rw [isDeepestContaining_none_iff]
          intro B hB hQB
          rcases hB with hA | hBT
          · exact hT'_loc B (Or.inl hA) hQB
          · rw [hT'_fam] at hBT
            rcases hBT with hBU | hBT'
            · exact hno_U B hBU hQB
            · exact hT'_loc B (Or.inr hBT') hQB
        | some B₀ =>
          rw [hans, isDeepestContaining_some_iff] at hT'_loc
          rw [isDeepestContaining_some_iff]
          rcases hT'_loc with ⟨hB₀_mem, hB₀_Q, hB₀_min⟩
          refine ⟨?_, hB₀_Q, fun B' hB' hQB' ↦ ?_⟩
          · rcases hB₀_mem with hA | hBT'
            · exact Or.inl hA
            · exact Or.inr (by rw [hT'_fam]; exact Or.inr hBT')
          · rcases hB' with hA | hBT
            · exact hB₀_min B' (Or.inl hA) hQB'
            · rw [hT'_fam] at hBT
              rcases hBT with hBU | hBT'
              · exact absurd hQB' (hno_U B' hBU)
              · exact hB₀_min B' (Or.inr hBT') hQB'
  exact ⟨hnc, hsteps, hloc, hboxSteps, hboxLoc⟩
termination_by T.size

end CentroidTree

/-! ### Full `ℝ^d` dyadic point and box location across all `2^d` orthants -/

/-- Multi-orthant point- and box-location structure for an arbitrary finite family
`F : Finset (DyadicBox d)` in `ℝ^d`. -/
structure DyadicPointLoc (d : ℕ) where
  /-- One centroid decomposition tree per orthant `Fin d → Bool`. -/
  orthantTree : (Fin d → Bool) → CentroidTree d

namespace DyadicPointLoc

variable {d : ℕ}

/-- Total number of nodes across all `2^d` orthant centroid trees. -/
def space (pl : DyadicPointLoc d) : ℕ :=
  ∑ o : Fin d → Bool, (pl.orthantTree o).nodeCount

/-- Locate the deepest indexed box containing point `x ∈ ℝ^d`. -/
noncomputable def locate (pl : DyadicPointLoc d) (x : EuclideanSpace ℝ (Fin d)) :
    Option (DyadicBox d) :=
  (pl.orthantTree (DyadicBox.orthantOfPoint x)).locate x

/-- Number of box-containment tests performed during `locate`. -/
noncomputable def locateSteps (pl : DyadicPointLoc d) (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  (pl.orthantTree (DyadicBox.orthantOfPoint x)).locateSteps x

/-- Locate the deepest indexed box containing query dyadic box `Q`. -/
def locateBox (pl : DyadicPointLoc d) (Q : DyadicBox d) : Option (DyadicBox d) :=
  (pl.orthantTree (DyadicBox.orthantOfBox Q)).locateBox Q

/-- Number of `subbox` tests performed during `locateBox`. -/
def locateBoxSteps (pl : DyadicPointLoc d) (Q : DyadicBox d) : ℕ :=
  (pl.orthantTree (DyadicBox.orthantOfBox Q)).locateBoxSteps Q

/-- Construct a `DyadicPointLoc d` for any finite family `F : Finset (DyadicBox d)`. -/
noncomputable def build (F : Finset (DyadicBox d)) : DyadicPointLoc d where
  orthantTree := fun o ↦
    let K := Classical.choose (DyadicBox.exists_orthantRoot_scale F)
    let Fo := F.filter fun B ↦ DyadicBox.orthantOfBox B = o
    let T := DyadicTree.buildFromFinset (DyadicBox.orthantRoot o K) Fo
    CentroidTree.build T none

/-- **Dyadic Point & Box Location Theorem**: For any finite family `F : Finset (DyadicBox d)`,
`DyadicPointLoc.build F` uses at most `2 * |F| + 2^d` nodes, answers every point and enclosing-box
query in at most `(2^d + 1) * (Nat.log 2 (2 * |F| + 1) + 1)` tests, and returns the exact deepest
box in `F` containing `x` (or enclosing `Q`). -/
theorem build_spec (F : Finset (DyadicBox d)) :
    let pl := build F
    pl.space ≤ 2 * F.card + 2 ^ d ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      pl.locateSteps x ≤ (2 ^ d + 1) * (Nat.log 2 (2 * F.card + 1) + 1)) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      DyadicTree.IsDeepestIn (F : Set (DyadicBox d)) x (pl.locate x)) ∧
    (∀ Q : DyadicBox d,
      pl.locateBoxSteps Q ≤ (2 ^ d + 1) * (Nat.log 2 (2 * F.card + 1) + 1)) ∧
    (∀ Q : DyadicBox d,
      IsDeepestContaining (F : Set (DyadicBox d)) Q (pl.locateBox Q)) := by
  set K := Classical.choose (DyadicBox.exists_orthantRoot_scale F)
  have hK : ∀ B ∈ F, B.subbox (DyadicBox.orthantRoot (DyadicBox.orthantOfBox B) K) :=
    Classical.choose_spec (DyadicBox.exists_orthantRoot_scale F)
  let Fo : (Fin d → Bool) → Finset (DyadicBox d) := fun o ↦
    F.filter fun B ↦ DyadicBox.orthantOfBox B = o
  let To : (Fin d → Bool) → DyadicTree d := fun o ↦
    DyadicTree.buildFromFinset (DyadicBox.orthantRoot o K) (Fo o)
  have hTo_spec : ∀ o, (To o).IsValid ∧ (To o).box = DyadicBox.orthantRoot o K ∧
      (To o).famBoxes = (Fo o : Set (DyadicBox d)) ∧ (To o).size ≤ 2 * (Fo o).card + 1 := by
    intro o
    refine DyadicTree.buildFromFinset_spec _ _ fun B hB ↦ ?_
    rcases Finset.mem_filter.mp hB with ⟨hBF, ho⟩
    rw [← ho]; exact hK B hBF
  have hCo_spec : ∀ o,
      (CentroidTree.build (To o) none).nodeCount ≤ (To o).size ∧
      (∀ x, (CentroidTree.build (To o) none).locateSteps x ≤
        (2 ^ d + 1) * (Nat.log 2 (To o).size + 1)) ∧
      (∀ x, DyadicTree.IsDeepestIn (DyadicTree.ancSet none ∪ (To o).famBoxes) x
        ((CentroidTree.build (To o) none).locate x)) ∧
      (∀ Q, (CentroidTree.build (To o) none).locateBoxSteps Q ≤
        (2 ^ d + 1) * (Nat.log 2 (To o).size + 1)) ∧
      (∀ Q, IsDeepestContaining (DyadicTree.ancSet none ∪ (To o).famBoxes) Q
        ((CentroidTree.build (To o) none).locateBox Q)) := by
    intro o
    have h := CentroidTree.build_spec (To o) none (hTo_spec o).1 (fun _ hA ↦ by simp at hA)
    exact ⟨h.1, h.2.1, fun x ↦ h.2.2.1 x (fun _ hA ↦ by simp at hA),
      h.2.2.2.1, fun Q ↦ h.2.2.2.2 Q (fun _ hA ↦ by simp at hA)⟩
  have hTo_sz_le : ∀ o, (To o).size ≤ 2 * F.card + 1 := fun o ↦ by
    have hcard_le : (Fo o).card ≤ F.card := Finset.card_filter_le _ _
    have hsz0 := (hTo_spec o).2.2.2
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Space bound
    have hpart : ∑ o : Fin d → Bool, (Fo o).card = F.card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := DyadicBox.orthantOfBox)
        (s := F) (t := (Finset.univ : Finset (Fin d → Bool))) (fun _ _ ↦ Finset.mem_univ _)
      exact h.symm
    calc (build F).space
        = ∑ o : Fin d → Bool, (CentroidTree.build (To o) none).nodeCount := rfl
      _ ≤ ∑ o : Fin d → Bool, (2 * (Fo o).card + 1) :=
          Finset.sum_le_sum fun o _ ↦ le_trans (hCo_spec o).1 (hTo_spec o).2.2.2
      _ = 2 * (∑ o : Fin d → Bool, (Fo o).card) + ∑ _o : Fin d → Bool, 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * F.card + 2 ^ d := by simp [hpart, Fintype.card_pi]
  · -- Point locateSteps bound
    intro x
    set o := DyadicBox.orthantOfPoint x
    have hlog : Nat.log 2 (To o).size ≤ Nat.log 2 (2 * F.card + 1) :=
      Nat.log_mono_right (hTo_sz_le o)
    calc (build F).locateSteps x
        = (CentroidTree.build (To o) none).locateSteps x := rfl
      _ ≤ (2 ^ d + 1) * (Nat.log 2 (To o).size + 1) := (hCo_spec o).2.1 x
      _ ≤ (2 ^ d + 1) * (Nat.log 2 (2 * F.card + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
  · -- Point locate soundness/completeness
    intro x
    set o := DyadicBox.orthantOfPoint x
    have hloc := (hCo_spec o).2.2.1 x
    rw [DyadicTree.ancSet_none, Set.empty_union, (hTo_spec o).2.2.1] at hloc
    have hmem_iff : ∀ B : DyadicBox d, B.mem x → (B ∈ Fo o ↔ B ∈ F) := by
      intro B hxB
      simp only [Fo, Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      exact DyadicBox.orthantOfBox_eq_of_mem hxB
    change DyadicTree.IsDeepestIn (F : Set (DyadicBox d)) x
      ((CentroidTree.build (To o) none).locate x)
    cases hans : (CentroidTree.build (To o) none).locate x with
    | none =>
      rw [hans, DyadicTree.isDeepestIn_none_iff] at hloc
      rw [DyadicTree.isDeepestIn_none_iff]
      intro B hBF hxB
      exact hloc B ((hmem_iff B hxB).mpr hBF) hxB
    | some B₀ =>
      rw [hans, DyadicTree.isDeepestIn_some_iff] at hloc
      rw [DyadicTree.isDeepestIn_some_iff]
      rcases hloc with ⟨hB₀_Fo, hB₀_x, hB₀_min⟩
      refine ⟨(hmem_iff B₀ hB₀_x).mp hB₀_Fo, hB₀_x, fun B' hB'F hxB' ↦ ?_⟩
      exact hB₀_min B' ((hmem_iff B' hxB').mpr hB'F) hxB'
  · -- Box locateBoxSteps bound
    intro Q
    set o := DyadicBox.orthantOfBox Q
    have hlog : Nat.log 2 (To o).size ≤ Nat.log 2 (2 * F.card + 1) :=
      Nat.log_mono_right (hTo_sz_le o)
    calc (build F).locateBoxSteps Q
        = (CentroidTree.build (To o) none).locateBoxSteps Q := rfl
      _ ≤ (2 ^ d + 1) * (Nat.log 2 (To o).size + 1) := (hCo_spec o).2.2.2.1 Q
      _ ≤ (2 ^ d + 1) * (Nat.log 2 (2 * F.card + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
  · -- Box locateBox soundness/completeness
    intro Q
    set o := DyadicBox.orthantOfBox Q
    have hloc := (hCo_spec o).2.2.2.2 Q
    rw [DyadicTree.ancSet_none, Set.empty_union, (hTo_spec o).2.2.1] at hloc
    have hmem_iff : ∀ B : DyadicBox d, Q.subbox B → (B ∈ Fo o ↔ B ∈ F) := by
      intro B hQB
      simp only [Fo, Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      have h1 := DyadicBox.orthantOfBox_eq_of_mem Q.center_mem
      have h2 := DyadicBox.orthantOfBox_eq_of_mem (DyadicBox.mem_of_subbox hQB Q.center_mem)
      exact h2.trans h1.symm
    change IsDeepestContaining (F : Set (DyadicBox d)) Q
      ((CentroidTree.build (To o) none).locateBox Q)
    cases hans : (CentroidTree.build (To o) none).locateBox Q with
    | none =>
      rw [hans, isDeepestContaining_none_iff] at hloc
      rw [isDeepestContaining_none_iff]
      intro B hBF hQB
      exact hloc B ((hmem_iff B hQB).mpr hBF) hQB
    | some B₀ =>
      rw [hans, isDeepestContaining_some_iff] at hloc
      rw [isDeepestContaining_some_iff]
      rcases hloc with ⟨hB₀_Fo, hB₀_Q, hB₀_min⟩
      refine ⟨(hmem_iff B₀ hB₀_Q).mp hB₀_Fo, hB₀_Q, fun B' hB'F hQB' ↦ ?_⟩
      exact hB₀_min B' ((hmem_iff B' hQB').mpr hB'F) hQB'

end DyadicPointLoc

/-- Number of 2D dyadic subboxes of `Q` with scale in `[Q.scale - m, Q.scale]` is at most
`2 * 4 ^ m`. -/
theorem card_subboxes_scale_ge_le (Q : DyadicBox 2) (m : ℕ)
    (F : Finset (DyadicBox 2))
    (hF : ∀ B ∈ F, B.subbox Q ∧ Q.scale - (m : ℤ) ≤ B.scale) :
    F.card ≤ 2 * 4 ^ m := by
  classical
  have hlevel : ∀ j : ℕ, (F.filter fun B ↦ B.scale = Q.scale - (j : ℤ)).card ≤ 4 ^ j := by
    intro j
    let enc : DyadicBox 2 → Fin (2 ^ j) × Fin (2 ^ j) := fun B ↦
      let h2pos : 0 < 2 ^ j := Nat.pow_pos (by decide)
      let c0 := (B.coord 0 - ((2 ^ j : ℕ) : ℤ) * Q.coord 0).toNat
      let c1 := (B.coord 1 - ((2 ^ j : ℕ) : ℤ) * Q.coord 1).toNat
      (⟨min c0 (2 ^ j - 1), lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt h2pos.ne')⟩,
       ⟨min c1 (2 ^ j - 1), lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt h2pos.ne')⟩)
    have hrem_bound : ∀ B ∈ F.filter (fun B ↦ B.scale = Q.scale - (j : ℤ)), ∀ i : Fin 2,
        0 ≤ B.coord i - ((2 ^ j : ℕ) : ℤ) * Q.coord i ∧
        B.coord i - ((2 ^ j : ℕ) : ℤ) * Q.coord i < ((2 ^ j : ℕ) : ℤ) := by
      intro B hB i
      rcases Finset.mem_filter.mp hB with ⟨hBF, hsc⟩
      have hsub := DyadicBox.subbox_iff.mp (hF B hBF).1
      have hpc := DyadicBox.parent_coord B Q.scale i
      rw [hsub.2] at hpc
      have hexp : (Q.scale - B.scale).toNat = j := by omega
      rw [hexp] at hpc
      have hpos : (0 : ℤ) < ((2 ^ j : ℕ) : ℤ) := by positivity
      have hdiv := Int.mul_ediv_add_emod (B.coord i) ((2 ^ j : ℕ) : ℤ)
      rw [← hpc] at hdiv
      have hmod0 := Int.emod_nonneg (B.coord i) hpos.ne'
      have hmod1 := Int.emod_lt_of_pos (B.coord i) hpos
      omega
    have hinj :
        Set.InjOn enc ((F.filter fun B ↦ B.scale = Q.scale - (j : ℤ)) : Set (DyadicBox 2)) := by
      intro A hA B hB heq
      have hAsc := (Finset.mem_filter.mp hA).2
      have hBsc := (Finset.mem_filter.mp hB).2
      have h2pos : 0 < 2 ^ j := by positivity
      ext i
      · omega
      · have htoNat : ∀ z : ℤ, 0 ≤ z → z < ((2 ^ j : ℕ) : ℤ) → z.toNat ≤ 2 ^ j - 1 := by
          intro z hz0 hz1
          have hlt : z.toNat < 2 ^ j := by exact_mod_cast (Int.toNat_of_nonneg hz0).symm ▸ hz1
          omega
        have htoNat_inj : ∀ z₁ z₂ : ℤ, 0 ≤ z₁ → 0 ≤ z₂ → z₁.toNat = z₂.toNat → z₁ = z₂ := by
          intro z₁ z₂ h1 h2 h
          rw [← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg h2, h]
        fin_cases i
        · have hA0 := hrem_bound A hA 0
          have hB0 := hrem_bound B hB 0
          have hc := congrArg (fun p : Fin (2 ^ j) × Fin (2 ^ j) ↦ p.1.1) heq
          dsimp only [enc] at hc
          rw [Nat.min_eq_left (htoNat _ hA0.1 hA0.2),
            Nat.min_eq_left (htoNat _ hB0.1 hB0.2)] at hc
          have he := htoNat_inj _ _ hA0.1 hB0.1 hc
          change A.coord 0 = B.coord 0
          omega
        · have hA1 := hrem_bound A hA 1
          have hB1 := hrem_bound B hB 1
          have hc := congrArg (fun p : Fin (2 ^ j) × Fin (2 ^ j) ↦ p.2.1) heq
          dsimp only [enc] at hc
          rw [Nat.min_eq_left (htoNat _ hA1.1 hA1.2),
            Nat.min_eq_left (htoNat _ hB1.1 hB1.2)] at hc
          have he := htoNat_inj _ _ hA1.1 hB1.1 hc
          change A.coord 1 = B.coord 1
          omega
    calc (F.filter fun B ↦ B.scale = Q.scale - (j : ℤ)).card
        = ((F.filter fun B ↦ B.scale = Q.scale - (j : ℤ)).image enc).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin (2 ^ j) × Fin (2 ^ j)) := Finset.card_le_univ _
      _ = 2 ^ j * 2 ^ j := by simp
      _ = 4 ^ j := by rw [← mul_pow]; norm_num
  have hpart : F ⊆ (Finset.range (m + 1)).biUnion fun j ↦
      F.filter fun B ↦ B.scale = Q.scale - (j : ℤ) := by
    intro B hBF
    have hsub := DyadicBox.subbox_scale_le (hF B hBF).1
    have hge := (hF B hBF).2
    refine Finset.mem_biUnion.mpr ⟨(Q.scale - B.scale).toNat, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hBF, by omega⟩⟩
  have hsum_geo : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), 4 ^ j ≤ 2 * 4 ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ 4 k]
      omega
  calc F.card
      ≤ ((Finset.range (m + 1)).biUnion fun j ↦
          F.filter fun B ↦ B.scale = Q.scale - (j : ℤ)).card := Finset.card_le_card hpart
    _ ≤ ∑ j ∈ Finset.range (m + 1), (F.filter fun B ↦ B.scale = Q.scale - (j : ℤ)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (m + 1), 4 ^ j := Finset.sum_le_sum fun j _ ↦ hlevel j
    _ ≤ 2 * 4 ^ m := hsum_geo m

end Papers.arxiv_2407_19304
