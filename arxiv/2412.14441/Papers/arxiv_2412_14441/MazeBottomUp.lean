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

public import Papers.arxiv_2412_14441.MazeGeom
public import Papers.arxiv_2412_14441.GraphsAndPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 Support: Bottom-Up Dyadic APSP Exactness

This module proves the bottom-up exactness of dyadic subcube APSP over
`MazeWeight := MinTropical (WithTop (ℕ ×ₗ ℕ))` supporting Theorem 5 (`thm:3dmaze`).

## Main definitions

* `Papers.arxiv_2412_14441.projectUnionDistActive`: active-masked projection from
  `UnionPortal r` to `Portal (r + 1)`.
* `Papers.arxiv_2412_14441.dyadicPortalDist`, `Papers.arxiv_2412_14441.dyadicUnionStep`,
  `Papers.arxiv_2412_14441.dyadicUnionDist`: canonical bottom-up dyadic distance matrices.

## Main results

* `Papers.arxiv_2412_14441.unionStepMatrix_complete`: completeness of the inductive 1-hop union
  portal graph `unionStepMatrix` over `MinTropical (WithTop (ℕ ×ₗ ℕ))`.
* `Papers.arxiv_2412_14441.isExactSubcubeDist_dyadicPortalDist`: bottom-up dyadic portal
  distances are exact at every level `r`.
* `Papers.arxiv_2412_14441.dyadicUnionDist_spec`: shortest-distance exactness and portal-hop
  bounds (`hp < unionCount r`) for `dyadicUnionDist`.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### `MazeWeight` Helper Lemmas -/

/-- Order characterization on finite `MazeWeight` values. -/
theorem mkMazeWeight_le_iff (d₁ p₁ d₂ p₂ : ℕ) :
    mkMazeWeight d₁ p₁ ≤ mkMazeWeight d₂ p₂ ↔ d₁ < d₂ ∨ (d₁ = d₂ ∧ p₁ ≤ p₂) := by
  rw [← MinTropical.untrop_le_iff]
  change (WithTop.some (toLex (d₁, p₁)) : WithTop (ℕ ×ₗ ℕ)) ≤ WithTop.some (toLex (d₂, p₂)) ↔ _
  rw [WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex]

/-- Any product of `MazeWeight`s equal to a finite weight decomposes into two finite weights. -/
theorem mul_eq_mkMazeWeight {a b : MazeWeight} {d hp : ℕ} (h : a * b = mkMazeWeight d hp) :
    ∃ d₁ hp₁ d₂ hp₂, a = mkMazeWeight d₁ hp₁ ∧ b = mkMazeWeight d₂ hp₂ ∧
      d₁ + d₂ = d ∧ hp₁ + hp₂ = hp := by
  cases ha : readMazeWeight a with
  | none =>
    rw [(readMazeWeight_eq_none_iff a).mp ha, zero_mul] at h
    have := congrArg readMazeWeight h
    simp at this
  | some p₁ =>
    cases hb : readMazeWeight b with
    | none =>
      rw [(readMazeWeight_eq_none_iff b).mp hb, mul_zero] at h
      have := congrArg readMazeWeight h
      simp at this
    | some p₂ =>
      have ha' := (readMazeWeight_eq_some_iff a p₁.1 p₁.2).mp ha
      have hb' := (readMazeWeight_eq_some_iff b p₂.1 p₂.2).mp hb
      rw [ha', hb', mkMazeWeight_mul] at h
      have hr := congrArg readMazeWeight h
      simp only [readMazeWeight_mk, Option.some.injEq, Prod.mk.injEq] at hr
      exact ⟨p₁.1, p₁.2, p₂.1, p₂.2, ha', hb', hr.1, hr.2⟩

/-- Any `MazeWeight` `≤ mkMazeWeight d hp` is finite with lexicographically smaller pair. -/
theorem le_mkMazeWeight {w : MazeWeight} {d hp : ℕ} (h : w ≤ mkMazeWeight d hp) :
    ∃ d' hp', w = mkMazeWeight d' hp' ∧ (d' < d ∨ (d' = d ∧ hp' ≤ hp)) := by
  cases hw : readMazeWeight w with
  | none =>
    rw [(readMazeWeight_eq_none_iff w).mp hw] at h
    rw [← MinTropical.untrop_le_iff] at h
    change (⊤ : WithTop (ℕ ×ₗ ℕ)) ≤ WithTop.some (toLex (d, hp)) at h
    simp at h
  | some p =>
    have hw' := (readMazeWeight_eq_some_iff w p.1 p.2).mp hw
    rw [hw', mkMazeWeight_le_iff] at h
    exact ⟨p.1, p.2, hw', h⟩

/-! ### Bottom-Up Exactness of Union APSP and Active-Masked Projection -/

/-- Soundness of arbitrary walks in `unionStepMatrix`: every walk with finite weight either has
zero length/cost or realizes a `SubcubeWalk` in the parent `(r + 1)`-cube of exact voxel length
`d` and portal-hop count `hp ≤ wl.length`. -/
theorem unionWalk_sound {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (Dchild : Coord3D 2 → Matrix (Portal r) (Portal r) MazeWeight)
    (hchild : ∀ oct, IsExactSubcubeDist M r (childOrigin r ox oy oz oct).1
      (childOrigin r ox oy oz oct).2.1 (childOrigin r ox oy oz oct).2.2
      (childFit hfit oct) (Dchild oct)) :
    ∀ (wl : List (UnionPortal r)) (u₁ : UnionPortal r) (d hp : ℕ),
      Cslib.Algorithms.ShortestPaths.walkWeight
        (unionStepMatrix M r ox oy oz hfit Dchild) u₁ wl = mkMazeWeight d hp →
      hp ≤ wl.length ∧
      ((wl.getLastD u₁ = u₁ ∧ d = 0 ∧ hp = 0) ∨
       (∃ v₁ v₂ l, unionVoxel M r ox oy oz hfit u₁ = some v₁ ∧
         unionVoxel M r ox oy oz hfit (wl.getLastD u₁) = some v₂ ∧
         SubcubeWalk M (r + 1) ox oy oz v₁ l ∧ l.getLastD v₁ = v₂ ∧ l.length = d ∧ 1 ≤ hp)) := by
  intro wl
  induction wl with
  | nil =>
    intro u₁ d hp hwt
    rw [Cslib.Algorithms.ShortestPaths.walkWeight_nil, one_eq_mkMazeWeight] at hwt
    have hr := congrArg readMazeWeight hwt
    simp only [readMazeWeight_mk, Option.some.injEq, Prod.mk.injEq] at hr
    exact ⟨by omega, Or.inl ⟨rfl, hr.1.symm, hr.2.symm⟩⟩
  | cons u' tl ih =>
    intro u₁ d hp hwt
    rw [Cslib.Algorithms.ShortestPaths.walkWeight_cons] at hwt
    obtain ⟨d₁, hp₁, d₂, hp₂, he₁, he₂, hds, hhps⟩ := mul_eq_mkMazeWeight hwt
    have hstep := unionStepMatrix_sound M r ox oy oz hfit Dchild hchild u₁ u' d₁ hp₁
      ((readMazeWeight_eq_some_iff _ d₁ hp₁).mpr he₁)
    obtain ⟨hhp₂_le, htail⟩ := ih u' d₂ hp₂ he₂
    have hhp₁_le : hp₁ ≤ 1 := by
      rcases hstep with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> omega
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    rw [List.getLastD_cons]
    rcases hstep with ⟨rfl, rfl, rfl⟩ | ⟨v₁, v', l₁, hv₁, hv', hw₁, hlast₁, hlen₁, rfl⟩
    · rcases htail with ⟨hlast, rfl, rfl⟩ | ⟨v₁, v₂, l₂, hv₁, hv₂, hw₂, hlast₂, hlen₂, hhp₂⟩
      · exact Or.inl ⟨hlast, by omega, by omega⟩
      · exact Or.inr ⟨v₁, v₂, l₂, hv₁, hv₂, hw₂, hlast₂, by omega, by omega⟩
    · rcases htail with ⟨hlast, rfl, rfl⟩ | ⟨v'₂, v₂, l₂, hv'₂, hv₂, hw₂, hlast₂, hlen₂, hhp₂⟩
      · rw [hlast]
        exact Or.inr ⟨v₁, v', l₁, hv₁, hv', hw₁, hlast₁, by omega, by omega⟩
      · have hveq : v' = v'₂ := Option.some.inj (hv'.symm.trans hv'₂)
        subst hveq
        refine Or.inr ⟨v₁, v₂, l₁ ++ l₂, hv₁, hv₂, ?_, ?_, by simp [hlen₁, hlen₂, hds], by omega⟩
        · refine ⟨hw₁.1.append (hlast₁.symm ▸ hw₂.1), fun x hx => ?_⟩
          simp only [List.mem_cons, List.mem_append] at hx
          rcases hx with rfl | hx₁ | hx₂
          · exact hw₁.2 x (List.mem_cons_self ..)
          · exact hw₁.2 x (List.mem_cons_of_mem _ hx₁)
          · exact hw₂.2 x (List.mem_cons_of_mem _ hx₂)
        · rw [List.getLastD_append, hlast₁, hlast₂]

/-- Active-masked projection from the union portal distance matrix `DU` to the parent portal
distance matrix `Portal (r + 1)`. Inactive portals are masked to tropical `0` (`∞`), preventing
diagonal `1` entries on inactive slots from leaking to the parent level. -/
@[expose] def projectUnionDistActive (r : ℕ) (act : UnionPortal r → Bool)
    (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) :
    Matrix (Portal (r + 1)) (Portal (r + 1)) MazeWeight :=
  fun p₁ p₂ =>
    let vals : List MazeWeight :=
      (parentCandPortals r p₁).flatMap fun u₁ =>
        (parentCandPortals r p₂).map fun u₂ =>
          if act u₁ && act u₂ then
            match readMazeWeight (DU u₁ u₂) with
            | some (d, _) => mkMazeWeight d 0
            | none => 0
          else 0
    vals.foldl (· + ·) 0

private theorem foldl_add_zero_all {xs : List MazeWeight} (h : ∀ x ∈ xs, x = 0) :
    xs.foldl (· + ·) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha : a = 0 := h a (List.mem_cons_self ..)
    simp only [List.foldl_cons, ha, zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem foldl_add_eq_unique {xs : List MazeWeight} {v : MazeWeight}
    (h : ∀ x ∈ xs, x = 0 ∨ x = v) (hex : v ∈ xs) :
    xs.foldl (· + ·) 0 = v := by
  have hgen : ∀ (acc : MazeWeight) (ys : List MazeWeight),
      (acc = 0 ∨ acc = v) → (∀ y ∈ ys, y = 0 ∨ y = v) →
      (acc = v ∨ v ∈ ys) → ys.foldl (· + ·) acc = v := by
    intro acc ys
    induction ys generalizing acc with
    | nil =>
      intro _ _ hor
      rcases hor with rfl | hmem
      · rfl
      · simp at hmem
    | cons a as ihy =>
      intro hacc hys hor
      simp only [List.foldl_cons]
      have ha := hys a (List.mem_cons_self ..)
      have hacc' : acc + a = 0 ∨ acc + a = v := by
        rcases hacc with rfl | rfl <;> rcases ha with rfl | rfl
        · exact Or.inl (zero_add 0)
        · exact Or.inr (zero_add _)
        · exact Or.inr (add_zero _)
        · exact Or.inr (MinTropical.add_self _)
      have hor' : acc + a = v ∨ v ∈ as := by
        rcases hor with rfl | hmem
        · rcases ha with rfl | rfl
          · exact Or.inl (add_zero _)
          · exact Or.inl (MinTropical.add_self _)
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · rcases hacc with rfl | rfl
            · exact Or.inl (zero_add _)
            · exact Or.inl (MinTropical.add_self _)
          · exact Or.inr hmem'
      exact ihy (acc + a) hacc' (fun y hy => hys y (List.mem_cons_of_mem _ hy)) hor'
  exact hgen 0 xs (Or.inl rfl) h (Or.inr hex)

/-- Exact evaluation of `projectUnionDistActive` when `act` matches `unionVoxel`'s `.isSome`. -/
theorem projectUnionDistActive_eq {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (DU : Matrix (UnionPortal r) (UnionPortal r) MazeWeight) (p₁ p₂ : Portal (r + 1)) :
    (∀ v₁ v₂ u₁ u₂,
      portalVoxel M (r + 1) ox oy oz hfit p₁ = some v₁ →
      portalVoxel M (r + 1) ox oy oz hfit p₂ = some v₂ →
      u₁ ∈ parentCandPortals r p₁ → unionVoxel M r ox oy oz hfit u₁ = some v₁ →
      u₂ ∈ parentCandPortals r p₂ → unionVoxel M r ox oy oz hfit u₂ = some v₂ →
      projectUnionDistActive r (fun u => (unionVoxel M r ox oy oz hfit u).isSome) DU p₁ p₂ =
        match readMazeWeight (DU u₁ u₂) with
        | some (d, _) => mkMazeWeight d 0
        | none => 0) ∧
    ((portalVoxel M (r + 1) ox oy oz hfit p₁ = none ∨
      portalVoxel M (r + 1) ox oy oz hfit p₂ = none) →
      projectUnionDistActive r (fun u => (unionVoxel M r ox oy oz hfit u).isSome) DU p₁ p₂ = 0) :=
  by
  let act : UnionPortal r → Bool := fun u => (unionVoxel M r ox oy oz hfit u).isSome
  let f : UnionPortal r → UnionPortal r → MazeWeight := fun u₁ u₂ =>
    if act u₁ && act u₂ then
      match readMazeWeight (DU u₁ u₂) with
      | some (d, _) => mkMazeWeight d 0
      | none => 0
    else 0
  have hspec₁ := parentCandPortals_spec M r ox oy oz hfit p₁
  have hspec₂ := parentCandPortals_spec M r ox oy oz hfit p₂
  constructor
  · intro v₁ v₂ u₁ u₂ hv₁ hv₂ hu₁_mem hu₁_vox hu₂_mem hu₂_vox
    obtain ⟨u₁', _, hu₁_uniq⟩ := hspec₁.2 v₁ hv₁
    obtain ⟨u₂', _, hu₂_uniq⟩ := hspec₂.2 v₂ hv₂
    have heq₁ : u₁ = u₁' := hu₁_uniq u₁ ⟨hu₁_mem, hu₁_vox⟩
    have heq₂ : u₂ = u₂' := hu₂_uniq u₂ ⟨hu₂_mem, hu₂_vox⟩
    subst heq₁; subst heq₂
    let target : MazeWeight := match readMazeWeight (DU u₁ u₂) with
      | some (d, _) => mkMazeWeight d 0
      | none => 0
    dsimp only [projectUnionDistActive]
    refine foldl_add_eq_unique (v := target) ?_ ?_
    · intro x hx
      simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨a₁, ha₁_mem, a₂, ha₂_mem, rfl⟩ := hx
      by_cases hact : ((unionVoxel M r ox oy oz hfit a₁).isSome &&
          (unionVoxel M r ox oy oz hfit a₂).isSome) = true
      · simp only [Bool.and_eq_true] at hact
        obtain ⟨w₁, hw₁⟩ := Option.isSome_iff_exists.mp hact.1
        obtain ⟨w₂, hw₂⟩ := Option.isSome_iff_exists.mp hact.2
        have hpw₁ := hspec₁.1 a₁ ha₁_mem w₁ hw₁
        have hpw₂ := hspec₂.1 a₂ ha₂_mem w₂ hw₂
        have hw1eq : w₁ = v₁ := Option.some.inj (hpw₁.symm.trans hv₁)
        have hw2eq : w₂ = v₂ := Option.some.inj (hpw₂.symm.trans hv₂)
        subst hw1eq; subst hw2eq
        have ha1eq : a₁ = u₁ := hu₁_uniq a₁ ⟨ha₁_mem, hw₁⟩
        have ha2eq : a₂ = u₂ := hu₂_uniq a₂ ⟨ha₂_mem, hw₂⟩
        subst ha1eq; subst ha2eq
        right
        simp only [hw₁, hw₂, Option.isSome_some, Bool.and_self, ite_true, target]
      · left; simp [hact]
    · simp only [List.mem_flatMap, List.mem_map]
      refine ⟨u₁, hu₁_mem, u₂, hu₂_mem, ?_⟩
      simp only [hu₁_vox, hu₂_vox, Option.isSome_some, Bool.and_self, ite_true, target]
  · intro hnone
    dsimp only [projectUnionDistActive]
    refine foldl_add_zero_all fun x hx => ?_
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨a₁, ha₁_mem, a₂, ha₂_mem, rfl⟩ := hx
    have hfalse : ((unionVoxel M r ox oy oz hfit a₁).isSome &&
        (unionVoxel M r ox oy oz hfit a₂).isSome) = false := by
      rcases hnone with hn₁ | hn₂
      · have h1 : unionVoxel M r ox oy oz hfit a₁ = none := by
          cases h : unionVoxel M r ox oy oz hfit a₁ with
          | none => rfl
          | some w =>
            have := hspec₁.1 a₁ ha₁_mem w h
            rw [hn₁] at this; simp at this
        simp [h1]
      · have h2 : unionVoxel M r ox oy oz hfit a₂ = none := by
          cases h : unionVoxel M r ox oy oz hfit a₂ with
          | none => rfl
          | some w =>
            have := hspec₂.1 a₂ ha₂_mem w h
            rw [hn₂] at this; simp at this
        simp [h2]
    simp [hfalse]

/-- Completeness of `unionStepMatrix`: every `SubcubeWalk` in the parent `(r + 1)`-cube between
active union portals `u₁, u₂` is witnessed by a walk in `unionStepMatrix` of voxel-distance
`≤ l.length`. -/
theorem unionStepMatrix_complete {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (Dchild : Coord3D 2 → Matrix (Portal r) (Portal r) MazeWeight)
    (hchild : ∀ oct, IsExactSubcubeDist M r (childOrigin r ox oy oz oct).1
      (childOrigin r ox oy oz oct).2.1 (childOrigin r ox oy oz oct).2.2
      (childFit hfit oct) (Dchild oct)) :
    ∀ (m : ℕ) (u₁ u₂ : UnionPortal r) (v₁ v₂ : Coord3D (2 ^ q)) (l : List (Coord3D (2 ^ q))),
      l.length ≤ m →
      unionVoxel M r ox oy oz hfit u₁ = some v₁ →
      unionVoxel M r ox oy oz hfit u₂ = some v₂ →
      SubcubeWalk M (r + 1) ox oy oz v₁ l → l.getLastD v₁ = v₂ →
      ∃ (wl : List (UnionPortal r)) (d hp : ℕ),
        wl.getLastD u₁ = u₂ ∧
        readMazeWeight
          (Cslib.Algorithms.ShortestPaths.walkWeight
            (unionStepMatrix M r ox oy oz hfit Dchild) u₁ wl) = some (d, hp) ∧
        d ≤ l.length := by
  have h2pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
  have hoctOf : ∀ x : Coord3D (2 ^ q), inSubcube (r + 1) ox oy oz x →
      ∃ oct : Coord3D 2,
        inSubcube r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
          (childOrigin r ox oy oz oct).2.2 x := by
    intro x hx
    rw [inSubcube_iff] at hx
    refine ⟨(⟨(x.1.val - ox) / 2 ^ r, Nat.div_lt_of_lt_mul (by omega)⟩,
             ⟨(x.2.1.val - oy) / 2 ^ r, Nat.div_lt_of_lt_mul (by omega)⟩,
             ⟨(x.2.2.val - oz) / 2 ^ r, Nat.div_lt_of_lt_mul (by omega)⟩), ?_⟩
    rw [inSubcube_iff]
    simp only [childOrigin_fst, childOrigin_snd_fst, childOrigin_snd_snd]
    have hdm : ∀ a, a / 2 ^ r * 2 ^ r + a % 2 ^ r = a := fun a => by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hdm1 := hdm (x.1.val - ox); have hdm2 := hdm (x.2.1.val - oy)
    have hdm3 := hdm (x.2.2.val - oz)
    have hm1 := Nat.mod_lt (x.1.val - ox) h2pos; have hm2 := Nat.mod_lt (x.2.1.val - oy) h2pos
    have hm3 := Nat.mod_lt (x.2.2.val - oz) h2pos
    omega
  have hoct_disj : ∀ (x : Coord3D (2 ^ q)) (o₁ o₂ : Coord3D 2),
      inSubcube r (childOrigin r ox oy oz o₁).1 (childOrigin r ox oy oz o₁).2.1
        (childOrigin r ox oy oz o₁).2.2 x →
      inSubcube r (childOrigin r ox oy oz o₂).1 (childOrigin r ox oy oz o₂).2.1
        (childOrigin r ox oy oz o₂).2.2 x → o₁ = o₂ := by
    intro x o₁ o₂ h₁ h₂
    rw [inSubcube_iff] at h₁ h₂
    simp only [childOrigin_fst, childOrigin_snd_fst, childOrigin_snd_snd] at h₁ h₂
    have heq : ∀ (a b : Fin 2) (c z : ℕ), c + a.val * 2 ^ r ≤ z → z < c + a.val * 2 ^ r + 2 ^ r →
        c + b.val * 2 ^ r ≤ z → z < c + b.val * 2 ^ r + 2 ^ r → a = b := by
      intro a b c z ha1 ha2 hb1 hb2
      fin_cases a <;> fin_cases b <;> dsimp only at ha1 ha2 hb1 hb2 <;> first | rfl | omega
    exact Prod.ext (heq o₁.1 o₂.1 ox x.1.val h₁.1 h₁.2.1 h₂.1 h₂.2.1)
      (Prod.ext (heq o₁.2.1 o₂.2.1 oy x.2.1.val h₁.2.2.1 h₁.2.2.2.1 h₂.2.2.1 h₂.2.2.2.1)
        (heq o₁.2.2 o₂.2.2 oz x.2.2.val h₁.2.2.2.2.1 h₁.2.2.2.2.2 h₂.2.2.2.2.1 h₂.2.2.2.2.2))
  intro m
  induction m with
  | zero =>
    intro u₁ u₂ v₁ v₂ l hlen hv₁ hv₂ hwalk hlast
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl
    simp only [List.getLastD_nil] at hlast
    subst hlast
    obtain ⟨hin₁, hw₁⟩ :=
      portalVoxel_spec M r _ _ _ (childFit hfit (unionOct u₁)) (unionChild u₁) hv₁
    obtain ⟨hin₂, _⟩ :=
      portalVoxel_spec M r _ _ _ (childFit hfit (unionOct u₂)) (unionChild u₂) hv₂
    have hsame : unionOct u₁ = unionOct u₂ := hoct_disj v₁ _ _ hin₁ hin₂
    by_cases heq : u₁ = u₂
    · subst heq
      exact ⟨[], 0, 0, rfl, by simp [Cslib.Algorithms.ShortestPaths.walkWeight_nil], le_rfl⟩
    · have hv₂' : portalVoxel M r (childOrigin r ox oy oz (unionOct u₁)).1
          (childOrigin r ox oy oz (unionOct u₁)).2.1 (childOrigin r ox oy oz (unionOct u₁)).2.2
          (childFit hfit (unionOct u₁)) (unionChild u₂) = some v₁ := by
        rw [unionVoxel_eq] at hv₂; rwa [← hsame] at hv₂
      obtain ⟨d, hp, hdread, hdle⟩ :=
        (hchild (unionOct u₁) (unionChild u₁) (unionChild u₂)).2 v₁ v₁ [] hv₁ hv₂'
          ⟨hw₁, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hin₁⟩ rfl
      have hd0 : d = 0 := by simp at hdle; omega
      subst hd0
      refine ⟨[u₂], 0, 1, rfl, ?_, le_rfl⟩
      rw [Cslib.Algorithms.ShortestPaths.walkWeight_cons,
        Cslib.Algorithms.ShortestPaths.walkWeight_nil, mul_one, unionStepMatrix_apply]
      simp only [heq, ite_false, hsame, ite_true]
      rw [← hsame, hdread]; rfl
  | succ m ih =>
    intro u₁ u₂ v₁ v₂ l hlen hv₁ hv₂ hwalk hlast
    obtain ⟨hin₁, hw₁⟩ :=
      portalVoxel_spec M r _ _ _ (childFit hfit (unionOct u₁)) (unionChild u₁) hv₁
    by_cases hall : ∀ x ∈ v₁ :: l, inSubcube r (childOrigin r ox oy oz (unionOct u₁)).1
        (childOrigin r ox oy oz (unionOct u₁)).2.1 (childOrigin r ox oy oz (unionOct u₁)).2.2 x
    · have hv₂_in : inSubcube r (childOrigin r ox oy oz (unionOct u₁)).1
          (childOrigin r ox oy oz (unionOct u₁)).2.1
          (childOrigin r ox oy oz (unionOct u₁)).2.2 v₂ :=
        hall v₂ (by
          rw [← hlast]
          cases l with
          | nil => exact List.mem_cons_self ..
          | cons a as =>
            exact List.mem_cons_of_mem _ (by
              rw [getLastD_eq_getLast (by simp)]
              exact List.getLast_mem _))
      obtain ⟨hin₂, _⟩ :=
        portalVoxel_spec M r _ _ _ (childFit hfit (unionOct u₂)) (unionChild u₂) hv₂
      have hsame : unionOct u₁ = unionOct u₂ := hoct_disj v₂ _ _ hv₂_in hin₂
      by_cases heq : u₁ = u₂
      · subst heq
        exact ⟨[], 0, 0, rfl, by simp [Cslib.Algorithms.ShortestPaths.walkWeight_nil],
          Nat.zero_le _⟩
      · have hv₂' : portalVoxel M r (childOrigin r ox oy oz (unionOct u₁)).1
            (childOrigin r ox oy oz (unionOct u₁)).2.1 (childOrigin r ox oy oz (unionOct u₁)).2.2
            (childFit hfit (unionOct u₁)) (unionChild u₂) = some v₂ := by
          rw [unionVoxel_eq] at hv₂; rwa [← hsame] at hv₂
        obtain ⟨d, hp, hdread, hdle⟩ :=
          (hchild (unionOct u₁) (unionChild u₁) (unionChild u₂)).2 v₁ v₂ l hv₁ hv₂'
            ⟨hwalk.1, hall⟩ hlast
        refine ⟨[u₂], d, 1, rfl, ?_, hdle⟩
        rw [Cslib.Algorithms.ShortestPaths.walkWeight_cons,
          Cslib.Algorithms.ShortestPaths.walkWeight_nil, mul_one, unionStepMatrix_apply]
        simp only [heq, ite_false, hsame, ite_true]
        rw [← hsame, hdread]; rfl
    · push Not at hall
      have hexit : ∃ (l₁ l₂ : List (Coord3D (2 ^ q))) (y : Coord3D (2 ^ q)),
          l = l₁ ++ y :: l₂ ∧
          (∀ z ∈ v₁ :: l₁, inSubcube r (childOrigin r ox oy oz (unionOct u₁)).1
            (childOrigin r ox oy oz (unionOct u₁)).2.1
            (childOrigin r ox oy oz (unionOct u₁)).2.2 z) ∧
          ¬ inSubcube r (childOrigin r ox oy oz (unionOct u₁)).1
            (childOrigin r ox oy oz (unionOct u₁)).2.1
            (childOrigin r ox oy oz (unionOct u₁)).2.2 y := by
        obtain ⟨z₀, hz₀_mem, hz₀_out⟩ := hall
        have hz₀_in_l : z₀ ∈ l := by
          rcases List.mem_cons.mp hz₀_mem with rfl | hmem
          · exact absurd hin₁ hz₀_out
          · exact hmem
        have hfind : ∀ (xs : List (Coord3D (2 ^ q))),
            (∃ z ∈ xs, ¬ inSubcube r (childOrigin r ox oy oz (unionOct u₁)).1
              (childOrigin r ox oy oz (unionOct u₁)).2.1
              (childOrigin r ox oy oz (unionOct u₁)).2.2 z) →
            ∃ l₁ y l₂, xs = l₁ ++ y :: l₂ ∧
              (∀ z ∈ l₁, inSubcube r (childOrigin r ox oy oz (unionOct u₁)).1
                (childOrigin r ox oy oz (unionOct u₁)).2.1
                (childOrigin r ox oy oz (unionOct u₁)).2.2 z) ∧
              ¬ inSubcube r (childOrigin r ox oy oz (unionOct u₁)).1
                (childOrigin r ox oy oz (unionOct u₁)).2.1
                (childOrigin r ox oy oz (unionOct u₁)).2.2 y := by
          intro xs
          induction xs with
          | nil => rintro ⟨_, h, _⟩; simp at h
          | cons a as ihas =>
            intro hex
            by_cases ha : inSubcube r (childOrigin r ox oy oz (unionOct u₁)).1
                (childOrigin r ox oy oz (unionOct u₁)).2.1
                (childOrigin r ox oy oz (unionOct u₁)).2.2 a
            · obtain ⟨z, hz, hnout⟩ := hex
              have hz_as : z ∈ as := by
                rcases List.mem_cons.mp hz with rfl | hmem
                · exact absurd ha hnout
                · exact hmem
              obtain ⟨l₁, y, l₂, rfl, hin_l₁, hy_out⟩ := ihas ⟨z, hz_as, hnout⟩
              exact ⟨a :: l₁, y, l₂, rfl, fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact ha
                · exact hin_l₁ w hw', hy_out⟩
            · exact ⟨[], a, as, rfl, (fun _ h => nomatch h), ha⟩
        obtain ⟨l₁, y, l₂, rfl, hin_l₁, hy_out⟩ := hfind l ⟨z₀, hz₀_in_l, hz₀_out⟩
        exact ⟨l₁, l₂, y, rfl, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hin₁
          · exact hin_l₁ z hz', hy_out⟩
      obtain ⟨l₁, l₂, y, rfl, hin_l₁, hy_out⟩ := hexit
      obtain ⟨hval₁, hval_yl₂⟩ := hwalk.1.split
      let x := l₁.getLastD v₁
      have hx_in : inSubcube r (childOrigin r ox oy oz (unionOct u₁)).1
          (childOrigin r ox oy oz (unionOct u₁)).2.1
          (childOrigin r ox oy oz (unionOct u₁)).2.2 x :=
        hin_l₁ x (by
          cases l₁ with
          | nil => exact List.mem_cons_self ..
          | cons a as =>
            exact List.mem_cons_of_mem _ (by
              dsimp only [x]
              rw [getLastD_eq_getLast (by simp)]
              exact List.getLast_mem _))
      have hxy_dist : dist3D x y = 1 := hval_yl₂.2.1
      have hx_white : M.isWhite x = true := hval_yl₂.1
      have hy_white : M.isWhite y = true :=
        M.isWhite_of_mem_validWalk hval_yl₂.2.2 (List.mem_cons_self ..)
      have hy_parent : inSubcube (r + 1) ox oy oz y := hwalk.2 y (by simp)
      obtain ⟨octY, hy_inY⟩ := hoctOf y hy_parent
      have hoct_ne : unionOct u₁ ≠ octY := fun h => hy_out (h ▸ hy_inY)
      have hx_notY : ¬ inSubcube r (childOrigin r ox oy oz octY).1
          (childOrigin r ox oy oz octY).2.1 (childOrigin r ox oy oz octY).2.2 x :=
        fun hxY => hoct_ne (hoct_disj x _ _ hx_in hxY)
      have hx_bdr := boundary_of_step_out hx_in hy_out hxy_dist
      have hy_bdr := boundary_of_step_out hy_inY hx_notY (by rw [dist3D_comm]; exact hxy_dist)
      obtain ⟨px, hpx_lt, hpx⟩ := exists_facePortal_of_boundary M r _ _ _
        (childFit hfit (unionOct u₁)) hx_in hx_white hx_bdr
      obtain ⟨py, hpy_lt, hpy⟩ := exists_facePortal_of_boundary M r _ _ _
        (childFit hfit octY) hy_inY hy_white hy_bdr
      let ux : UnionPortal r := mkUnionPortal r (unionOct u₁) px
      let uy : UnionPortal r := mkUnionPortal r octY py
      have hux_vox : unionVoxel M r ox oy oz hfit ux = some x := by
        rw [unionVoxel_eq]; dsimp only [ux]
        simp only [unionOct_mkUnionPortal, unionChild_mkUnionPortal]; exact hpx
      have huy_vox : unionVoxel M r ox oy oz hfit uy = some y := by
        rw [unionVoxel_eq]; dsimp only [uy]
        simp only [unionOct_mkUnionPortal, unionChild_mkUnionPortal]; exact hpy
      have hstep1 : ∃ (w1 : List (UnionPortal r)) (d₁ hp₁ : ℕ),
          w1.getLastD u₁ = ux ∧
          Cslib.Algorithms.ShortestPaths.walkWeight
            (unionStepMatrix M r ox oy oz hfit Dchild) u₁ w1 = mkMazeWeight d₁ hp₁ ∧
          d₁ ≤ l₁.length := by
        by_cases heq1 : u₁ = ux
        · exact ⟨[], 0, 0, by rw [List.getLastD_nil, heq1],
            by simp [Cslib.Algorithms.ShortestPaths.walkWeight_nil], Nat.zero_le _⟩
        · obtain ⟨d₁, hp₁, hd₁_read, hd₁_le⟩ :=
            (hchild (unionOct u₁) (unionChild u₁) px).2 v₁ x l₁ hv₁ hpx ⟨hval₁, hin_l₁⟩ rfl
          refine ⟨[ux], d₁, 1, rfl, ?_, hd₁_le⟩
          rw [Cslib.Algorithms.ShortestPaths.walkWeight_cons,
            Cslib.Algorithms.ShortestPaths.walkWeight_nil, mul_one, unionStepMatrix_apply]
          have hsame1 : unionOct u₁ = unionOct ux := by simp [ux]
          simp only [heq1, ite_false, hsame1, ite_true]
          rw [← hsame1]
          have hch : unionChild ux = px := unionChild_mkUnionPortal r (unionOct u₁) px
          rw [hch, hd₁_read]
      obtain ⟨w1, d₁, hp₁, hw1_last, hw1_wt, hd₁_le⟩ := hstep1
      have hux_uy_ne : ux ≠ uy := fun h => by
        have := congrArg unionOct h
        simp only [ux, uy, unionOct_mkUnionPortal] at this
        exact hoct_ne this
      have hux_uy_wt : unionStepMatrix M r ox oy oz hfit Dchild ux uy = mkMazeWeight 1 1 := by
        have hstat : staticUnionAdj r ux uy = true :=
          (staticUnionAdj_spec M r ox oy oz hfit hux_vox huy_vox
            (by simpa [ux] using hpx_lt) (by simpa [uy] using hpy_lt)
            (by simp [ux, uy, hoct_ne])).mpr hxy_dist
        rw [unionStepMatrix_apply]
        have hoct_ux_uy : unionOct ux ≠ unionOct uy := by simp [ux, uy, hoct_ne]
        simp only [hux_uy_ne, ite_false, hoct_ux_uy, hstat, hux_vox, huy_vox,
          Option.isSome_some, Bool.and_self, ite_true]
      have hl₂_len : l₂.length ≤ m := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have hl₂_last : l₂.getLastD y = v₂ := by rw [← hlast, getLastD_append_cons]
      have hl₂_walk : SubcubeWalk M (r + 1) ox oy oz y l₂ :=
        ⟨hval_yl₂.2.2, fun z hz => hwalk.2 z (by
          simp only [List.mem_cons, List.mem_append] at hz ⊢
          rcases hz with rfl | hz'
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr hz')))⟩
      obtain ⟨w3, d₃, hp₃, hw3_last, hw3_read, hd₃_le⟩ :=
        ih uy u₂ y v₂ l₂ hl₂_len huy_vox hv₂ hl₂_walk hl₂_last
      have hw3_wt : Cslib.Algorithms.ShortestPaths.walkWeight
          (unionStepMatrix M r ox oy oz hfit Dchild) uy w3 = mkMazeWeight d₃ hp₃ :=
        (readMazeWeight_eq_some_iff _ d₃ hp₃).mp hw3_read
      refine ⟨w1 ++ uy :: w3, d₁ + 1 + d₃, hp₁ + 1 + hp₃, ?_, ?_, ?_⟩
      · rw [getLastD_append_cons]; exact hw3_last
      · rw [walkWeight_append, hw1_wt, hw1_last,
          Cslib.Algorithms.ShortestPaths.walkWeight_cons, hux_uy_wt, hw3_wt,
          mkMazeWeight_mul, mkMazeWeight_mul, readMazeWeight_mk]
        simp [Nat.add_assoc]
      · simp only [List.length_append, List.length_cons]; omega

/-- Inductive APSP exactness step: given `IsExactSubcubeDist` on all 8 children, the tropical
matrix power `DU = (withOneDiag W) ^ (2 ^ algASquareRounds (unionCount r))` satisfies
`IsShortestDistances W DU`, bounds all finite portal-hop counts strictly below `unionCount r`,
and projects via `projectUnionDistActive` to an exact `IsExactSubcubeDist` matrix at level `r+1`. -/
theorem isExactSubcubeDist_step {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (Dchild : Coord3D 2 → Matrix (Portal r) (Portal r) MazeWeight)
    (hchild : ∀ oct, IsExactSubcubeDist M r (childOrigin r ox oy oz oct).1
      (childOrigin r ox oy oz oct).2.1 (childOrigin r ox oy oz oct).2.2
      (childFit hfit oct) (Dchild oct)) :
    let W := unionStepMatrix M r ox oy oz hfit Dchild
    let DU := Cslib.Algorithms.ShortestPaths.withOneDiag W ^
      (2 ^ algASquareRounds (unionCount r))
    Cslib.Algorithms.ShortestPaths.IsShortestDistances W DU ∧
    (∀ u₁ u₂ d hp, readMazeWeight (DU u₁ u₂) = some (d, hp) → hp < unionCount r) ∧
    IsExactSubcubeDist M (r + 1) ox oy oz hfit
      (projectUnionDistActive r (fun u => (unionVoxel M r ox oy oz hfit u).isSome) DU) := by
  intro W DU
  have hnoNeg : Cslib.Algorithms.ShortestPaths.NoNegCycle W := noNegCycle_mazeWeight W
  have hcard : Fintype.card (UnionPortal r) - 1 ≤ 2 ^ algASquareRounds (unionCount r) := by
    rw [Fintype.card_fin]
    exact le_trans (Nat.sub_le _ 1) (le_two_pow_algASquareRounds (unionCount r))
  have hSD : Cslib.Algorithms.ShortestPaths.IsShortestDistances W DU :=
    Cslib.Algorithms.ShortestPaths.isShortestDistances_withOneDiag_pow hnoNeg hcard
  have hhp_lt : ∀ u₁ u₂ d hp, readMazeWeight (DU u₁ u₂) = some (d, hp) → hp < unionCount r := by
    intro u₁ u₂ d hp hread
    have hDU_eq := (readMazeWeight_eq_some_iff (DU u₁ u₂) d hp).mp hread
    have hpow_eq : DU = (1 + W) ^ (2 ^ algASquareRounds (unionCount r)) := by
      dsimp only [DU]
      rw [Cslib.Algorithms.ShortestPaths.one_add_eq_withOneDiag hnoNeg]
    rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow W
        (2 ^ algASquareRounds (unionCount r)) u₁ u₂ with h0 | ⟨wl, _, hlast, hwt⟩
    · rw [← hpow_eq, hDU_eq] at h0
      have := congrArg readMazeWeight h0; simp at this
    · rw [← hpow_eq, hDU_eq] at hwt
      obtain ⟨wl', hnd, hlast', hle⟩ :=
        Cslib.Algorithms.ShortestPaths.exists_nodup_walk hnoNeg u₁ wl
      have hge : DU u₁ u₂ ≤ Cslib.Algorithms.ShortestPaths.walkWeight W u₁ wl' :=
        (hSD u₁ u₂).1 ⟨wl', hlast'.trans hlast, rfl⟩
      have hwt' : Cslib.Algorithms.ShortestPaths.walkWeight W u₁ wl' = mkMazeWeight d hp :=
        le_antisymm (hwt ▸ hle) (hDU_eq ▸ hge)
      obtain ⟨hhp_le, _⟩ := unionWalk_sound M r ox oy oz hfit Dchild hchild wl' u₁ d hp hwt'
      have hcard_nd : (u₁ :: wl').length ≤ unionCount r := by
        simpa using hnd.length_le_card
      simp only [List.length_cons] at hcard_nd
      omega
  refine ⟨hSD, hhp_lt, ?_⟩
  intro p₁ p₂
  have hproj := projectUnionDistActive_eq M r ox oy oz hfit DU p₁ p₂
  have hspec₁ := parentCandPortals_spec M r ox oy oz hfit p₁
  have hspec₂ := parentCandPortals_spec M r ox oy oz hfit p₂
  constructor
  · intro d hp hread
    cases hpv₁ : portalVoxel M (r + 1) ox oy oz hfit p₁ with
    | none =>
      rw [hproj.2 (Or.inl hpv₁), readMazeWeight_zero] at hread
      simp at hread
    | some v₁ =>
      cases hpv₂ : portalVoxel M (r + 1) ox oy oz hfit p₂ with
      | none =>
        rw [hproj.2 (Or.inr hpv₂), readMazeWeight_zero] at hread
        simp at hread
      | some v₂ =>
        obtain ⟨u₁, ⟨hu₁_mem, hu₁_vox⟩, _⟩ := hspec₁.2 v₁ hpv₁
        obtain ⟨u₂, ⟨hu₂_mem, hu₂_vox⟩, _⟩ := hspec₂.2 v₂ hpv₂
        rw [hproj.1 v₁ v₂ u₁ u₂ hpv₁ hpv₂ hu₁_mem hu₁_vox hu₂_mem hu₂_vox] at hread
        cases hdu : readMazeWeight (DU u₁ u₂) with
        | none => simp [hdu] at hread
        | some dhp =>
          rw [hdu, readMazeWeight_mk] at hread
          injection hread with hpair
          have hd : dhp.1 = d := congrArg Prod.fst hpair
          have hDU_eq := (readMazeWeight_eq_some_iff (DU u₁ u₂) dhp.1 dhp.2).mp hdu
          have hpow_eq : DU = (1 + W) ^ (2 ^ algASquareRounds (unionCount r)) := by
            dsimp only [DU]
            rw [Cslib.Algorithms.ShortestPaths.one_add_eq_withOneDiag hnoNeg]
          rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow W
              (2 ^ algASquareRounds (unionCount r)) u₁ u₂ with h0 | ⟨wl, _, hlast, hwt⟩
          · rw [← hpow_eq, hDU_eq] at h0
            have := congrArg readMazeWeight h0; simp at this
          · rw [← hpow_eq, hDU_eq] at hwt
            obtain ⟨_, hsound⟩ :=
              unionWalk_sound M r ox oy oz hfit Dchild hchild wl u₁ dhp.1 dhp.2 hwt
            rcases hsound with ⟨hlast', hd0, _⟩ | ⟨w₁, w₂, l, hw₁, hw₂, hwalk, hlast_l, hlen_l, _⟩
            · have hueq : u₁ = u₂ := hlast'.symm.trans hlast
              subst hueq
              have hveq : v₁ = v₂ := Option.some.inj (hu₁_vox.symm.trans hu₂_vox)
              subst hveq
              obtain ⟨hin₁, hwh₁⟩ := portalVoxel_spec M (r + 1) ox oy oz hfit p₁ hpv₁
              exact ⟨v₁, v₁, [], rfl, rfl,
                ⟨hwh₁, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hin₁⟩,
                rfl, by simp [← hd, hd0]⟩
            · rw [hlast] at hw₂
              have hveq₁ : v₁ = w₁ := Option.some.inj (hu₁_vox.symm.trans hw₁)
              have hveq₂ : v₂ = w₂ := Option.some.inj (hu₂_vox.symm.trans hw₂)
              subst hveq₁; subst hveq₂
              exact ⟨v₁, v₂, l, rfl, rfl, hwalk, hlast_l, hlen_l.trans hd⟩
  · intro v₁ v₂ l hpv₁ hpv₂ hwalk hlast
    obtain ⟨u₁, ⟨hu₁_mem, hu₁_vox⟩, _⟩ := hspec₁.2 v₁ hpv₁
    obtain ⟨u₂, ⟨hu₂_mem, hu₂_vox⟩, _⟩ := hspec₂.2 v₂ hpv₂
    obtain ⟨wl, d₀, hp₀, hwl_last, hwl_read, hd₀_le⟩ :=
      unionStepMatrix_complete M r ox oy oz hfit Dchild hchild l.length u₁ u₂ v₁ v₂ l
        le_rfl hu₁_vox hu₂_vox hwalk hlast
    have hwl_wt := (readMazeWeight_eq_some_iff _ d₀ hp₀).mp hwl_read
    have hle : DU u₁ u₂ ≤ mkMazeWeight d₀ hp₀ := hwl_wt ▸ (hSD u₁ u₂).1 ⟨wl, hwl_last, rfl⟩
    obtain ⟨d', hp', hDU_eq, hd'_le⟩ := le_mkMazeWeight hle
    have hdu_read : readMazeWeight (DU u₁ u₂) = some (d', hp') :=
      (readMazeWeight_eq_some_iff _ d' hp').mpr hDU_eq
    rw [hproj.1 v₁ v₂ u₁ u₂ hpv₁ hpv₂ hu₁_mem hu₁_vox hu₂_mem hu₂_vox, hdu_read, readMazeWeight_mk]
    refine ⟨d', 0, rfl, ?_⟩
    rcases hd'_le with hlt | ⟨heq, _⟩ <;> omega

/-! ### Canonical Bottom-Up Dyadic Distance Matrices -/

/-- Canonical bottom-up level-`r` portal distance matrix computed by Phase 1 of Theorem 5. -/
noncomputable def dyadicPortalDist {q : ℕ} (M : Maze3D (2 ^ q)) :
    (r ox oy oz : ℕ) →
    (ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q) →
    Matrix (Portal r) (Portal r) MazeWeight
  | 0, ox, oy, oz, hfit => basePortalDist M ox oy oz hfit
  | r + 1, ox, oy, oz, hfit =>
    let Dchild : Coord3D 2 → Matrix (Portal r) (Portal r) MazeWeight := fun oct =>
      let o := childOrigin r ox oy oz oct
      dyadicPortalDist M r o.1 o.2.1 o.2.2 (childFit hfit oct)
    let W := unionStepMatrix M r ox oy oz hfit Dchild
    let DU := Cslib.Algorithms.ShortestPaths.withOneDiag W ^
      (2 ^ algASquareRounds (unionCount r))
    projectUnionDistActive r (fun u => (unionVoxel M r ox oy oz hfit u).isSome) DU

/-- Canonical 1-hop union step matrix at level `r + 1`. -/
noncomputable def dyadicUnionStep {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q) :
    Matrix (UnionPortal r) (UnionPortal r) MazeWeight :=
  unionStepMatrix M r ox oy oz hfit fun oct =>
    let o := childOrigin r ox oy oz oct
    dyadicPortalDist M r o.1 o.2.1 o.2.2 (childFit hfit oct)

/-- Canonical all-pairs shortest-distance matrix `DU` on `UnionPortal r` at level `r + 1`. -/
noncomputable def dyadicUnionDist {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q) :
    Matrix (UnionPortal r) (UnionPortal r) MazeWeight :=
  Cslib.Algorithms.ShortestPaths.withOneDiag (dyadicUnionStep M r ox oy oz hfit) ^
    (2 ^ algASquareRounds (unionCount r))

/-- Base-case equation for `dyadicPortalDist`. -/
theorem dyadicPortalDist_zero {q : ℕ} (M : Maze3D (2 ^ q)) (ox oy oz : ℕ)
    (hfit : ox + 2 ^ 0 ≤ 2 ^ q ∧ oy + 2 ^ 0 ≤ 2 ^ q ∧ oz + 2 ^ 0 ≤ 2 ^ q) :
    dyadicPortalDist M 0 ox oy oz hfit = basePortalDist M ox oy oz hfit := by rfl

/-- Recursive equation for `dyadicPortalDist` in terms of `dyadicUnionDist`. -/
theorem dyadicPortalDist_succ {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q) :
    dyadicPortalDist M (r + 1) ox oy oz hfit =
      projectUnionDistActive r (fun u => (unionVoxel M r ox oy oz hfit u).isSome)
        (dyadicUnionDist M r ox oy oz hfit) := by rfl

/-- Equation lemma for `dyadicUnionStep`. -/
theorem dyadicUnionStep_eq {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q) :
    dyadicUnionStep M r ox oy oz hfit =
      unionStepMatrix M r ox oy oz hfit fun oct =>
        let o := childOrigin r ox oy oz oct
        dyadicPortalDist M r o.1 o.2.1 o.2.2 (childFit hfit oct) := by rfl

/-- Equation lemma for `dyadicUnionDist`. -/
theorem dyadicUnionDist_eq {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q) :
    dyadicUnionDist M r ox oy oz hfit =
      Cslib.Algorithms.ShortestPaths.withOneDiag (dyadicUnionStep M r ox oy oz hfit) ^
        (2 ^ algASquareRounds (unionCount r)) := by rfl

/-- `dyadicPortalDist` satisfies `IsExactSubcubeDist` at every level `r`. -/
theorem isExactSubcubeDist_dyadicPortalDist {q : ℕ} (M : Maze3D (2 ^ q)) :
    ∀ (r ox oy oz : ℕ)
      (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q),
      IsExactSubcubeDist M r ox oy oz hfit (dyadicPortalDist M r ox oy oz hfit)
  | 0, ox, oy, oz, hfit => isExactSubcubeDist_base M ox oy oz hfit
  | r + 1, ox, oy, oz, hfit =>
    (isExactSubcubeDist_step M r ox oy oz hfit _
      (fun oct => isExactSubcubeDist_dyadicPortalDist M r _ _ _ (childFit hfit oct))).2.2

/-- Exactness and portal-hop bound for `dyadicUnionDist`. -/
theorem dyadicUnionDist_spec {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q) :
    Cslib.Algorithms.ShortestPaths.IsShortestDistances
      (dyadicUnionStep M r ox oy oz hfit) (dyadicUnionDist M r ox oy oz hfit) ∧
    (∀ u₁ u₂ d hp,
      readMazeWeight (dyadicUnionDist M r ox oy oz hfit u₁ u₂) = some (d, hp) →
      hp < unionCount r) := by
  have h := isExactSubcubeDist_step M r ox oy oz hfit
    (fun oct => dyadicPortalDist M r (childOrigin r ox oy oz oct).1
      (childOrigin r ox oy oz oct).2.1 (childOrigin r ox oy oz oct).2.2 (childFit hfit oct))
    (fun oct => isExactSubcubeDist_dyadicPortalDist M r _ _ _ (childFit hfit oct))
  exact ⟨h.1, h.2.1⟩

end Papers.arxiv_2412_14441
