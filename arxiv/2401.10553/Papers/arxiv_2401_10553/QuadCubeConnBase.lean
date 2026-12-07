module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Malbos, Tanguy Massacrier, Georg
   Struth, "Single-set cubical categories and their formalisation with a proof assistant
   (extended version)", arXiv:2401.10553 (v3), https://arxiv.org/abs/2401.10553. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10553.ClassicalCubicalConn

/-!
# Four-Point Cubical Base Countermodel (`quadCubeConnBase`)

This module constructs a classical cubical $(\omega, 0)$-category with non-associative connections
`quadCubeConnBase : ClassCubOmegaConnCatBase.{0}` over the four-vertex alphabet `Fin 4` and
coefficients in `Bool` (under `xor`).

Adjoining two interior elements `1, 2 : Fin 4` with `mergePt true 1 2 = 1` and
`mergePt true 2 2 = 0` yields a model satisfying all $31$ axioms of `ClassCubOmegaConnCatBase`
(and `IsOmegaPCat 0`) while violating 3-connection associativity
(`ClassCubOmegaConnCat.conn_conn_eq'`). Transferring through `fsgBaseObj` exhibits a single-set
cubical category satisfying every axiom of `SSS:DefCubSingleSetWithConn` in `arXiv:2401.10553v3`
whose image under `fcgBaseObj` fails `conn_conn_eq'` (Erratum 1 in `ErrataWitnesses.lean` and
`README.md#formalization-notes`).

## Main declarations

- `QuadCubeCell`: `(Fin n → Fin 4) → Bool` $n$-cells.
- `quadCubeConnBase`: `ClassCubOmegaConnCatBase.{0}` on `QuadCubeCell`.
- `quadCubeConnBase_isOmegaZero`: `quadCubeConnBase.IsOmegaPCat 0`.
- `quadCubeConnBase_not_conn_assoc`: refutation of `conn_conn_eq'` on `quadCubeConnBase`.

## Source correspondence

Supports Erratum 1 for `\label{SSS:DefCubSingleSetWithConn}`, and
`\label{T:EquivSinSetClassConnInv}` in
`formal_arXiv_ExtendedVersion_V1.tex` (`arXiv:2401.10553v3`).

## Formalization Notes

See `ErrataWitnesses.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_10553

/-- Cell type of the four-vertex `Bool` cubical countermodel: `n`-cells are maps
`(Fin n → Fin 4) → Bool`. -/
abbrev QuadCubeCell (n : ℕ) : Type := (Fin n → Fin 4) → Bool

private def bnd (α : Bool) : Fin 4 := if α then 3 else 0

private def mergePt (α : Bool) (p q : Fin 4) : Fin 4 :=
  if α then
    cond (p.1 == 0 || q.1 == 0) 0
      (cond (p.1 == 3) q (cond (q.1 == 3) p (cond (p.1 == q.1) 0 p)))
  else
    cond (p.1 == 3 || q.1 == 3) 3
      (cond (p.1 == 0) q (cond (q.1 == 0) p (cond (p.1 == q.1) 0 q)))

private def cval (f g : Fin 4 → Bool) (x : Fin 4) : Bool :=
  match x.1 with
  | 0 => f 0
  | 3 => g 3
  | _ => xor (xor (f x) (g x)) (f 3)

private def mk4 (a0 a1 a2 a3 : Bool) : Fin 4 → Bool
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3

private def insertPt {n : ℕ} (i : ℕ) (_hi : i < n + 1) (c : Fin 4)
    (v : Fin n → Fin 4) (k : Fin (n + 1)) : Fin 4 :=
  if _h1 : k.1 < i then v ⟨k.1, by omega⟩
  else if _h2 : k.1 = i then c
  else v ⟨k.1 - 1, by omega⟩

private def removePt {n : ℕ} (i : ℕ) (v : Fin (n + 1) → Fin 4) (k : Fin n) : Fin 4 :=
  if _h : k.1 < i then v ⟨k.1, by omega⟩ else v ⟨k.1 + 1, by omega⟩

private def replacePt {n : ℕ} (i : Fin n) (c : Fin 4)
    (v : Fin n → Fin 4) (k : Fin n) : Fin 4 :=
  if k = i then c else v k

private def replacePair {n : ℕ} (i : ℕ) (_hi : i + 1 < n + 2) (c : Fin 4)
    (v : Fin (n + 2) → Fin 4) (k : Fin (n + 1)) : Fin 4 :=
  if _hk : k.1 < i then v ⟨k.1, by omega⟩
  else if _hk2 : k.1 = i then c
  else v ⟨k.1 + 1, by omega⟩

private def mergePtVec {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool)
    (v : Fin (n + 2) → Fin 4) : Fin (n + 1) → Fin 4 :=
  replacePair i hi (mergePt α (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) v

private lemma ext_pt_fin {n : ℕ} (v : Fin n → Fin 4) {a b : ℕ} {ha : a < n} {hb : b < n}
    (h : a = b) : v ⟨a, ha⟩ = v ⟨b, hb⟩ :=
  congrArg v (Fin.ext h)

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (x : Fin 4) : P x := by
  rcases x with ⟨_ | _ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

private lemma mk4_eq (f : Fin 4 → Bool) : mk4 (f 0) (f 1) (f 2) (f 3) = f :=
  funext (fin4_cases rfl rfl rfl rfl)

private lemma mergePt_bnd_left (α : Bool) (q : Fin 4) : mergePt α (bnd α) q = q := by
  revert α q; decide

private lemma mergePt_bnd_right (α : Bool) (p : Fin 4) : mergePt α p (bnd α) = p := by
  revert α p; decide

private lemma mergePt_opp_bnd_left (α : Bool) (q : Fin 4) :
    mergePt α (bnd (!α)) q = bnd (!α) := by
  revert α q; decide

private lemma mergePt_opp_bnd_right (α : Bool) (p : Fin 4) :
    mergePt α p (bnd (!α)) = bnd (!α) := by
  revert α p; decide

private lemma xor_cval_assoc (a b c d e : Bool) :
    xor (xor a (xor (xor c e) d)) b = xor (xor (xor (xor a c) b) e) d := by
  revert a b c d e; decide

private lemma xor_3x3 (a b c d e f g h k : Bool) :
    xor (xor (xor (xor a b) c) (xor (xor d e) f)) (xor (xor g h) k) =
      xor (xor (xor (xor a d) g) (xor (xor b e) h)) (xor (xor c f) k) := by
  revert a b c d e f g h k; decide

private lemma cval_zero (f g : Fin 4 → Bool) : cval f g 0 = f 0 := rfl

private lemma cval_three (f g : Fin 4 → Bool) : cval f g 3 = g 3 := rfl

private lemma cval_assoc (f g h : Fin 4 → Bool) (x : Fin 4) :
    cval f (cval g h) x = cval (cval f g) h x := by
  induction x using fin4_cases <;> simp only [cval]
  · rfl
  · convert xor_cval_assoc (f 1) (f 3) (g 1) (g 3) (h 1)
  · convert xor_cval_assoc (f 2) (f 3) (g 2) (g 3) (h 2)
  · rfl

private lemma cval_id_right (f : Fin 4 → Bool) (x : Fin 4) :
    cval f (fun _ ↦ f 3) x = f x := by
  induction x using fin4_cases <;> dsimp [cval]
  · rfl
  · simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rfl

private lemma cval_id_left (f : Fin 4 → Bool) (x : Fin 4) :
    cval (fun _ ↦ f 0) f x = f x := by
  induction x using fin4_cases <;> dsimp [cval]
  · rfl
  · cases f 0 <;> cases f 1 <;> rfl
  · cases f 0 <;> cases f 2 <;> rfl
  · rfl

private lemma cval_inv_right (f : Fin 4 → Bool) (x : Fin 4) :
    cval f (fun y ↦ xor (xor (f 0) (f 3)) (f y)) x = f 0 := by
  induction x using fin4_cases <;> dsimp [cval]
  · rfl
  · cases f 0 <;> cases f 1 <;> cases f 3 <;> rfl
  · cases f 0 <;> cases f 2 <;> cases f 3 <;> rfl
  · cases f 0 <;> cases f 3 <;> rfl

private lemma cval_inv_left (f : Fin 4 → Bool) (x : Fin 4) :
    cval (fun y ↦ xor (xor (f 0) (f 3)) (f y)) f x = f 3 := by
  induction x using fin4_cases <;> dsimp [cval]
  · cases f 0 <;> cases f 3 <;> rfl
  · cases f 0 <;> cases f 1 <;> cases f 3 <;> rfl
  · cases f 0 <;> cases f 2 <;> cases f 3 <;> rfl
  · rfl

private lemma quad_zigzag_self_bool (a0 a1 a2 a3 : Bool) (p q : Fin 4) :
    cval (fun x ↦ mk4 a0 a1 a2 a3 (mergePt true x q))
      (fun x ↦ mk4 a0 a1 a2 a3 (mergePt false x q)) p = mk4 a0 a1 a2 a3 p := by
  revert a0 a1 a2 a3 p q; decide

private lemma quad_zigzag_self_eval (f : Fin 4 → Bool) (p q : Fin 4) :
    cval (fun x ↦ f (mergePt true x q)) (fun x ↦ f (mergePt false x q)) p = f p := by
  simpa only [mk4_eq] using quad_zigzag_self_bool (f 0) (f 1) (f 2) (f 3) p q

private lemma quad_zigzag_succ_bool (a0 a1 a2 a3 : Bool) (p q : Fin 4) :
    cval (fun y ↦ mk4 a0 a1 a2 a3 (mergePt true p y))
      (fun y ↦ mk4 a0 a1 a2 a3 (mergePt false p y)) q = mk4 a0 a1 a2 a3 q := by
  revert a0 a1 a2 a3 p q; decide

private lemma quad_zigzag_succ_eval (f : Fin 4 → Bool) (p q : Fin 4) :
    cval (fun y ↦ f (mergePt true p y)) (fun y ↦ f (mergePt false p y)) q = f q := by
  simpa only [mk4_eq] using quad_zigzag_succ_bool (f 0) (f 1) (f 2) (f 3) p q

private lemma quad_interchange_eval (ga gb gc gd : Fin 4 → Fin 4 → Bool) (p q : Fin 4) :
    cval (fun y ↦ cval (fun x ↦ ga x y) (fun x ↦ gb x y) p)
      (fun y ↦ cval (fun x ↦ gc x y) (fun x ↦ gd x y) p) q =
    cval (fun x ↦ cval (ga x) (gc x) q) (fun x ↦ cval (gb x) (gd x) q) p := by
  induction p using fin4_cases <;> induction q using fin4_cases <;> dsimp [cval] <;>
    first | rfl | exact xor_3x3 _ _ _ _ _ _ _ _ _

private lemma quad_corner_false_eval_bool (a0 a1 a2 a3 b1 b2 b3 : Bool) (p q : Fin 4) :
    cval (mk4 a0 a1 a2 a3) (mk4 a3 b1 b2 b3) (mergePt false p q) =
    cval (fun y ↦ cval (fun x ↦ mk4 a0 a1 a2 a3 (mergePt false x y)) (mk4 a3 b1 b2 b3) p)
      (fun y ↦ cval (fun _ ↦ mk4 a3 b1 b2 b3 y)
        (fun x ↦ mk4 a3 b1 b2 b3 (mergePt false x y)) p) q := by
  revert a0 a1 a2 a3 b1 b2 b3 p q; decide

private lemma quad_corner_false_eval (ga gb : Fin 4 → Bool) (hab : ga 3 = gb 0) (p q : Fin 4) :
    cval ga gb (mergePt false p q) =
    cval (fun y ↦ cval (fun x ↦ ga (mergePt false x y)) gb p)
      (fun y ↦ cval (fun _ ↦ gb y) (fun x ↦ gb (mergePt false x y)) p) q := by
  have hb : mk4 (ga 3) (gb 1) (gb 2) (gb 3) = gb := by rw [hab]; exact mk4_eq gb
  simpa only [mk4_eq, hb] using
    quad_corner_false_eval_bool (ga 0) (ga 1) (ga 2) (ga 3) (gb 1) (gb 2) (gb 3) p q

private lemma quad_corner_true_eval_bool (a0 a1 a2 a3 b1 b2 b3 : Bool) (p q : Fin 4) :
    cval (mk4 a0 a1 a2 a3) (mk4 a3 b1 b2 b3) (mergePt true p q) =
    cval (fun y ↦ cval (fun x ↦ mk4 a0 a1 a2 a3 (mergePt true x y))
        (fun _ ↦ mk4 a0 a1 a2 a3 y) p)
      (fun y ↦ cval (mk4 a0 a1 a2 a3) (fun x ↦ mk4 a3 b1 b2 b3 (mergePt true x y)) p) q := by
  revert a0 a1 a2 a3 b1 b2 b3 p q; decide

private lemma quad_corner_true_eval (ga gb : Fin 4 → Bool) (hab : ga 3 = gb 0) (p q : Fin 4) :
    cval ga gb (mergePt true p q) =
    cval (fun y ↦ cval (fun x ↦ ga (mergePt true x y)) (fun _ ↦ ga y) p)
      (fun y ↦ cval ga (fun x ↦ gb (mergePt true x y)) p) q := by
  have hb : mk4 (ga 3) (gb 1) (gb 2) (gb 3) = gb := by rw [hab]; exact mk4_eq gb
  simpa only [mk4_eq, hb] using
    quad_corner_true_eval_bool (ga 0) (ga 1) (ga 2) (ga 3) (gb 1) (gb 2) (gb 3) p q

private lemma insertPt_apply_eq {n : ℕ} (i : ℕ) (hi : i < n + 1) (c : Fin 4)
    (v : Fin n → Fin 4) : insertPt i hi c v ⟨i, hi⟩ = c := by
  simp only [insertPt, Nat.lt_irrefl, ↓reduceDIte]

private lemma insertPt_apply_lt {n : ℕ} {i j : ℕ} (hi : i < n + 1) (hji : j < i) (c : Fin 4)
    (v : Fin n → Fin 4) : insertPt i hi c v ⟨j, by omega⟩ = v ⟨j, by omega⟩ := by
  simp only [insertPt, hji, ↓reduceDIte]

private lemma insertPt_apply_gt {n : ℕ} {i j : ℕ} (hi : i < n + 1) (hj : j < n + 1)
    (hij : i < j) (c : Fin 4) (v : Fin n → Fin 4) :
    insertPt i hi c v ⟨j, hj⟩ = v ⟨j - 1, by omega⟩ := by
  have h1 : ¬ (j < i) := by omega
  have h2 : ¬ (j = i) := by omega
  simp only [insertPt, h1, h2, ↓reduceDIte]

private lemma insertPt_insertPt {n : ℕ} (i j : ℕ) (hi : i < n + 1) (hj : j < n + 2)
    (hij : i < j) (c d : Fin 4) (v : Fin n → Fin 4) :
    insertPt j hj d (insertPt i hi c v) =
      insertPt i (by omega) c (insertPt (j - 1) (by omega) d v) := by
  funext k; have hk := k.isLt; simp only [insertPt]; split_ifs <;> first | rfl | omega

private lemma insertPt_removePt_lt {n : ℕ} (i j : ℕ) (hi : i < n + 2) (_hj : j < n + 2)
    (hij : i < j) (c : Fin 4) (v : Fin (n + 1) → Fin 4) :
    removePt j (insertPt i hi c v) = insertPt i (by omega) c (removePt (j - 1) v) := by
  funext k; have hk := k.isLt; simp only [insertPt, removePt]
  split_ifs <;> first | rfl | omega | exact ext_pt_fin v (by omega)

private lemma insertPt_removePt_eq {n : ℕ} (i : ℕ) (hi : i < n + 1) (c : Fin 4)
    (v : Fin n → Fin 4) : removePt i (insertPt i hi c v) = v := by
  funext k; have hk := k.isLt; simp only [insertPt, removePt]
  split_ifs <;> first | omega | exact ext_pt_fin v (by omega)

private lemma insertPt_removePt_gt {n : ℕ} (i j : ℕ) (hi : i < n + 2) (_hj : j < n + 1)
    (hji : j < i) (c : Fin 4) (v : Fin (n + 1) → Fin 4) :
    removePt j (insertPt i hi c v) = insertPt (i - 1) (by omega) c (removePt j v) := by
  funext k; have hk := k.isLt; simp only [insertPt, removePt]
  split_ifs <;> first | rfl | omega | exact ext_pt_fin v (by omega)

private lemma removePt_removePt {n : ℕ} (i j : ℕ) (hij : i ≤ j) (v : Fin (n + 2) → Fin 4) :
    removePt j (removePt i v) = removePt i (removePt (j + 1) v) := by
  funext k; have hk := k.isLt; simp only [removePt]
  split_ifs <;> omega

private lemma removePt_insertPt_replace {n : ℕ} (i : ℕ) (hi : i < n + 1) (c : Fin 4)
    (v : Fin (n + 1) → Fin 4) :
    insertPt i hi c (removePt i v) = replacePt ⟨i, hi⟩ c v := by
  funext k; have hk := k.isLt; simp only [insertPt, removePt, replacePt]
  by_cases h1 : k.1 < i
  · have hne : k ≠ ⟨i, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [h1, hne, ↓reduceDIte, ↓reduceIte]
  · by_cases h2 : k.1 = i
    · have hk_eq : k = ⟨i, hi⟩ := Fin.ext h2
      simp only [Nat.lt_irrefl, hk_eq, ↓reduceDIte, ↓reduceIte]
    · have hne : k ≠ ⟨i, hi⟩ := fun h ↦ h2 (by rw [h])
      have h3 : ¬ (k.1 - 1 < i) := by omega
      simp only [h1, h2, h3, hne, ↓reduceDIte, ↓reduceIte]
      exact ext_pt_fin v (by omega)

private lemma insertPt_replacePt_eq {n : ℕ} (i : Fin (n + 1)) (c d : Fin 4)
    (v : Fin n → Fin 4) :
    replacePt i c (insertPt i.1 i.2 d v) = insertPt i.1 i.2 c v := by
  funext k; simp only [replacePt, insertPt]
  by_cases hk : k = i
  · subst hk; simp
  · have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
    by_cases h1 : k.1 < i.1 <;> simp [hk, hne, h1]

private lemma insertPt_replacePt_lt {n : ℕ} {i j : ℕ} (hi : i < n + 2) (hj : j < n + 2)
    (hij : i < j) (α c : Fin 4) (v : Fin (n + 1) → Fin 4) :
    replacePt ⟨j, hj⟩ c (insertPt i hi α v) =
      insertPt i hi α (replacePt ⟨j - 1, by omega⟩ c v) := by
  funext k; have hk := k.isLt; simp only [replacePt, insertPt]
  by_cases hk1 : k.1 < i
  · have hne1 : k ≠ ⟨j, hj⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨k.1, by omega⟩ : Fin (n + 1)) ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [hk1, hne1, hne2]
  · by_cases hk2 : k.1 = i
    · have hne1 : k ≠ ⟨j, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hk2, hne1]
    · have hk3 : k = ⟨j, hj⟩ ↔ (⟨k.1 - 1, by omega⟩ : Fin (n + 1)) = ⟨j - 1, by omega⟩ := by
        simp only [Fin.ext_iff]; omega
      simp [hk1, hk2, hk3]

private lemma insertPt_replacePt_gt {n : ℕ} {i j : ℕ} (hi : i < n + 2) (hj : j < n + 2)
    (hji : j < i) (α c : Fin 4) (v : Fin (n + 1) → Fin 4) :
    replacePt ⟨j, hj⟩ c (insertPt i hi α v) =
      insertPt i hi α (replacePt ⟨j, by omega⟩ c v) := by
  funext k; have hk := k.isLt; simp only [replacePt, insertPt]
  by_cases hk1 : k.1 < i
  · have heq : k = ⟨j, hj⟩ ↔ (⟨k.1, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := by
      simp only [Fin.ext_iff]
    simp [hk1, heq]
  · have hne1 : k ≠ ⟨j, hj⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    by_cases hk2 : k.1 = i
    · simp [hk2, hne1]
    · have hne2 : (⟨k.1 - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨j, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hk1, hk2, hne1, hne2]

private lemma replacePt_replacePt_self {n : ℕ} (i : Fin n) (c d : Fin 4) (v : Fin n → Fin 4) :
    replacePt i c (replacePt i d v) = replacePt i c v := by
  funext k; simp only [replacePt]; split_ifs <;> rfl

private lemma replacePt_replacePt_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c d : Fin 4)
    (v : Fin n → Fin 4) :
    replacePt i c (replacePt j d v) = replacePt j d (replacePt i c v) := by
  funext k; simp only [replacePt]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · exact False.elim (hij (hki.symm.trans hkj))
  · simp [hki, hij]
  · simp [hkj, hij.symm]
  · simp [hki, hkj]

private lemma replacePt_apply_self {n : ℕ} (i : Fin n) (c : Fin 4) (v : Fin n → Fin 4) :
    replacePt i c v i = c := by simp [replacePt]

private lemma replacePt_apply_ne {n : ℕ} {i k : Fin n} (h : k ≠ i) (c : Fin 4)
    (v : Fin n → Fin 4) : replacePt i c v k = v k := by simp [replacePt, h]

private lemma replacePt_eq_self {n : ℕ} (i : Fin n) (v : Fin n → Fin 4) :
    replacePt i (v i) v = v := by
  funext k; simp only [replacePt]; split_ifs with h <;> [rw [h]; rfl]

private lemma replacePair_apply_eq {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (c : Fin 4)
    (v : Fin (n + 2) → Fin 4) : replacePair i hi c v ⟨i, by omega⟩ = c := by
  simp only [replacePair, Nat.lt_irrefl, ↓reduceDIte]

private lemma replacePt_replacePair {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (c d : Fin 4)
    (v : Fin (n + 2) → Fin 4) :
    replacePt ⟨i, by omega⟩ c (replacePair i hi d v) = replacePair i hi c v := by
  funext k; have hk := k.isLt; simp only [replacePt, replacePair]
  by_cases h1 : k.1 < i
  · have hne : k ≠ ⟨i, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [h1, hne]
  · by_cases h2 : k.1 = i
    · have heq : k = ⟨i, by omega⟩ := Fin.ext h2
      simp [heq]
    · have hne : k ≠ ⟨i, by omega⟩ := fun h ↦ h2 (by rw [h])
      simp [h1, h2, hne]

private lemma insertPt_removePt_replacePair {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (c d : Fin 4)
    (v : Fin (n + 2) → Fin 4) :
    insertPt i (by omega) c (removePt i (replacePair i hi d v)) = replacePair i hi c v := by
  have hr := removePt_insertPt_replace i (by omega) c (replacePair i hi d v)
  exact hr.trans (replacePt_replacePair i hi c d v)

private lemma removePt_pred_pair {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (c d : Fin 4)
    (v : Fin (n + 2) → Fin 4) :
    removePt i (replacePt ⟨i, by omega⟩ c (replacePt ⟨i + 1, hi⟩ d v)) =
      replacePair i hi d v := by
  funext k; have hk := k.isLt; simp only [removePt, replacePt, replacePair]
  by_cases h1 : k.1 < i
  · have hne1 : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hne2 : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [h1, hne1, hne2]
  · by_cases h2 : k.1 = i
    · have hne : (⟨i + 1, hi⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      simp [h2, hne]
    · have hne1 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hne2 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [h1, h2, hne1, hne2]

private lemma removePt_succ_pair {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (c d : Fin 4)
    (v : Fin (n + 2) → Fin 4) :
    removePt (i + 1) (replacePt ⟨i, by omega⟩ c (replacePt ⟨i + 1, hi⟩ d v)) =
      replacePair i hi c v := by
  funext k; have hk := k.isLt; simp only [removePt, replacePt, replacePair]
  by_cases h1 : k.1 < i
  · have h1' : k.1 < i + 1 := by omega
    have hne1 : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hne2 : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [h1, h1', hne1, hne2]
  · by_cases h2 : k.1 = i
    · simp [h2]
    · have h3 : ¬ (k.1 < i + 1) := by omega
      have hne1 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hne2 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [h1, h2, h3, hne1, hne2]

private lemma mergePtVec_pair {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool) (c d : Fin 4)
    (v : Fin (n + 2) → Fin 4) :
    mergePtVec i hi α (replacePt ⟨i, by omega⟩ c (replacePt ⟨i + 1, hi⟩ d v)) =
      replacePair i hi (mergePt α c d) v := by
  funext k; have hk := k.isLt; simp only [mergePtVec, replacePair, replacePt]
  by_cases h1 : k.1 < i
  · have hne1 : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hne2 : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [h1, hne1, hne2]
  · by_cases h2 : k.1 = i
    · have hne : (⟨i + 1, hi⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      simp [h2, hne]
    · have hne1 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hne2 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [h1, h2, hne1, hne2]

private lemma insertPt_mergePtVec_lt {n : ℕ} (i j : ℕ) (hi : i < n + 3) (hj : j + 1 < n + 3)
    (hij : i < j) (α : Bool) (c : Fin 4) (v : Fin (n + 2) → Fin 4) :
    mergePtVec j hj α (insertPt i hi c v) =
      insertPt i (by omega) c (mergePtVec (j - 1) (by omega) α v) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  funext k; have hk := k.isLt; simp only [insertPt, mergePtVec, replacePair, Nat.add_sub_cancel]
  split_ifs <;> first | rfl | omega | exact ext_pt_fin v (by omega)

private lemma insertPt_mergePtVec_gt {n : ℕ} (i j : ℕ) (hi : i < n + 3) (hj : j + 1 < n + 3)
    (hji : j + 1 < i) (α : Bool) (c : Fin 4) (v : Fin (n + 2) → Fin 4) :
    mergePtVec j hj α (insertPt i hi c v) =
      insertPt (i - 1) (by omega) c (mergePtVec j (by omega) α v) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  funext k; have hk := k.isLt; simp only [insertPt, mergePtVec, replacePair, Nat.add_sub_cancel]
  split_ifs <;> first | rfl | omega | exact ext_pt_fin v (by omega)

private lemma insertPt_mergePtVec_self {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool)
    (v : Fin (n + 1) → Fin 4) :
    mergePtVec i (by omega) α (insertPt i (by omega) (bnd α) v) = v := by
  funext k; have hk := k.isLt; simp only [insertPt, mergePtVec, replacePair]
  by_cases h1 : k.1 < i
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · have hk1 : ¬ (i + 1 < i) := by omega
      have hk2 : ¬ (i + 1 = i) := by omega
      simp only [h2, Nat.lt_irrefl, hk1, hk2, ↓reduceDIte, mergePt_bnd_left]
      exact ext_pt_fin v (by omega)
    · have hk1 : ¬ (k.1 + 1 < i) := by omega
      have hk2 : ¬ (k.1 + 1 = i) := by omega
      simp only [h1, h2, hk1, hk2, ↓reduceDIte]
      exact ext_pt_fin v (by omega)

private lemma insertPt_mergePtVec_succ {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool)
    (v : Fin (n + 1) → Fin 4) :
    mergePtVec i (by omega) α (insertPt (i + 1) (by omega) (bnd α) v) = v := by
  funext k; have hk := k.isLt; simp only [insertPt, mergePtVec, replacePair]
  by_cases h1 : k.1 < i
  · have hk1 : k.1 < i + 1 := by omega
    simp only [h1, hk1, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · have hk1 : i < i + 1 := by omega
      simp only [h2, hk1, Nat.lt_irrefl, ↓reduceDIte, mergePt_bnd_right]
      exact ext_pt_fin v (by omega)
    · have hk1 : ¬ (k.1 + 1 < i + 1) := by omega
      have hk2 : ¬ (k.1 + 1 = i + 1) := by omega
      simp only [h1, h2, hk1, hk2, ↓reduceDIte]
      exact ext_pt_fin v (by omega)

private lemma insertPt_mergePtVec_opp_self {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool)
    (v : Fin (n + 1) → Fin 4) :
    mergePtVec i (by omega) α (insertPt i (by omega) (bnd (!α)) v) =
      insertPt i hi (bnd (!α)) (removePt i v) := by
  funext k; have hk := k.isLt; simp only [insertPt, mergePtVec, replacePair, removePt]
  by_cases h1 : k.1 < i
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · have hk1 : ¬ (i + 1 < i) := by omega
      have hk2 : ¬ (i + 1 = i) := by omega
      simp only [h2, Nat.lt_irrefl, hk1, hk2, ↓reduceDIte, mergePt_opp_bnd_left]
    · have hk1 : ¬ (k.1 + 1 < i) := by omega
      have hk2 : ¬ (k.1 + 1 = i) := by omega
      have hk3 : ¬ (k.1 - 1 < i) := by omega
      simp only [h1, h2, hk1, hk2, hk3, ↓reduceDIte]
      exact ext_pt_fin v (by omega)

private lemma insertPt_mergePtVec_opp_succ {n : ℕ} (i : ℕ) (hi : i < n + 1) (α : Bool)
    (v : Fin (n + 1) → Fin 4) :
    mergePtVec i (by omega) α (insertPt (i + 1) (by omega) (bnd (!α)) v) =
      insertPt i hi (bnd (!α)) (removePt i v) := by
  funext k; have hk := k.isLt; simp only [insertPt, mergePtVec, replacePair, removePt]
  by_cases h1 : k.1 < i
  · have hk1 : k.1 < i + 1 := by omega
    simp only [h1, hk1, ↓reduceDIte]
  · by_cases h2 : k.1 = i
    · have hk1 : i < i + 1 := by omega
      simp only [h2, hk1, Nat.lt_irrefl, ↓reduceDIte, mergePt_opp_bnd_right]
    · have hk1 : ¬ (k.1 + 1 < i + 1) := by omega
      have hk2 : ¬ (k.1 + 1 = i + 1) := by omega
      have hk3 : ¬ (k.1 - 1 < i) := by omega
      simp only [h1, h2, hk1, hk2, hk3, ↓reduceDIte]
      exact ext_pt_fin v (by omega)

private lemma mergePtVec_removeAt_lt {n : ℕ} (i j : ℕ) (hi : i + 1 < n + 3) (_hj : j < n + 2)
    (hij : i < j) (α : Bool) (v : Fin (n + 3) → Fin 4) :
    removePt j (mergePtVec i hi α v) = mergePtVec i (by omega) α (removePt (j + 1) v) := by
  funext k; have hk := k.isLt; simp only [removePt, mergePtVec, replacePair]
  split_ifs <;> first | rfl | omega

private lemma mergePtVec_removeAt_eq {n : ℕ} (i : ℕ) (hi : i + 1 < n + 2) (α : Bool)
    (v : Fin (n + 2) → Fin 4) :
    removePt i (mergePtVec i hi α v) = removePt i (removePt i v) := by
  funext k; have hk := k.isLt; simp only [removePt, mergePtVec, replacePair]
  split_ifs <;> first | rfl | omega

private lemma mergePtVec_removeAt_gt {n : ℕ} (i j : ℕ) (hi : i + 1 < n + 3)
    (hji : j < i) (α : Bool) (v : Fin (n + 3) → Fin 4) :
    removePt j (mergePtVec i hi α v) = mergePtVec (i - 1) (by omega) α (removePt j v) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  funext k; have hk := k.isLt; simp only [removePt, mergePtVec, replacePair, Nat.add_sub_cancel]
  split_ifs <;> first | rfl | omega

private lemma mergePtVec_mergePtVec_lt {n : ℕ} (i j : ℕ) (hi : i + 1 < n + 3) (hj : j + 1 < n + 2)
    (hij : i < j) (α β : Bool) (v : Fin (n + 3) → Fin 4) :
    mergePtVec j hj β (mergePtVec i hi α v) =
      mergePtVec i (by omega) α (mergePtVec (j + 1) (by omega) β v) := by
  funext k; have hk := k.isLt; simp only [mergePtVec, replacePair]
  split_ifs <;> first | rfl | omega

private lemma mergePtVec_replacePt_lt {n : ℕ} (i j : ℕ) (hi : i + 1 < n + 2) (hj : j < n + 2)
    (hij : i + 1 < j) (α : Bool) (c : Fin 4) (v : Fin (n + 2) → Fin 4) :
    mergePtVec i hi α (replacePt ⟨j, hj⟩ c v) =
      replacePt ⟨j - 1, by omega⟩ c (mergePtVec i hi α v) := by
  funext k; have hk := k.isLt; simp only [mergePtVec, replacePair, replacePt]
  by_cases hk1 : k.1 < i
  · have hne1 : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨j, hj⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hne2 : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [hk1, hne1, hne2]
  · by_cases hk2 : k.1 = i
    · have hne1 : (⟨i, by omega⟩ : Fin (n + 2)) ≠ ⟨j, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hne2 : (⟨i + 1, hi⟩ : Fin (n + 2)) ≠ ⟨j, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hne3 : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hk2, hne1, hne2, hne3]
    · have heq : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) = ⟨j, hj⟩ ↔ k = ⟨j - 1, by omega⟩ := by
        simp only [Fin.ext_iff]; omega
      simp [hk1, hk2, heq]

private lemma mergePtVec_replacePt_gt {n : ℕ} (i j : ℕ) (hi : i + 1 < n + 2) (hj : j < n + 2)
    (hji : j < i) (α : Bool) (c : Fin 4) (v : Fin (n + 2) → Fin 4) :
    mergePtVec i hi α (replacePt ⟨j, hj⟩ c v) =
      replacePt ⟨j, by omega⟩ c (mergePtVec i hi α v) := by
  funext k; have hk := k.isLt; simp only [mergePtVec, replacePair, replacePt]
  by_cases hk1 : k.1 < i
  · have heq : (⟨k.1, by omega⟩ : Fin (n + 2)) = ⟨j, hj⟩ ↔ k = ⟨j, by omega⟩ := by
      simp only [Fin.ext_iff]
    simp [hk1, heq]
  · have hne2 : k ≠ ⟨j, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    by_cases hk2 : k.1 = i
    · have hne1 : (⟨i, by omega⟩ : Fin (n + 2)) ≠ ⟨j, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hne3 : (⟨i + 1, hi⟩ : Fin (n + 2)) ≠ ⟨j, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hk2, hne1, hne2, hne3]
    · have hne1 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨j, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hk1, hk2, hne1, hne2]

/-- Face operation on four-vertex `Bool` cubical cells. -/
def quadFace {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool)
    (a : QuadCubeCell (n + 1)) : QuadCubeCell n :=
  fun v ↦ a (insertPt (i - 1) (by omega) (bnd α) v)

/-- Degeneracy operation on four-vertex `Bool` cubical cells. -/
def quadDegen {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i) (_hin : i ≤ n + 1)
    (a : QuadCubeCell n) : QuadCubeCell (n + 1) :=
  fun v ↦ a (removePt (i - 1) v)

/-- Composition operation on four-vertex `Bool` cubical cells. -/
def quadComp {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (a b : QuadCubeCell (n + 1)) : QuadCubeCell (n + 1) :=
  let i0 : Fin (n + 1) := ⟨i - 1, by omega⟩
  fun v ↦ cval (fun c ↦ a (replacePt i0 c v)) (fun c ↦ b (replacePt i0 c v)) (v i0)

/-- Connection operation on four-vertex `Bool` cubical cells. -/
def quadConn {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool)
    (a : QuadCubeCell (n + 1)) : QuadCubeCell (n + 2) :=
  fun v ↦ a (mergePtVec (i - 1) (by omega) α v)

/-- Inverse operation on four-vertex `Bool` cubical cells. -/
def quadInv {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (a : QuadCubeCell (n + 1)) : QuadCubeCell (n + 1) :=
  let i0 : Fin (n + 1) := ⟨i - 1, by omega⟩
  fun v ↦ xor (xor (a (replacePt i0 0 v)) (a (replacePt i0 3 v))) (a v)

private lemma quad_face_comp_false {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (a b : QuadCubeCell (n + 1)) :
    quadFace i hi1 hin false (quadComp i hi1 hin a b) = quadFace i hi1 hin false a := by
  funext v; dsimp [quadFace, quadComp]
  rw [insertPt_apply_eq (i - 1) (by omega) (bnd false) v]
  dsimp [bnd]; rw [cval_zero, insertPt_replacePt_eq]

private lemma quad_face_comp_true {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (a b : QuadCubeCell (n + 1)) :
    quadFace i hi1 hin true (quadComp i hi1 hin a b) = quadFace i hi1 hin true b := by
  funext v; dsimp [quadFace, quadComp]
  rw [insertPt_apply_eq (i - 1) (by omega) (bnd true) v]
  dsimp [bnd]; rw [cval_three, insertPt_replacePt_eq]

private lemma quad_comp_assoc {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (a b c : QuadCubeCell (n + 1)) :
    quadComp i hi1 hin a (quadComp i hi1 hin b c) =
      quadComp i hi1 hin (quadComp i hi1 hin a b) c := by
  funext v; dsimp [quadComp]
  simp only [replacePt_apply_self, replacePt_replacePt_self]
  exact cval_assoc _ _ _ _

private lemma quad_comp_degen_right {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (a : QuadCubeCell (n + 1)) :
    quadComp i hi1 hin a (quadDegen i hi1 hin (quadFace i hi1 hin true a)) = a := by
  funext v; dsimp [quadComp, quadDegen, quadFace]
  simp only [removePt_insertPt_replace (n := n) (i - 1) (by omega), replacePt_replacePt_self]
  dsimp [bnd]
  rw [cval_id_right (fun d ↦ a (replacePt ⟨i - 1, by omega⟩ d v)), replacePt_eq_self]

private lemma quad_degen_comp_left {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (a : QuadCubeCell (n + 1)) :
    quadComp i hi1 hin (quadDegen i hi1 hin (quadFace i hi1 hin false a)) a = a := by
  funext v; dsimp [quadComp, quadDegen, quadFace]
  simp only [removePt_insertPt_replace (n := n) (i - 1) (by omega), replacePt_replacePt_self]
  dsimp [bnd]
  rw [cval_id_left (fun d ↦ a (replacePt ⟨i - 1, by omega⟩ d v)), replacePt_eq_self]

private lemma quad_face_comp_lt {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n + 2)
    (α : Bool) (a b : QuadCubeCell (n + 2)) :
    quadFace i hi1 (by omega) α (quadComp j (by omega) hjn a b) =
      quadComp (j - 1) (by omega) (by omega) (quadFace i hi1 (by omega) α a)
        (quadFace i hi1 (by omega) α b) := by
  funext v; dsimp [quadFace, quadComp]
  rw [insertPt_apply_gt (i := i - 1) (j := j - 1) (by omega) (by omega) (by omega) (bnd α) v]
  have hr : ∀ d, replacePt (⟨j - 1, by omega⟩ : Fin (n + 2)) d
      (insertPt (i - 1) (by omega) (bnd α) v) =
      insertPt (i - 1) (by omega) (bnd α) (replacePt ⟨j - 1 - 1, by omega⟩ d v) :=
    fun d ↦ insertPt_replacePt_lt (by omega) (by omega) (by omega) (bnd α) d v
  simp only [hr]

private lemma quad_face_comp_gt {n i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hin : i ≤ n + 2)
    (α : Bool) (a b : QuadCubeCell (n + 2)) :
    quadFace i (by omega) hin α (quadComp j hj1 (by omega) a b) =
      quadComp j hj1 (by omega) (quadFace i (by omega) hin α a)
        (quadFace i (by omega) hin α b) := by
  funext v; dsimp [quadFace, quadComp]
  rw [insertPt_apply_lt (i := i - 1) (j := j - 1) (by omega) (by omega) (bnd α) v]
  have hr : ∀ d, replacePt (⟨j - 1, by omega⟩ : Fin (n + 2)) d
      (insertPt (i - 1) (by omega) (bnd α) v) =
      insertPt (i - 1) (by omega) (bnd α) (replacePt ⟨j - 1, by omega⟩ d v) :=
    fun d ↦ insertPt_replacePt_gt (by omega) (by omega) (by omega) (bnd α) d v
  simp only [hr]

private lemma quad_interchange {n i j : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (hij : i ≠ j) (a b c d : QuadCubeCell (n + 1)) :
    quadComp j hj1 hjn (quadComp i hi1 hin a b) (quadComp i hi1 hin c d) =
      quadComp i hi1 hin (quadComp j hj1 hjn a c) (quadComp j hj1 hjn b d) := by
  funext v; dsimp [quadComp]
  set i0 : Fin (n + 1) := ⟨i - 1, by omega⟩
  set j0 : Fin (n + 1) := ⟨j - 1, by omega⟩
  have hne : i0 ≠ j0 := fun h ↦ hij (by have := congrArg Fin.val h; simp [i0, j0] at this; omega)
  simp only [replacePt_apply_ne hne, replacePt_apply_ne hne.symm]
  have hcomm (u : QuadCubeCell (n + 1)) (x y : Fin 4) :
      u (replacePt i0 x (replacePt j0 y v)) = u (replacePt j0 y (replacePt i0 x v)) :=
    congrArg u (replacePt_replacePt_comm hne x y v)
  simp only [hcomm]
  exact quad_interchange_eval (fun x y ↦ a (replacePt j0 y (replacePt i0 x v)))
    (fun x y ↦ b (replacePt j0 y (replacePt i0 x v)))
    (fun x y ↦ c (replacePt j0 y (replacePt i0 x v)))
    (fun x y ↦ d (replacePt j0 y (replacePt i0 x v))) (v i0) (v j0)

private lemma quad_degen_comp_le {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n + 1)
    (a b : QuadCubeCell (n + 1)) :
    quadDegen i hi1 (by omega) (quadComp j (by omega) hjn a b) =
      quadComp (j + 1) (by omega) (by omega) (quadDegen i hi1 (by omega) a)
        (quadDegen i hi1 (by omega) b) := by
  funext v; dsimp [quadDegen, quadComp]
  have hr : removePt (i - 1) v ⟨j - 1, by omega⟩ = v ⟨j, by omega⟩ := by
    simp only [removePt, show ¬ (j - 1 < i - 1) by omega, ↓reduceDIte]
    exact ext_pt_fin v (by omega)
  have hrep (d : Fin 4) : replacePt (⟨j - 1, by omega⟩ : Fin (n + 1)) d (removePt (i - 1) v) =
      removePt (i - 1) (replacePt ⟨j, by omega⟩ d v) := by
    funext k; have hk := k.isLt; simp only [removePt, replacePt]
    by_cases hk1 : k.1 < i - 1
    · have h1 : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have h2 : (⟨k.1, by omega⟩ : Fin (n + 2)) ≠ ⟨j, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hk1, h1, h2]
    · have heq : k = ⟨j - 1, by omega⟩ ↔ (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) = ⟨j, by omega⟩ := by
        simp only [Fin.ext_iff]; omega
      simp [hk1, heq]
  simp only [hr, hrep]

private lemma quad_degen_comp_gt {n i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hin : i ≤ n + 2)
    (a b : QuadCubeCell (n + 1)) :
    quadDegen i (by omega) hin (quadComp j hj1 (by omega) a b) =
      quadComp j hj1 (by omega) (quadDegen i (by omega) hin a)
        (quadDegen i (by omega) hin b) := by
  funext v; dsimp [quadDegen, quadComp]
  have hr : removePt (i - 1) v ⟨j - 1, by omega⟩ = v ⟨j - 1, by omega⟩ := by
    simp only [removePt, show j - 1 < i - 1 by omega, ↓reduceDIte]
  have hrep (d : Fin 4) : replacePt (⟨j - 1, by omega⟩ : Fin (n + 1)) d (removePt (i - 1) v) =
      removePt (i - 1) (replacePt ⟨j - 1, by omega⟩ d v) := by
    funext k; have hk := k.isLt; simp only [removePt, replacePt]
    by_cases hk1 : k.1 < i - 1
    · have heq : k = ⟨j - 1, by omega⟩ ↔
          (⟨k.1, by omega⟩ : Fin (n + 2)) = ⟨j - 1, by omega⟩ := by simp only [Fin.ext_iff]
      simp [hk1, heq]
    · have h1 : k ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have h2 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨j - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hk1, h1, h2]
  simp only [hr, hrep]

private lemma quad_conn_comp_lt {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n + 1)
    (α : Bool) (a b : QuadCubeCell (n + 1)) :
    quadConn i hi1 (by omega) α (quadComp j (by omega) hjn a b) =
      quadComp (j + 1) (by omega) (by omega) (quadConn i hi1 (by omega) α a)
        (quadConn i hi1 (by omega) α b) := by
  funext v; dsimp [quadConn, quadComp]
  have hm : mergePtVec (i - 1) (by omega) α v ⟨j - 1, by omega⟩ = v ⟨j, by omega⟩ := by
    have hk1 : ¬ (j - 1 < i - 1) := by omega
    have hk2 : ¬ (j - 1 = i - 1) := by omega
    simp only [mergePtVec, replacePair, hk1, hk2, ↓reduceDIte]
    exact ext_pt_fin v (by omega)
  have hrep (d : Fin 4) : replacePt (⟨j - 1, by omega⟩ : Fin (n + 1)) d
      (mergePtVec (i - 1) (by omega) α v) =
      mergePtVec (i - 1) (by omega) α (replacePt ⟨j, by omega⟩ d v) := by
    have := (mergePtVec_replacePt_lt (i - 1) j (by omega) (by omega) (by omega) α d v).symm
    convert this using 3
  simp only [hm, hrep]

private lemma quad_conn_comp_gt {n i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hin : i ≤ n + 1)
    (α : Bool) (a b : QuadCubeCell (n + 1)) :
    quadConn i (by omega) hin α (quadComp j hj1 (by omega) a b) =
      quadComp j hj1 (by omega) (quadConn i (by omega) hin α a)
        (quadConn i (by omega) hin α b) := by
  funext v; dsimp [quadConn, quadComp]
  have hm : mergePtVec (i - 1) (by omega) α v ⟨j - 1, by omega⟩ = v ⟨j - 1, by omega⟩ := by
    simp only [mergePtVec, replacePair, show j - 1 < i - 1 by omega, ↓reduceDIte]
  have hrep (d : Fin 4) : replacePt (⟨j - 1, by omega⟩ : Fin (n + 1)) d
      (mergePtVec (i - 1) (by omega) α v) =
      mergePtVec (i - 1) (by omega) α (replacePt ⟨j - 1, by omega⟩ d v) :=
    (mergePtVec_replacePt_gt (i - 1) (j - 1) (by omega) (by omega) (by omega) α d v).symm
  simp only [hm, hrep]

private lemma quad_conn_comp_false {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    {a b : QuadCubeCell (n + 1)}
    (hab : quadFace i hi1 hin true a = quadFace i hi1 hin false b) :
    quadConn i hi1 hin false (quadComp i hi1 hin a b) =
      quadComp (i + 1) (by omega) (by omega)
        (quadComp i hi1 (by omega) (quadConn i hi1 hin false a)
          (quadDegen (i + 1) (by omega) (by omega) b))
        (quadComp i hi1 (by omega) (quadDegen i hi1 (by omega) b)
          (quadConn i hi1 hin false b)) := by
  funext v
  have hi_eq : i - 1 + 1 = i := by omega
  have hab_pt : a (replacePair (i - 1) (by omega) 3 v) =
      b (replacePair (i - 1) (by omega) 0 v) := by
    have h0 := congrFun hab (removePt (i - 1) (replacePair (i - 1) (by omega) 0 v))
    dsimp [quadFace, bnd] at h0
    rwa [insertPt_removePt_replacePair (i - 1) (by omega) 3 0 v,
      insertPt_removePt_replacePair (i - 1) (by omega) 0 0 v] at h0
  let i0 : Fin (n + 2) := ⟨i - 1, by omega⟩
  let i1 : Fin (n + 2) := ⟨i, by omega⟩
  have hne : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this; omega
  have hpi : i1 = ⟨i - 1 + 1, by omega⟩ := Fin.ext hi_eq.symm
  have hm (u : QuadCubeCell (n + 1)) (c d : Fin 4) :
      quadConn i hi1 hin false u (replacePt i0 c (replacePt i1 d v)) =
        u (replacePair (i - 1) (by omega) (mergePt false c d) v) := by
    dsimp [quadConn]; rw [hpi, mergePtVec_pair]
  have hd0 (u : QuadCubeCell (n + 1)) (c d : Fin 4) :
      quadDegen i hi1 (by omega) u (replacePt i0 c (replacePt i1 d v)) =
        u (replacePair (i - 1) (by omega) d v) := by
    dsimp [quadDegen]; rw [hpi, removePt_pred_pair]
  have hd1 (u : QuadCubeCell (n + 1)) (c d : Fin 4) :
      quadDegen (i + 1) (by omega) (by omega) u (replacePt i0 c (replacePt i1 d v)) =
        u (replacePair (i - 1) (by omega) c v) := by
    dsimp [quadDegen]
    have hrem : removePt (n := n + 1) i = removePt (i - 1 + 1) :=
      congrArg (removePt (n := n + 1)) hi_eq.symm
    rw [hpi, hrem, removePt_succ_pair]
  have htop : mergePtVec (i - 1) (by omega) false v ⟨i - 1, by omega⟩ =
      mergePt false (v i0) (v i1) := by
    dsimp [mergePtVec]
    rw [replacePair_apply_eq (i - 1) (by omega), hpi]
  have hlhs (c : Fin 4) :
      replacePt ⟨i - 1, by omega⟩ c (mergePtVec (i - 1) (by omega) false v) =
        replacePair (i - 1) (by omega) c v :=
    replacePt_replacePair (i - 1) (by omega) c _ v
  dsimp only [quadConn, quadComp]
  rw [htop]
  simp only [hlhs]
  change cval (fun c ↦ a (replacePair (i - 1) (by omega) c v))
      (fun c ↦ b (replacePair (i - 1) (by omega) c v)) (mergePt false (v i0) (v i1)) =
    cval (fun d ↦ cval (fun c ↦ quadConn i hi1 hin false a (replacePt i0 c (replacePt i1 d v)))
        (fun c ↦ quadDegen (i + 1) (by omega) (by omega) b (replacePt i0 c (replacePt i1 d v)))
        ((replacePt i1 d v) i0))
      (fun d ↦ cval (fun c ↦ quadDegen i hi1 (by omega) b (replacePt i0 c (replacePt i1 d v)))
        (fun c ↦ quadConn i hi1 hin false b (replacePt i0 c (replacePt i1 d v)))
        ((replacePt i1 d v) i0)) (v i1)
  simp only [replacePt_apply_ne hne.symm, hm, hd0, hd1]
  exact quad_corner_false_eval _ _ hab_pt (v i0) (v i1)

private lemma quad_conn_comp_true {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    {a b : QuadCubeCell (n + 1)}
    (hab : quadFace i hi1 hin true a = quadFace i hi1 hin false b) :
    quadConn i hi1 hin true (quadComp i hi1 hin a b) =
      quadComp (i + 1) (by omega) (by omega)
        (quadComp i hi1 (by omega) (quadConn i hi1 hin true a)
          (quadDegen i hi1 (by omega) a))
        (quadComp i hi1 (by omega) (quadDegen (i + 1) (by omega) (by omega) a)
          (quadConn i hi1 hin true b)) := by
  funext v
  have hi_eq : i - 1 + 1 = i := by omega
  have hab_pt : a (replacePair (i - 1) (by omega) 3 v) =
      b (replacePair (i - 1) (by omega) 0 v) := by
    have h0 := congrFun hab (removePt (i - 1) (replacePair (i - 1) (by omega) 0 v))
    dsimp [quadFace, bnd] at h0
    rwa [insertPt_removePt_replacePair (i - 1) (by omega) 3 0 v,
      insertPt_removePt_replacePair (i - 1) (by omega) 0 0 v] at h0
  let i0 : Fin (n + 2) := ⟨i - 1, by omega⟩
  let i1 : Fin (n + 2) := ⟨i, by omega⟩
  have hne : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this; omega
  have hpi : i1 = ⟨i - 1 + 1, by omega⟩ := Fin.ext hi_eq.symm
  have hm (u : QuadCubeCell (n + 1)) (c d : Fin 4) :
      quadConn i hi1 hin true u (replacePt i0 c (replacePt i1 d v)) =
        u (replacePair (i - 1) (by omega) (mergePt true c d) v) := by
    dsimp [quadConn]; rw [hpi, mergePtVec_pair]
  have hd0 (u : QuadCubeCell (n + 1)) (c d : Fin 4) :
      quadDegen i hi1 (by omega) u (replacePt i0 c (replacePt i1 d v)) =
        u (replacePair (i - 1) (by omega) d v) := by
    dsimp [quadDegen]; rw [hpi, removePt_pred_pair]
  have hd1 (u : QuadCubeCell (n + 1)) (c d : Fin 4) :
      quadDegen (i + 1) (by omega) (by omega) u (replacePt i0 c (replacePt i1 d v)) =
        u (replacePair (i - 1) (by omega) c v) := by
    dsimp [quadDegen]
    have hrem : removePt (n := n + 1) i = removePt (i - 1 + 1) :=
      congrArg (removePt (n := n + 1)) hi_eq.symm
    rw [hpi, hrem, removePt_succ_pair]
  have htop : mergePtVec (i - 1) (by omega) true v ⟨i - 1, by omega⟩ =
      mergePt true (v i0) (v i1) := by
    dsimp [mergePtVec]
    rw [replacePair_apply_eq (i - 1) (by omega), hpi]
  have hlhs (c : Fin 4) :
      replacePt ⟨i - 1, by omega⟩ c (mergePtVec (i - 1) (by omega) true v) =
        replacePair (i - 1) (by omega) c v :=
    replacePt_replacePair (i - 1) (by omega) c _ v
  dsimp only [quadConn, quadComp]
  rw [htop]
  simp only [hlhs]
  change cval (fun c ↦ a (replacePair (i - 1) (by omega) c v))
      (fun c ↦ b (replacePair (i - 1) (by omega) c v)) (mergePt true (v i0) (v i1)) =
    cval (fun d ↦ cval (fun c ↦ quadConn i hi1 hin true a (replacePt i0 c (replacePt i1 d v)))
        (fun c ↦ quadDegen i hi1 (by omega) a (replacePt i0 c (replacePt i1 d v)))
        ((replacePt i1 d v) i0))
      (fun d ↦ cval (fun c ↦ quadDegen (i + 1) (by omega) (by omega) a
          (replacePt i0 c (replacePt i1 d v)))
        (fun c ↦ quadConn i hi1 hin true b (replacePt i0 c (replacePt i1 d v)))
        ((replacePt i1 d v) i0)) (v i1)
  simp only [replacePt_apply_ne hne.symm, hm, hd0, hd1]
  exact quad_corner_true_eval _ _ hab_pt (v i0) (v i1)

/-- Four-vertex `Bool` classical cubical base model satisfying all $31$ axioms of
`ClassCubOmegaConnCatBase` while violating 3-connection associativity (`conn_conn_eq'`). -/
@[expose]
def quadCubeConnBase : ClassCubOmegaConnCatBase.{0} where
  Cell := QuadCubeCell
  face := @quadFace
  degen := @quadDegen
  comp i hi1 hin a b _ := quadComp i hi1 hin a b
  face_comp_false' {n i} hi1 hin {a b} _ := by exact quad_face_comp_false hi1 hin a b
  face_comp_true' {n i} hi1 hin {a b} _ := by exact quad_face_comp_true hi1 hin a b
  comp_assoc' {n i} hi1 hin {a b c} _ _ _ _ := by exact quad_comp_assoc hi1 hin a b c
  comp_degen_right' {n i} hi1 hin a _ := by exact quad_comp_degen_right hi1 hin a
  degen_comp_left' {n i} hi1 hin a _ := by exact quad_degen_comp_left hi1 hin a
  face_face' {n i j} hi1 hij hjn α β a := by
    funext v; dsimp [quadFace]
    exact congrArg a (insertPt_insertPt (i - 1) (j - 1) (by omega) (by omega) (by omega)
      (bnd α) (bnd β) v)
  face_comp_lt' {n i j} hi1 hij hjn α {a b} _ _ := by exact quad_face_comp_lt hi1 hij hjn α a b
  face_comp_gt' {n i j} hj1 hji hin α {a b} _ _ := by exact quad_face_comp_gt hj1 hji hin α a b
  interchange' {n i j} hi1 hin hj1 hjn hij {a b c d} _ _ _ _ _ _ := by
    exact quad_interchange hi1 hin hj1 hjn hij a b c d
  face_degen_lt' {n i j} hi1 hij hjn α a := by
    funext v; dsimp [quadFace, quadDegen]
    exact congrArg a (insertPt_removePt_lt (i - 1) (j - 1) (by omega) (by omega) (by omega)
      (bnd α) v)
  face_degen_eq' {n i} hi1 hin α a := by
    funext v; dsimp [quadFace, quadDegen]
    exact congrArg a (insertPt_removePt_eq (i - 1) (by omega) (bnd α) v)
  face_degen_gt' {n i j} hj1 hji hin α a := by
    funext v; dsimp [quadFace, quadDegen]
    exact congrArg a (insertPt_removePt_gt (i - 1) (j - 1) (by omega) (by omega) (by omega)
      (bnd α) v)
  degen_comp_le' {n i j} hi1 hij hjn {a b} _ _ := by exact quad_degen_comp_le hi1 hij hjn a b
  degen_comp_gt' {n i j} hj1 hji hin {a b} _ _ := by exact quad_degen_comp_gt hj1 hji hin a b
  degen_degen' {n i j} hi1 hij hjn a := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    funext v; dsimp [quadDegen]
    exact congrArg a (removePt_removePt (i - 1) j' (by omega) v)
  conn := @quadConn
  face_conn_lt' {n i j} hi1 hij hjn α β a := by
    funext v; dsimp [quadFace, quadConn]
    exact congrArg a (insertPt_mergePtVec_lt (i - 1) (j - 1) (by omega) (by omega) (by omega)
      β (bnd α) v)
  face_conn_self' {n j} hj1 hjn α a := by
    funext v; dsimp [quadFace, quadConn]
    exact congrArg a (insertPt_mergePtVec_self (j - 1) (by omega) α v)
  face_conn_succ' {n j} hj1 hjn α a := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    funext v; dsimp [quadFace, quadConn]
    exact congrArg a (insertPt_mergePtVec_succ j' (by omega) α v)
  face_conn_opp_self' {n j} hj1 hjn α a := by
    funext v; dsimp [quadFace, quadConn, quadDegen]
    exact congrArg a (insertPt_mergePtVec_opp_self (j - 1) (by omega) α v)
  face_conn_opp_succ' {n j} hj1 hjn α a := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    funext v; dsimp [quadFace, quadConn, quadDegen]
    exact congrArg a (insertPt_mergePtVec_opp_succ j' (by omega) α v)
  face_conn_gt' {n i j} hj1 hji hin α β a := by
    funext v; dsimp [quadFace, quadConn]
    exact congrArg a (insertPt_mergePtVec_gt (i - 1) (j - 1) (by omega) (by omega) (by omega)
      β (bnd α) v)
  conn_comp_lt' {n i j} hi1 hij hjn α {a b} _ _ := by exact quad_conn_comp_lt hi1 hij hjn α a b
  conn_comp_false' {n i} hi1 hin {a b} hab _ _ _ := by exact quad_conn_comp_false hi1 hin hab
  conn_comp_true' {n i} hi1 hin {a b} hab _ _ _ := by exact quad_conn_comp_true hi1 hin hab
  conn_comp_gt' {n i j} hj1 hji hin α {a b} _ _ := by exact quad_conn_comp_gt hj1 hji hin α a b
  conn_zigzag_self' {n i} hi1 hin a _ := by
    funext v; dsimp [quadComp, quadConn, quadDegen]
    have hi_eq : i - 1 + 1 = i := by omega
    let i0 : Fin (n + 2) := ⟨i - 1, by omega⟩
    let i1 : Fin (n + 2) := ⟨i, by omega⟩
    have hpi : i1 = ⟨i - 1 + 1, by omega⟩ := Fin.ext hi_eq.symm
    have hrep (α : Bool) (c : Fin 4) :
        mergePtVec (i - 1) (by omega) α (replacePt ⟨i - 1, by omega⟩ c v) =
          replacePair (i - 1) (by omega) (mergePt α c (v i1)) v := by
      have hv := replacePt_eq_self i1 v
      conv_lhs => rw [← hv]
      rw [hpi]; convert mergePtVec_pair (i - 1) (by omega) α c (v i1) v
    have hrem : removePt i v = replacePair (i - 1) (by omega) (v i0) v := by
      have hv2 : replacePt i0 (v i0) (replacePt i1 (v i1) v) = v := by
        rw [replacePt_eq_self i1 v, replacePt_eq_self i0 v]
      have h' := removePt_succ_pair (i - 1) (by omega) (v i0) (v i1) v
      rw [← hpi, hv2] at h'
      exact (congrFun (congrArg removePt hi_eq.symm) v).trans h'
    simp only [hrep, hrem]
    exact quad_zigzag_self_eval (fun c ↦ a (replacePair (i - 1) (by omega) c v)) (v i0) (v i1)
  conn_zigzag_succ' {n i} hi1 hin a _ := by
    funext v; dsimp [quadComp, quadConn, quadDegen]
    have hi_eq : i - 1 + 1 = i := by omega
    let i0 : Fin (n + 2) := ⟨i - 1, by omega⟩
    let i1 : Fin (n + 2) := ⟨i, by omega⟩
    have hpi : i1 = ⟨i - 1 + 1, by omega⟩ := Fin.ext hi_eq.symm
    have hne : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this; omega
    have hrep (α : Bool) (d : Fin 4) :
        mergePtVec (i - 1) (by omega) α (replacePt ⟨i, by omega⟩ d v) =
          replacePair (i - 1) (by omega) (mergePt α (v i0) d) v := by
      have hv := replacePt_eq_self i0 (replacePt i1 d v)
      rw [replacePt_apply_ne hne.symm] at hv
      change mergePtVec (i - 1) (by omega) α (replacePt i1 d v) = _
      rw [← hv, hpi, mergePtVec_pair]
    have hrem : removePt (i - 1) v = replacePair (i - 1) (by omega) (v i1) v := by
      have hv2 : replacePt i0 (v i0) (replacePt i1 (v i1) v) = v := by
        rw [replacePt_eq_self i1 v, replacePt_eq_self i0 v]
      have h' := removePt_pred_pair (i - 1) (by omega) (v i0) (v i1) v
      rw [← hpi, hv2] at h'
      exact h'
    simp only [hrep, hrem]
    exact quad_zigzag_succ_eval (fun d ↦ a (replacePair (i - 1) (by omega) d v)) (v i0) (v i1)
  conn_degen_lt' {n i j} hi1 hij hjn α a := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    funext v; dsimp [quadConn, quadDegen]
    exact congrArg a (mergePtVec_removeAt_lt (i - 1) j' (by omega) (by omega) (by omega) α v)
  conn_degen_eq' {n i} hi1 hin α a := by
    funext v; dsimp [quadConn, quadDegen]
    rw [mergePtVec_removeAt_eq]
  conn_degen_gt' {n i j} hj1 hji hin α a := by
    funext v; dsimp [quadConn, quadDegen]
    rw [mergePtVec_removeAt_gt (i - 1) (j - 1) (by omega) (by omega) α v]
  conn_conn_lt' {n i j} hi1 hij hjn α β a := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    funext v; dsimp [quadConn]
    exact congrArg a (mergePtVec_mergePtVec_lt (i - 1) j' (by omega) (by omega) (by omega) α β v)

/-- Every cell of `quadCubeConnBase` in dimension `n + 1` has a two-sided $R_{n+1, i}$-inverse. -/
lemma quadCubeConnBase_isRiInv {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (a : quadCubeConnBase.Cell (n + 1)) :
    quadCubeConnBase.IsRiInv hi1 hin a := by
  let b : quadCubeConnBase.Cell (n + 1) := quadInv i hi1 hin a
  let i0 : Fin (n + 1) := ⟨i - 1, by omega⟩
  have hab : quadCubeConnBase.face i hi1 hin true a =
      quadCubeConnBase.face i hi1 hin false b := by
    funext w; dsimp [quadCubeConnBase, quadFace, quadInv, bnd, b]
    rw [insertPt_replacePt_eq, insertPt_replacePt_eq]
    cases a (insertPt (i - 1) (by omega) 0 w) <;>
      cases a (insertPt (i - 1) (by omega) 3 w) <;> rfl
  have hba : quadCubeConnBase.face i hi1 hin true b =
      quadCubeConnBase.face i hi1 hin false a := by
    funext w; dsimp [quadCubeConnBase, quadFace, quadInv, bnd, b]
    rw [insertPt_replacePt_eq, insertPt_replacePt_eq]
    cases a (insertPt (i - 1) (by omega) 0 w) <;>
      cases a (insertPt (i - 1) (by omega) 3 w) <;> rfl
  refine ⟨b, hab, hba, ?_, ?_⟩
  · funext v; dsimp [quadCubeConnBase, quadComp, quadDegen, quadFace, quadInv, bnd, b]
    simp only [removePt_insertPt_replace (n := n) (i - 1) (by omega), replacePt_replacePt_self]
    exact cval_inv_right (fun d ↦ a (replacePt i0 d v)) (v i0)
  · funext v; dsimp [quadCubeConnBase, quadComp, quadDegen, quadFace, quadInv, bnd, b]
    simp only [removePt_insertPt_replace (n := n) (i - 1) (by omega), replacePt_replacePt_self]
    exact cval_inv_left (fun d ↦ a (replacePt i0 d v)) (v i0)

/-- `quadCubeConnBase` satisfies the classical $(\omega, 0)$-groupoid condition
`IsOmegaPCat 0`. -/
theorem quadCubeConnBase_isOmegaZero : quadCubeConnBase.IsOmegaPCat 0 :=
  ⟨fun _ a ↦ quadCubeConnBase_isRiInv (le_refl 1) (le_refl 1) a,
    fun _ _ _ hi1 hin a _ ↦ quadCubeConnBase_isRiInv hi1 hin a⟩

/-- `quadCubeConnBase` violates `conn_conn_eq'` at `(n, i, α) = (0, 1, true)`. -/
theorem quadCubeConnBase_not_conn_assoc :
    ∃ (a : quadCubeConnBase.Cell 1),
      quadCubeConnBase.conn 1 (le_refl 1) (by omega) true
        (quadCubeConnBase.conn 1 (le_refl 1) (le_refl 1) true a) ≠
      quadCubeConnBase.conn 2 (by omega) (by omega) true
        (quadCubeConnBase.conn 1 (le_refl 1) (le_refl 1) true a) := by
  let a : quadCubeConnBase.Cell 1 := fun v ↦ v 0 == 1
  refine ⟨a, fun h ↦ ?_⟩
  have hval := congrFun h (fun k : Fin 3 ↦ if k.1 = 0 then (1 : Fin 4) else 2)
  dsimp [quadCubeConnBase, quadConn, mergePtVec, replacePair, mergePt, a] at hval
  revert hval; decide

end Papers.arxiv_2401_10553
