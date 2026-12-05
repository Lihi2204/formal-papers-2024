module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Aberlé, David I. Spivak, "Polynomial
   Universes in Homotopy Type Theory", arXiv:2409.19176, https://arxiv.org/abs/2409.19176, DOI:
   https://doi.org/10.46298/entics.16885. Original paper copyright © C. Aberlé, D. Spivak (2025),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19176.Distributors
public import Papers.arxiv_2409_19176.Rezk
import Mathlib.Data.Fintype.Card

/-!
# List Cartesian-Product Lens and the Distributive-Law No-Go Theorem

This module formalizes the lexicographic Cartesian-product `Π`-type lens `listPi` on the discrete
list polynomial functor `listPoly`, proves that its induced candidate self-distributive law
`putativeDistrLaw listPoly listPi` evaluates on `List (List Y)` as the lexicographic list Cartesian
product `listCartesianProduct`, and establishes the Zwart–Marsden no-go theorem showing that for
every Cartesian lens `π : (listPoly ⇈ listPoly) ⇆ listPoly`, the first distributive-law pentagon
(`IsDistributiveLaw.dl1`) for `putativeDistrLaw listPoly π` over `listMul` admits no
`LensHomotopy` witness, following Aberlé and Spivak, *Polynomial Universes in Homotopy Type Theory*
(`arXiv:2409.19176`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19176.finTupleProd`, `Papers.arxiv_2409_19176.finPiLexEquiv`: head-tail
  tuple product `\prod_{i < j} m(i)` and lexicographic equivalence
  `Fin (finTupleProd j m) ≃ (∀ i : Fin j, Fin (m i))`.
* `Papers.arxiv_2409_19176.listPi`, `Papers.arxiv_2409_19176.isCartesian_listPi`: Cartesian
  `Π`-type lens `(listPoly ⇈ listPoly) ⇆ listPoly`.
* `Papers.arxiv_2409_19176.listCartesianProduct`,
  `Papers.arxiv_2409_19176.listPolyCompEvalEquiv`, `Papers.arxiv_2409_19176.listCartProdEval`:
  lexicographic Cartesian product on `List (List Y)`, composite evaluation equivalence
  `(listPoly ◃ listPoly).eval Y ≃ List (List Y)`, and evaluation theorem identifying
  `(putativeDistrLaw listPoly listPi).toEvalNat Y` with `listCartesianProduct`.
* `Papers.arxiv_2409_19176.isEmpty_dl1_of_cartesian_pi`,
  `Papers.arxiv_2409_19176.isEmpty_dl1_listPi`,
  `Papers.arxiv_2409_19176.no_self_distributiveLaw_listPoly_of_cartesian_pi`: emptiness of the
  first distributive-law pentagon witness for any Cartesian `π : (listPoly ⇈ listPoly) ⇆ listPoly`
  and impossibility of any induced self-distributive law on `(listPoly, listUnit, listMul)`.

## Source correspondence

* Section 1, footnote 1 (`main.tex`, line 204) and Section 5.2, Example 5.1 (`main.tex`,
  lines 994–997) of `arXiv:2409.19176`: `listPi`, `isCartesian_listPi`, `listCartesianProduct`,
  `listPolyCompEvalEquiv`, `listCartProdEval`, `isEmpty_dl1_of_cartesian_pi`,
  `isEmpty_dl1_listPi`, and `no_self_distributiveLaw_listPoly_of_cartesian_pi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19176

open CategoryTheory

/-! ### List Cartesian-Product Lens (`listPi`) and Concrete Evaluation -/

/-- Product `\prod_{i < j} m(i)` of a `Fin j`-indexed tuple of natural numbers, defined by
head-tail recursion so index `0` varies slowest under lexicographic enumeration. -/
@[expose]
def finTupleProd : (j : ℕ) → (Fin j → ℕ) → ℕ
  | 0, _ => 1
  | j + 1, m => m 0 * finTupleProd j (fun i ↦ m i.succ)

/-- Base case `finTupleProd 0 m = 1`. -/
@[simp, grind =]
theorem finTupleProd_zero (m : Fin 0 → ℕ) : finTupleProd 0 m = 1 := by rfl

/-- Recursive step `finTupleProd (j + 1) m = m 0 * finTupleProd j (fun i ↦ m i.succ)`. -/
@[simp, grind =]
theorem finTupleProd_succ (j : ℕ) (m : Fin (j + 1) → ℕ) :
    finTupleProd (j + 1) m = m 0 * finTupleProd j (fun i ↦ m i.succ) := by rfl

/-- Explicit lexicographic equivalence `Fin (finTupleProd j m) ≃ (∀ i : Fin j, Fin (m i))` in
which earlier coordinates vary slowest and later coordinates vary fastest. -/
def finPiLexEquiv :
    (j : ℕ) → (m : Fin j → ℕ) → Fin (finTupleProd j m) ≃ (∀ i : Fin j, Fin (m i))
  | 0, _ =>
    { toFun := fun _ i ↦ i.elim0
      invFun := fun _ ↦ ⟨0, by simp [finTupleProd_zero]⟩
      left_inv := fun k ↦ Fin.ext (by
        have hk := k.isLt
        simp [finTupleProd_zero] at hk
        dsimp only
        omega)
      right_inv := fun f ↦ funext fun i ↦ i.elim0 }
  | j + 1, m =>
    let consEqv : (Fin (m 0) × ∀ i : Fin j, Fin (m i.succ)) ≃ ∀ i : Fin (j + 1), Fin (m i) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl }
    finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin (m 0)))
        (finPiLexEquiv j (fun i ↦ m i.succ))).trans consEqv)

/-- Head coordinate of `finPiLexEquiv (j + 1) m k`. -/
@[simp, grind =]
theorem finPiLexEquiv_succ_zero (j : ℕ) (m : Fin (j + 1) → ℕ)
    (k : Fin (finTupleProd (j + 1) m)) :
    finPiLexEquiv (j + 1) m k 0 = (finProdFinEquiv.symm k).1 := by rfl

/-- Tail coordinates of `finPiLexEquiv (j + 1) m k`. -/
@[simp, grind =]
theorem finPiLexEquiv_succ_succ (j : ℕ) (m : Fin (j + 1) → ℕ)
    (k : Fin (finTupleProd (j + 1) m)) (i : Fin j) :
    finPiLexEquiv (j + 1) m k i.succ =
      finPiLexEquiv j (fun i' ↦ m i'.succ) (finProdFinEquiv.symm k).2 i := by rfl

private theorem listPoly_pos_ext {a b : listPoly.A} (h : a.as = b.as) : a = b := by
  cases a; cases b; cases h; rfl

private theorem listPoly_hom_eq {a b : listPoly.A} (m : a ⟶ b) : a = b :=
  listPoly_pos_ext m.down

private theorem listPoly_end_eq_id {a : listPoly.A} (m : a ⟶ a) : m = 𝟙 a :=
  PLift.ext (Subsingleton.elim _ _)

private theorem compPos_listPoly_eq {x y : CompPos listPoly listPoly} (u : x ⟶ y) :
    x = y := by
  rcases x with ⟨ax, sx⟩
  rcases y with ⟨ay, sy⟩
  cases listPoly_hom_eq u.fst
  refine CompPos.ext rfl (heq_of_eq (funext fun (i : listPoly.B.obj ax) ↦ ?_))
  have hu : u.fst = 𝟙 ax := listPoly_end_eq_id u.fst
  have hi : listPoly.B.map u.fst i = i := by rw [hu, listPoly.B.map_id, types_id_apply]
  exact (listPoly_hom_eq (u.snd i)).trans (congrArg sy hi)

private theorem compPos_listPoly_hom_heq_id {x y : CompPos listPoly listPoly} (u : x ⟶ y) :
    HEq u (𝟙 x) := by
  cases compPos_listPoly_eq u
  refine heq_of_eq (CompPosHom.ext_of_fst_heq (listPoly_end_eq_id u.fst) fun i ↦ ?_)
  have hu : u.fst = 𝟙 x.fst := listPoly_end_eq_id u.fst
  have hi : listPoly.B.map u.fst i = i := by rw [hu, listPoly.B.map_id, types_id_apply]
  have haux : ∀ (j : listPoly.B.obj x.fst) (_ : j = i) (m : x.snd i ⟶ x.snd j),
      HEq m ((𝟙 x : x ⟶ x).snd i) := by
    rintro _ rfl m
    exact heq_of_eq (PLift.ext (Subsingleton.elim _ _))
  exact haux (listPoly.B.map u.fst i) hi (u.snd i)

/-- Cartesian `Π`-type lens `(listPoly ⇈ listPoly) ⇆ listPoly` multiplying inner list lengths via
`finTupleProd` and indexing choice functions lexicographically via `finPiLexEquiv`. -/
@[expose]
def listPi : (listPoly ⇈ listPoly) ⇆ listPoly where
  onPos :=
    { obj x := Poly.DiscreteGroupoid0.mk (finTupleProd x.fst.as (fun i ↦ (x.snd i).as))
      map u :=
        ⟨by exact congrArg (fun z : CompPos listPoly listPoly ↦
          finTupleProd z.fst.as (fun i ↦ (z.snd i).as)) (compPos_listPoly_eq u)⟩
      map_id _ := PLift.ext (Subsingleton.elim _ _)
      map_comp _ _ := PLift.ext (Subsingleton.elim _ _) }
  onDir x k := finPiLexEquiv x.fst.as (fun i ↦ (x.snd i).as) k
  onDir_natural {x _} u k := by
    cases compPos_listPoly_eq u
    cases eq_of_heq (compPos_listPoly_hom_heq_id u)
    let p : listPoly.A := Poly.DiscreteGroupoid0.mk (finTupleProd x.fst.as (fun i ↦ (x.snd i).as))
    let m₀ : p ⟶ p := ⟨congrArg (fun z : CompPos listPoly listPoly ↦
      finTupleProd z.fst.as (fun i ↦ (z.snd i).as)) (compPos_listPoly_eq (𝟙 x))⟩
    have hid : m₀ = 𝟙 p := listPoly_end_eq_id m₀
    have hL : (listPoly ⇈ listPoly).B.map (𝟙 x)
        (finPiLexEquiv x.fst.as (fun i ↦ (x.snd i).as) k) =
        finPiLexEquiv x.fst.as (fun i ↦ (x.snd i).as) k :=
      congrArg (fun φ : (listPoly ⇈ listPoly).B.obj x ⟶ (listPoly ⇈ listPoly).B.obj x ↦
        φ (finPiLexEquiv x.fst.as (fun i ↦ (x.snd i).as) k)) ((listPoly ⇈ listPoly).B.map_id x)
    have hR : listPoly.B.map m₀ k = k :=
      congrArg (fun φ : listPoly.B.obj p ⟶ listPoly.B.obj p ↦ φ k)
        ((congrArg listPoly.B.map hid).trans (listPoly.B.map_id p))
    exact hL.trans (congrArg (finPiLexEquiv x.fst.as (fun i ↦ (x.snd i).as)) hR.symm)

/-- Forward position of `listPi`. -/
@[simp, grind =]
theorem listPi_onPos_obj (x : CompPos listPoly listPoly) :
    listPi.onPos.obj x =
      Poly.DiscreteGroupoid0.mk (finTupleProd x.fst.as (fun i ↦ (x.snd i).as)) := by rfl

/-- Backward direction map of `listPi`. -/
@[simp, grind =]
theorem listPi_onDir (x : CompPos listPoly listPoly) (k : listPoly.B.obj (listPi.onPos.obj x)) :
    listPi.onDir x k = finPiLexEquiv x.fst.as (fun i ↦ (x.snd i).as) k := by rfl

/-- `listPi` is a Cartesian lens. -/
theorem isCartesian_listPi : listPi.IsCartesian :=
  fun x ↦ (finPiLexEquiv x.fst.as (fun i ↦ (x.snd i).as)).bijective

/-- Lexicographic Cartesian product of a list of lists, mapping `[]` to `[[]]` and `xs :: xss` to
`xs.flatMap fun x ↦ (listCartesianProduct xss).map (x :: ·)`. -/
def listCartesianProduct.{v} {Y : Type v} : List (List Y) → List (List Y)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x ↦ (listCartesianProduct xss).map (x :: ·)

/-- Base case `listCartesianProduct [] = [[]]`. -/
@[simp, grind =]
theorem listCartesianProduct_nil.{v} (Y : Type v) :
    listCartesianProduct ([] : List (List Y)) = [[]] := by rfl

/-- Cons step for `listCartesianProduct`. -/
@[simp, grind =]
theorem listCartesianProduct_cons.{v} {Y : Type v} (xs : List Y) (xss : List (List Y)) :
    listCartesianProduct (xs :: xss) =
      xs.flatMap fun x ↦ (listCartesianProduct xss).map (x :: ·) := by rfl

/-- Canonical equivalence `(listPoly ◃ listPoly).eval Y ≃ List (List Y)` induced by
`compPolyEvalEquiv` and `listPolyEvalEquivList`. -/
def listPolyCompEvalEquiv.{v} (Y : Type v) : (listPoly ◃ listPoly).eval Y ≃ List (List Y) :=
  let mapEqv : List (listPoly.eval Y) ≃ List (List Y) :=
    { toFun := List.map (listPolyEvalEquivList Y)
      invFun := List.map (listPolyEvalEquivList Y).symm
      left_inv := fun l ↦ by
        induction l with
        | nil => rfl
        | cons a as ih => rw [List.map_cons, List.map_cons, Equiv.symm_apply_apply, ih]
      right_inv := fun l ↦ by
        induction l with
        | nil => rfl
        | cons a as ih => rw [List.map_cons, List.map_cons, Equiv.apply_symm_apply, ih] }
  (compPolyEvalEquiv listPoly listPoly Y).symm.trans
    ((listPolyEvalEquivList (listPoly.eval Y)).trans mapEqv)

/-- Forward evaluation of `listPolyCompEvalEquiv`. -/
@[simp, grind =]
theorem listPolyCompEvalEquiv_apply.{v} (Y : Type v) (z : (listPoly ◃ listPoly).eval Y) :
    listPolyCompEvalEquiv Y z =
      (listPolyEvalEquivList (listPoly.eval Y)
        ((compPolyEvalEquiv listPoly listPoly Y).symm z)).map (listPolyEvalEquivList Y) := by rfl

/-- Inverse evaluation of `listPolyCompEvalEquiv`. -/
@[simp, grind =]
theorem listPolyCompEvalEquiv_symm_apply.{v} (Y : Type v) (xss : List (List Y)) :
    (listPolyCompEvalEquiv Y).symm xss =
      compPolyEvalEquiv listPoly listPoly Y
        ((listPolyEvalEquivList (listPoly.eval Y)).symm
          (xss.map (listPolyEvalEquivList Y).symm)) := by rfl

private theorem ofFn_cast_eq.{v} {Z : Type v} {a b : ℕ} (h : a = b) (f : Fin b → Z) :
    List.ofFn f = List.ofFn (fun k : Fin a ↦ f (Fin.cast h k)) := by
  subst h; rfl

private theorem ofFn_finProdFinEquiv_symm.{v} {Z : Type v} :
    ∀ (M N : ℕ) (g : Fin M → Fin N → Z),
      List.ofFn (fun k : Fin (M * N) ↦
        let p := finProdFinEquiv.symm k
        g p.1 p.2) =
      (List.ofFn fun i : Fin M ↦ List.ofFn (g i)).flatten
  | 0, _, _ => by simp
  | M + 1, N, g => by
    have hmul : N + M * N = (M + 1) * N := by rw [Nat.succ_mul, Nat.add_comm]
    rw [ofFn_cast_eq hmul]
    let a : Fin N → Z := g 0
    let b : Fin (M * N) → Z := fun t ↦
      let p := finProdFinEquiv.symm t
      g p.1.succ p.2
    have happ : (fun k' : Fin (N + M * N) ↦
          let p := finProdFinEquiv.symm (Fin.cast hmul k')
          g p.1 p.2) = Fin.append a b := by
      funext k'
      refine Fin.addCases (fun r ↦ ?_) (fun t ↦ ?_) k'
      · have hcast : Fin.cast hmul (Fin.castAdd (M * N) r) =
            finProdFinEquiv ((0 : Fin (M + 1)), r) :=
          Fin.ext (by simp)
        dsimp only
        rw [hcast, finProdFinEquiv.symm_apply_apply, Fin.append_left]
      · let p := finProdFinEquiv.symm t
        have ht : finProdFinEquiv p = t := finProdFinEquiv.apply_symm_apply t
        have hcast : Fin.cast hmul (Fin.natAdd N t) = finProdFinEquiv (p.1.succ, p.2) := by
          apply Fin.ext
          have hval : t.val = p.2.val + N * p.1.val := by
            rw [← ht]; simp
          have hrhs : (finProdFinEquiv (p.1.succ, p.2)).val = p.2.val + N * (p.1.val + 1) := by
            simp
          simp only [Fin.val_cast, Fin.val_natAdd, hrhs, hval, Nat.mul_add, Nat.mul_one]
          omega
        dsimp only
        rw [hcast, finProdFinEquiv.symm_apply_apply, Fin.append_right]
    rw [happ, List.ofFn_fin_append, List.ofFn_succ, List.flatten_cons]
    exact congrArg (List.ofFn a ++ ·) (ofFn_finProdFinEquiv_symm M N (fun i ↦ g i.succ))

private theorem ofFn_finPiLexEquiv.{v} {Y : Type v} :
    ∀ (j : ℕ) (m : Fin j → ℕ) (δ : (Σ i : Fin j, Fin (m i)) → Y),
      List.ofFn (fun k : Fin (finTupleProd j m) ↦
        List.ofFn (fun i : Fin j ↦ δ ⟨i, finPiLexEquiv j m k i⟩)) =
      listCartesianProduct (List.ofFn fun i : Fin j ↦ List.ofFn fun r : Fin (m i) ↦ δ ⟨i, r⟩)
  | 0, _, _ => by simp
  | j + 1, m, δ => by
    let m' : Fin j → ℕ := fun i ↦ m i.succ
    let δ' : (Σ i : Fin j, Fin (m' i)) → Y := fun p ↦ δ ⟨p.1.succ, p.2⟩
    let g : Fin (m 0) → Fin (finTupleProd j m') → List Y := fun r₀ r' ↦
      δ ⟨0, r₀⟩ :: List.ofFn (fun i : Fin j ↦ δ' ⟨i, finPiLexEquiv j m' r' i⟩)
    have hstep : List.ofFn (fun k : Fin (finTupleProd (j + 1) m) ↦
          List.ofFn (fun i : Fin (j + 1) ↦ δ ⟨i, finPiLexEquiv (j + 1) m k i⟩)) =
        List.ofFn (fun k : Fin (m 0 * finTupleProd j m') ↦
          let p := finProdFinEquiv.symm k
          g p.1 p.2) := by
      refine congrArg List.ofFn (funext fun k ↦ ?_)
      rw [List.ofFn_succ]
      rfl
    rw [hstep, ofFn_finProdFinEquiv_symm (m 0) (finTupleProd j m') g, List.ofFn_succ,
      listCartesianProduct_cons, List.flatMap_def, ← List.ofFn_comp']
    refine congrArg List.flatten (congrArg List.ofFn (funext fun r₀ ↦ ?_))
    dsimp only [Function.comp_def, g]
    rw [← ofFn_finPiLexEquiv j m' δ', List.ofFn_comp']

/-- Concrete list-of-lists evaluation theorem: under `listPolyCompEvalEquiv` (`compPolyEvalEquiv`
and `listPolyEvalEquivList`), `(putativeDistrLaw listPoly listPi).toEvalNat Y` maps every
list-of-lists `xss : List (List Y)` to its lexicographic Cartesian product
`listCartesianProduct xss`. -/
theorem listCartProdEval.{v} (Y : Type v) (xss : List (List Y)) :
    listPolyCompEvalEquiv Y
      ((putativeDistrLaw listPoly listPi).toEvalNat Y
        ((listPolyCompEvalEquiv Y).symm xss)) =
    listCartesianProduct xss := by
  suffices h : ∀ z : (listPoly ◃ listPoly).eval Y,
      listPolyCompEvalEquiv Y ((putativeDistrLaw listPoly listPi).toEvalNat Y z) =
        listCartesianProduct (listPolyCompEvalEquiv Y z) by
    have h1 := h ((listPolyCompEvalEquiv Y).symm xss)
    rwa [(listPolyCompEvalEquiv Y).apply_symm_apply] at h1
  rintro ⟨⟨⟨j⟩, rows⟩, δ⟩
  let x : CompPos listPoly listPoly := ⟨Poly.DiscreteGroupoid0.mk j, rows⟩
  have hL : listPolyCompEvalEquiv Y ((putativeDistrLaw listPoly listPi).toEvalNat Y ⟨x, δ⟩) =
      List.ofFn (fun k : Fin (finTupleProd j (fun i ↦ (rows i).as)) ↦
        List.ofFn (fun i : Fin j ↦ δ ⟨i, finPiLexEquiv j (fun i' ↦ (rows i').as) k i⟩)) :=
    (listPolyCompEvalEquiv_apply Y
      ((putativeDistrLaw listPoly listPi).toEvalNat Y ⟨x, δ⟩)).trans
      (List.ofFn_comp' _ (listPolyEvalEquivList Y)).symm
  have hR : listPolyCompEvalEquiv Y ⟨x, δ⟩ =
      List.ofFn (fun i : Fin j ↦ List.ofFn (fun r : Fin (rows i).as ↦ δ ⟨i, r⟩)) :=
    (listPolyCompEvalEquiv_apply Y ⟨x, δ⟩).trans
      (List.ofFn_comp' _ (listPolyEvalEquivList Y)).symm
  exact hL.trans ((ofFn_finPiLexEquiv j (fun i ↦ (rows i).as) δ).trans (congrArg _ hR.symm))

/-! ### Zwart–Marsden Distributive-Law No-Go Theorem for `listPoly` -/

section ListNoGoHelpers

private theorem fin_card_eq_of_bijective {N : ℕ} {α : Type*} {f : Fin N → α}
    (hf : Function.Bijective f) {K : ℕ} (e : Fin K ≃ α) : N = K := by
  have eqv : Fin N ≃ Fin K := (Equiv.ofBijective f hf).trans e.symm
  simpa using Fintype.card_congr eqv

private theorem listExp_onDir_eq_of_eq (π : (listPoly ⇈ listPoly) ⇆ listPoly)
    {y₁ y₂ : CompPos listPoly listPoly} (hy : y₁ = y₂)
    (k₁ : Fin (π.onPos.obj y₁).as) (k₂ : Fin (π.onPos.obj y₂).as) (hk : k₁.val = k₂.val)
    (i₁ : Fin y₁.fst.as) (i₂ : Fin y₂.fst.as) (hi : i₁.val = i₂.val) :
    HEq (π.onDir y₁ k₁ i₁) (π.onDir y₂ k₂ i₂) := by
  subst hy
  have hk' : k₁ = k₂ := Fin.ext hk
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hk'; subst hi'
  rfl

private theorem fin_one_subsingleton {n : ℕ} (hn : n = 1) (a b : Fin n) : a = b := by
  subst hn; exact Subsingleton.elim a b

private theorem sigma_fin_one_ext {α : Type*} {β : α → Type*}
    {p q : Σ a : α, β a} (h1 : p.1 = q.1) (hsub : ∀ x y : β p.1, x = y) : p = q := by
  rcases p with ⟨a₁, b₁⟩
  rcases q with ⟨a₂, b₂⟩
  dsimp at h1
  subst h1
  exact congrArg (Sigma.mk a₁) (hsub b₁ b₂)

private theorem sigmaFinEquivFinTupleSum_symm_fst_val_zero
    {M : ℕ} {m : Fin M → ℕ} (hM : M = 2)
    (hm0 : ∀ r : Fin M, r.val = 0 → m r = 2)
    (q : Fin (finTupleSum M m)) (hq : q.val < 2) :
    ((sigmaFinEquivFinTupleSum M m).symm q).1.val = 0 := by
  subst hM
  have h0 : m 0 = 2 := hm0 0 rfl
  let j : Fin (m 0) := ⟨q.val, by omega⟩
  have hq_eq : q = Fin.castAdd (finTupleSum 1 (fun i ↦ m i.succ)) j := Fin.ext rfl
  rw [hq_eq, sigmaFinEquivFinTupleSum_symm_castAdd]
  rfl

private theorem listPoly_map_eq_cast {a b : listPoly.A} (m : a ⟶ b) (k : Fin a.as) :
    (listPoly.B.map m k : Fin b.as) = Fin.cast m.down k := by
  rcases a with ⟨na⟩
  rcases b with ⟨nb⟩
  rcases m with ⟨hm⟩
  dsimp at hm
  subst hm
  rfl

private theorem dl1_listPoly_pointwise (π : (listPoly ⇈ listPoly) ⇆ listPoly)
    (e : LensHomotopy
      (distrLens (Lens.id listPoly) (Lens.id listPoly)
        (Lens.id (listPoly ◃ listPoly)) listMul
        (distrComp1 (putativeDistrLaw listPoly π) (putativeDistrLaw listPoly π)))
      (distrLens (Lens.id listPoly) (Lens.id listPoly) listMul (Lens.id listPoly)
        (putativeDistrLaw listPoly π)))
    (x : CompPos listPoly (listPoly ◃ listPoly)) :
    ∃ hlen :
        ((((expDistr listPoly listPoly listPoly).comp (compLens π π)).comp listMul).onPos.obj x).as
          =
        ((twExpToDistributorLens (Lens.id listPoly) (Lens.id listPoly)
          listMul (Lens.id listPoly) π).onPos.obj x).as,
      ∀ (k : listPoly.B.obj ((((expDistr listPoly listPoly listPoly).comp (compLens π π)).comp
            listMul).onPos.obj x))
        (i : listPoly.B.obj x.fst),
        (((expDistr listPoly listPoly listPoly).comp (compLens π π)).comp listMul).onDir x k i =
          (twExpToDistributorLens (Lens.id listPoly) (Lens.id listPoly)
            listMul (Lens.id listPoly) π).onDir x (Fin.cast hlen k) i := by
  let L₀ := ((expDistr listPoly listPoly listPoly).comp (compLens π π)).comp listMul
  let R₀ := twExpToDistributorLens (Lens.id listPoly) (Lens.id listPoly)
    listMul (Lens.id listPoly) π
  have hL : distrLens (Lens.id listPoly) (Lens.id listPoly)
        (Lens.id (listPoly ◃ listPoly)) listMul
        (distrComp1 (putativeDistrLaw listPoly π) (putativeDistrLaw listPoly π)) =
      twExpToDistributor L₀ := putativeDistrLaw_dl1_lhs_eq listMul π
  have hR : distrLens (Lens.id listPoly) (Lens.id listPoly) listMul (Lens.id listPoly)
        (putativeDistrLaw listPoly π) =
      twExpToDistributor R₀ :=
    distrLens_twExpToDistributor (Lens.id listPoly) (Lens.id listPoly)
      listMul (Lens.id listPoly) π
  let e' : LensHomotopy (twExpToDistributor L₀) (twExpToDistributor R₀) :=
    (LensHomotopy.ofEq hL.symm).trans (e.trans (LensHomotopy.ofEq hR))
  let m := e'.onPosHom.app x
  have hlen : (L₀.onPos.obj x).as = (R₀.onPos.obj x).as := m.fst.down
  refine ⟨hlen, fun k i ↦ ?_⟩
  have hdir := e'.onDir_eq x ⟨k, i⟩
  have h2 : HEq (L₀.onDir x k i)
      (R₀.onDir x (listPoly.B.map m.fst k) (listPoly.B.map (m.snd k) i)) :=
    (Sigma.mk.inj hdir).2
  have hsnd : m.snd k = 𝟙 x.fst := listPoly_end_eq_id (m.snd k)
  have hi : listPoly.B.map (m.snd k) i = i :=
    congrArg (fun φ : listPoly.B.obj x.fst ⟶ listPoly.B.obj x.fst ↦ φ i)
      ((congrArg listPoly.B.map hsnd).trans (listPoly.B.map_id x.fst))
  have hcast : (listPoly.B.map m.fst k : Fin (R₀.onPos.obj x).as) = Fin.cast hlen k :=
    listPoly_map_eq_cast m.fst k
  have haux : ∀ (i' : listPoly.B.obj x.fst) (_ : i' = i)
      (k' : listPoly.B.obj (R₀.onPos.obj x)) (_ : k' = Fin.cast hlen k),
      HEq (L₀.onDir x k i) (R₀.onDir x k' i') →
      L₀.onDir x k i = R₀.onDir x (Fin.cast hlen k) i := by
    rintro _ rfl _ rfl h
    exact eq_of_heq h
  exact haux _ hi _ hcast h2

end ListNoGoHelpers

/-- General Zwart–Marsden obstruction for `listPoly`: for every Cartesian `Π`-type lens
`π : (listPoly ⇈ listPoly) ⇆ listPoly`, the first distributive-law pentagon
(`IsDistributiveLaw.dl1`) for `putativeDistrLaw listPoly π` over `listMul` admits no
`LensHomotopy` witness. -/
theorem isEmpty_dl1_of_cartesian_pi (π : (listPoly ⇈ listPoly) ⇆ listPoly)
    (hπ : π.IsCartesian) :
    IsEmpty (LensHomotopy
      (distrLens (Lens.id listPoly) (Lens.id listPoly)
        (Lens.id (listPoly ◃ listPoly)) listMul
        (distrComp1 (putativeDistrLaw listPoly π) (putativeDistrLaw listPoly π)))
      (distrLens (Lens.id listPoly) (Lens.id listPoly) listMul (Lens.id listPoly)
        (putativeDistrLaw listPoly π))) := by
  refine ⟨fun e ↦ ?_⟩
  let i₀ : Fin 2 := 0
  let i₁ : Fin 2 := 1
  let x₂₂ : CompPos listPoly listPoly := ⟨⟨2⟩, fun _ : Fin 2 ↦ ⟨2⟩⟩
  have hN : (π.onPos.obj x₂₂).as = 4 :=
    fin_card_eq_of_bijective (hπ x₂₂) (finPiLexEquiv 2 (fun _ ↦ 2))
  let F : Fin (π.onPos.obj x₂₂).as → (Fin 2 → Fin 2) := π.onDir x₂₂
  let k₀ : Fin (π.onPos.obj x₂₂).as := ⟨0, by omega⟩
  let k₁ : Fin (π.onPos.obj x₂₂).as := ⟨1, by omega⟩
  let c₁₁ : CompPos listPoly listPoly := ⟨⟨2⟩, fun _ : Fin 2 ↦ ⟨1⟩⟩
  let c₁₂ : CompPos listPoly listPoly := ⟨⟨1⟩, fun _ : Fin 1 ↦ ⟨2⟩⟩
  let L₀ := ((expDistr listPoly listPoly listPoly).comp (compLens π π)).comp listMul
  let R₀ := twExpToDistributorLens (Lens.id listPoly) (Lens.id listPoly)
    listMul (Lens.id listPoly) π
  let T := twExpLens listPoly listPoly (Lens.id listPoly) (Lens.id listPoly)
    (Lens.id listPoly) (Lens.id listPoly) listMul (LensHomotopy.refl (Lens.id listPoly))
  have hR₀_onDir : ∀ (x : CompPos listPoly (listPoly ◃ listPoly))
      (k : listPoly.B.obj (R₀.onPos.obj x)) (i : listPoly.B.obj x.fst),
      R₀.onDir x k i = listMul.onDir (x.snd i) (π.onDir (T.onPos.obj x) k i) := by
    have h_congr : ∀ {L₁ L₂ : (listPoly ⇈ (listPoly ◃ listPoly)) ⇆ listPoly} (_ : L₁ = L₂)
        (x : CompPos listPoly (listPoly ◃ listPoly))
        (k₁ : listPoly.B.obj (L₁.onPos.obj x)) (k₂ : listPoly.B.obj (L₂.onPos.obj x)),
        HEq k₁ k₂ → L₁.onDir x k₁ = L₂.onDir x k₂ := by
      rintro L₁ _ rfl _ k₁ k₂ hk
      cases eq_of_heq hk
      rfl
    intro x k i
    have h1 : R₀.onDir x k i = (T.comp π).onDir x k i :=
      congrFun (h_congr (twExpToDistributorLens_def (Lens.id listPoly) (Lens.id listPoly)
        listMul (Lens.id listPoly) π) x k k HEq.rfl) i
    exact h1.trans (twExpLens_id_refl_onDir listPoly listPoly (Lens.id listPoly) listMul x
      (π.onDir (T.onPos.obj x) k) i)
  -- Evaluate at `x_A` to force `(F k₀) 0 = (F k₁) 0`
  let x_A : CompPos listPoly (listPoly ◃ listPoly) :=
    ⟨⟨2⟩, Fin.cases c₁₁ (fun _ ↦ c₁₂)⟩
  obtain ⟨hlenA, hptA⟩ := dl1_listPoly_pointwise π e x_A
  let y_A : CompPos listPoly listPoly := T.onPos.obj x_A
  have hy_A : y_A = x₂₂ := by
    refine CompPos.ext rfl (heq_of_eq (funext fun i ↦ ?_))
    cases i using Fin.cases with
    | zero => rfl
    | succ i' => cases i' using Fin.cases with | zero => rfl | succ i'' => exact i''.elim0
  have hn_RA : (R₀.onPos.obj x_A).as = (π.onPos.obj x₂₂).as :=
    congrArg (fun y ↦ (π.onPos.obj y).as) hy_A
  have hLA : (L₀.onPos.obj x_A).as = 4 := hlenA.trans (hn_RA.trans hN)
  let z₁A : CompPos listPoly listPoly := ⟨⟨2⟩, fun i ↦ (x_A.snd i).fst⟩
  have hz₁A : (π.onPos.obj z₁A).as = 2 :=
    fin_card_eq_of_bijective (hπ z₁A) (finPiLexEquiv 2 (fun i ↦ (z₁A.snd i).as))
  let r₁A₀ : Fin (π.onPos.obj z₁A).as := ⟨0, by omega⟩
  let z₂A₀ : CompPos listPoly listPoly :=
    ⟨⟨2⟩, fun i ↦ (x_A.snd i).snd (π.onDir z₁A r₁A₀ i)⟩
  have hz₂A₀ : (π.onPos.obj z₂A₀).as = 2 :=
    fin_card_eq_of_bijective (hπ z₂A₀) (finPiLexEquiv 2 (fun i ↦ (z₂A₀.snd i).as))
  let idxA₀ : Fin (L₀.onPos.obj x_A).as := ⟨0, by omega⟩
  let idxA₁ : Fin (L₀.onPos.obj x_A).as := ⟨1, by omega⟩
  have hfst_eq_A : ∀ (idx : Fin (L₀.onPos.obj x_A).as), idx.val < 2 →
      (listMul.onDir
        ((compLens π π).onPos.obj ((expDistr listPoly listPoly listPoly).onPos.obj x_A))
        idx).1 = r₁A₀ := by
    intro idx hlt
    refine Fin.ext (sigmaFinEquivFinTupleSum_symm_fst_val_zero hz₁A (fun r hr ↦ ?_) idx hlt)
    have hr_eq : r = r₁A₀ := Fin.ext hr
    rw [hr_eq]
    exact hz₂A₀
  have hL_A_eq : L₀.onDir x_A idxA₀ i₀ = L₀.onDir x_A idxA₁ i₀ := by
    have h0 := hfst_eq_A idxA₀ (by change 0 < 2; omega)
    have h1 := hfst_eq_A idxA₁ (by change 1 < 2; omega)
    have hf : (L₀.onDir x_A idxA₀ i₀).1 = (L₀.onDir x_A idxA₁ i₀).1 :=
      congrArg (fun r ↦ π.onDir z₁A r i₀) (h0.trans h1.symm)
    exact sigma_fin_one_ext hf (fin_one_subsingleton rfl)
  have hR_A0 : R₀.onDir x_A (Fin.cast hlenA idxA₀) i₀ = listMul.onDir c₁₁ (F k₀ i₀) := by
    rw [hR₀_onDir x_A (Fin.cast hlenA idxA₀) i₀]
    change listMul.onDir c₁₁ (π.onDir y_A (Fin.cast hlenA idxA₀) i₀) =
      listMul.onDir c₁₁ (F k₀ i₀)
    exact congrArg (listMul.onDir c₁₁)
      (eq_of_heq (listExp_onDir_eq_of_eq π hy_A (Fin.cast hlenA idxA₀) k₀ rfl i₀ i₀ rfl))
  have hR_A1 : R₀.onDir x_A (Fin.cast hlenA idxA₁) i₀ = listMul.onDir c₁₁ (F k₁ i₀) := by
    rw [hR₀_onDir x_A (Fin.cast hlenA idxA₁) i₀]
    change listMul.onDir c₁₁ (π.onDir y_A (Fin.cast hlenA idxA₁) i₀) =
      listMul.onDir c₁₁ (F k₁ i₀)
    exact congrArg (listMul.onDir c₁₁)
      (eq_of_heq (listExp_onDir_eq_of_eq π hy_A (Fin.cast hlenA idxA₁) k₁ rfl i₀ i₀ rfl))
  have hF0 : F k₀ i₀ = F k₁ i₀ :=
    (isCartesian_listMul c₁₁).injective
      (hR_A0.symm.trans ((hptA idxA₀ i₀).symm.trans (hL_A_eq.trans ((hptA idxA₁ i₀).trans hR_A1))))
  -- Evaluate at `x_B` to force `(F k₀) 1 = (F k₁) 1`
  let x_B : CompPos listPoly (listPoly ◃ listPoly) :=
    ⟨⟨2⟩, Fin.cases c₁₂ (fun _ ↦ c₁₁)⟩
  obtain ⟨hlenB, hptB⟩ := dl1_listPoly_pointwise π e x_B
  let y_B : CompPos listPoly listPoly := T.onPos.obj x_B
  have hy_B : y_B = x₂₂ := by
    refine CompPos.ext rfl (heq_of_eq (funext fun i ↦ ?_))
    cases i using Fin.cases with
    | zero => rfl
    | succ i' => cases i' using Fin.cases with | zero => rfl | succ i'' => exact i''.elim0
  have hn_RB : (R₀.onPos.obj x_B).as = (π.onPos.obj x₂₂).as :=
    congrArg (fun y ↦ (π.onPos.obj y).as) hy_B
  have hLB : (L₀.onPos.obj x_B).as = 4 := hlenB.trans (hn_RB.trans hN)
  let z₁B : CompPos listPoly listPoly := ⟨⟨2⟩, fun i ↦ (x_B.snd i).fst⟩
  have hz₁B : (π.onPos.obj z₁B).as = 2 :=
    fin_card_eq_of_bijective (hπ z₁B) (finPiLexEquiv 2 (fun i ↦ (z₁B.snd i).as))
  let r₁B₀ : Fin (π.onPos.obj z₁B).as := ⟨0, by omega⟩
  let z₂B₀ : CompPos listPoly listPoly :=
    ⟨⟨2⟩, fun i ↦ (x_B.snd i).snd (π.onDir z₁B r₁B₀ i)⟩
  have hz₂B₀ : (π.onPos.obj z₂B₀).as = 2 :=
    fin_card_eq_of_bijective (hπ z₂B₀) (finPiLexEquiv 2 (fun i ↦ (z₂B₀.snd i).as))
  let idxB₀ : Fin (L₀.onPos.obj x_B).as := ⟨0, by omega⟩
  let idxB₁ : Fin (L₀.onPos.obj x_B).as := ⟨1, by omega⟩
  have hfst_eq_B : ∀ (idx : Fin (L₀.onPos.obj x_B).as), idx.val < 2 →
      (listMul.onDir
        ((compLens π π).onPos.obj ((expDistr listPoly listPoly listPoly).onPos.obj x_B))
        idx).1 = r₁B₀ := by
    intro idx hlt
    refine Fin.ext (sigmaFinEquivFinTupleSum_symm_fst_val_zero hz₁B (fun r hr ↦ ?_) idx hlt)
    have hr_eq : r = r₁B₀ := Fin.ext hr
    rw [hr_eq]
    exact hz₂B₀
  have hL_B_eq : L₀.onDir x_B idxB₀ i₁ = L₀.onDir x_B idxB₁ i₁ := by
    have h0 := hfst_eq_B idxB₀ (by change 0 < 2; omega)
    have h1 := hfst_eq_B idxB₁ (by change 1 < 2; omega)
    have hf : (L₀.onDir x_B idxB₀ i₁).1 = (L₀.onDir x_B idxB₁ i₁).1 :=
      congrArg (fun r ↦ π.onDir z₁B r i₁) (h0.trans h1.symm)
    exact sigma_fin_one_ext hf (fin_one_subsingleton rfl)
  have hR_B0 : R₀.onDir x_B (Fin.cast hlenB idxB₀) i₁ = listMul.onDir c₁₁ (F k₀ i₁) := by
    rw [hR₀_onDir x_B (Fin.cast hlenB idxB₀) i₁]
    change listMul.onDir c₁₁ (π.onDir y_B (Fin.cast hlenB idxB₀) i₁) =
      listMul.onDir c₁₁ (F k₀ i₁)
    exact congrArg (listMul.onDir c₁₁)
      (eq_of_heq (listExp_onDir_eq_of_eq π hy_B (Fin.cast hlenB idxB₀) k₀ rfl i₁ i₁ rfl))
  have hR_B1 : R₀.onDir x_B (Fin.cast hlenB idxB₁) i₁ = listMul.onDir c₁₁ (F k₁ i₁) := by
    rw [hR₀_onDir x_B (Fin.cast hlenB idxB₁) i₁]
    change listMul.onDir c₁₁ (π.onDir y_B (Fin.cast hlenB idxB₁) i₁) =
      listMul.onDir c₁₁ (F k₁ i₁)
    exact congrArg (listMul.onDir c₁₁)
      (eq_of_heq (listExp_onDir_eq_of_eq π hy_B (Fin.cast hlenB idxB₁) k₁ rfl i₁ i₁ rfl))
  have hF1 : F k₀ i₁ = F k₁ i₁ :=
    (isCartesian_listMul c₁₁).injective
      (hR_B0.symm.trans ((hptB idxB₀ i₁).symm.trans (hL_B_eq.trans ((hptB idxB₁ i₁).trans hR_B1))))
  have hF_eq : F k₀ = F k₁ := by
    funext i
    cases i using Fin.cases with
    | zero => exact hF0
    | succ i' => cases i' using Fin.cases with | zero => exact hF1 | succ i'' => exact i''.elim0
  have hk_eq : k₀ = k₁ := (hπ x₂₂).injective hF_eq
  have h01 : (0 : ℕ) = 1 := congrArg Fin.val hk_eq
  omega

/-- The candidate distributive law `putativeDistrLaw listPoly listPi` corresponding to the
lexicographic list Cartesian product fails the first distributive-law pentagon
(`IsDistributiveLaw.dl1`). -/
theorem isEmpty_dl1_listPi :
    IsEmpty (LensHomotopy
      (distrLens (Lens.id listPoly) (Lens.id listPoly)
        (Lens.id (listPoly ◃ listPoly)) listMul
        (distrComp1 (putativeDistrLaw listPoly listPi) (putativeDistrLaw listPoly listPi)))
      (distrLens (Lens.id listPoly) (Lens.id listPoly) listMul (Lens.id listPoly)
        (putativeDistrLaw listPoly listPi))) :=
  isEmpty_dl1_of_cartesian_pi listPi isCartesian_listPi

/-- No-go theorem for self-distributive laws on `listPoly` corresponding to `Π`-types: for every
Cartesian lens `π : (listPoly ⇈ listPoly) ⇆ listPoly`, the induced candidate distributive law
`putativeDistrLaw listPoly π` cannot satisfy `IsDistributiveLaw` for `(listPoly, listUnit,
listMul)` over itself. -/
theorem no_self_distributiveLaw_listPoly_of_cartesian_pi
    (π : (listPoly ⇈ listPoly) ⇆ listPoly) (hπ : π.IsCartesian) :
    IsEmpty (IsDistributiveLaw listPoly listUnit listMul listPoly listUnit listMul
      (putativeDistrLaw listPoly π)) :=
  ⟨fun D ↦ (isEmpty_dl1_of_cartesian_pi π hπ).false D.dl1⟩

end Papers.arxiv_2409_19176
