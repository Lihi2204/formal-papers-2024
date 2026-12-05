module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costantino Delizia, Mikel E. Garciarena,
   Marialaura Noce, "On verbal subgroups of the group of automorphisms of regular rooted trees",
   arXiv:2402.08501, https://arxiv.org/abs/2402.08501. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.BranchGroup.RegularBranch

/-!
# Wreath Calculus, Portraits, Level Stabilizers, and Depth Limits

This module develops the wreath-product calculus, vertex portrait labels, level-$n$ stabilizer
section isomorphisms $\psi_n$, and a coherent depth-truncation limit constructor on `TreeAut X`
for Delizia, Garciarena, and Noce (*On verbal subgroups of the group of automorphisms of regular
rooted trees*, `arXiv:2402.08501`, Section 2):

1. **Wreath calculus and commutator conventions**:
   `wreathPair` representing $(g_1, \dots, g_d)\sigma$, `rootedPermHom`, right conjugation
   `paperConj g h := h⁻¹ * g * h`, paper commutator `paperComm g h := g⁻¹ * h⁻¹ * g * h`,
   identities `(f1)`–`(f4)` and `(power)`, and bridge to Mathlib's `commutator G`.
2. **Portrait labels and level-stabilizer section isomorphisms**:
   `vertexLabel`, sequence evaluation `(Eq:sequenceportrait)`, portrait uniqueness
   `eq_of_forall_vertexLabel_eq`, and `levelSectionEquiv` ($\psi_n$).
3. **Coherent depth-truncation limit automorphisms (`limitTreeAut`)**:
   constructing a genuine `TreeAut X` from any depth-coherent family `approx : ℕ → TreeAut X`.

## Main declarations

- `Papers.arxiv_2402_08501.wreathPair`, `Papers.arxiv_2402_08501.rootedPermHom`,
  `Papers.arxiv_2402_08501.paperConj`, `Papers.arxiv_2402_08501.paperComm`,
  `Papers.arxiv_2402_08501.commutator_eq_closure_paperComm`
- `Papers.arxiv_2402_08501.vertexLabel`, `Papers.arxiv_2402_08501.eq_of_forall_vertexLabel_eq`,
  `Papers.arxiv_2402_08501.levelSectionEquiv`
- `Papers.arxiv_2402_08501.limitTreeAut`, `Papers.arxiv_2402_08501.limitTreeAut_apply`
- `Papers.arxiv_2402_08501.counterexample_leftToRight_ne_f1`

## Source correspondence

- `survey.tex`, Section 2 (Preliminaries):
  portrait labels, sequence portrait evaluation, `levelSectionEquiv` ($\psi_n$),
  wreath-product representation, formulas `(f1)`–`(f4)`, and `(power)`.

## Formalization notes

- Composition convention (`survey.tex` line 204 vs lines 238–251): line 204 defines
  multiplication on $\mathrm{Aut}\,\mathcal{T}$ left-to-right as $(fg)(u) = g(f(u))$, which
  contradicts formulas `(f1)`–`(f4)` and `(power)` (lines 238–251), all of
  which require right-to-left composition $(fg)(u) = f(g(u))$. `TreeAut` multiplication uses
  right-to-left composition, matching `(f1)`–`(f4)` and `(power)` verbatim, while
  `counterexample_leftToRight_ne_f1` witnesses the discrepancy between left-to-right composition
  and `(f1)`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2402_08501

/-! ### 1. Wreath Calculus, Rooted Permutations, and Paper Commutators -/

section WreathCalculus

variable {X : Type*}

/-- Paper wreath notation $(f_1, \dots, f_d)\sigma$ in `TreeAut X`, defined via
`TreeAut.wreathMulEquiv.symm`. -/
def wreathPair (f : X → TreeAut X) (σ : Equiv.Perm X) : TreeAut X :=
  TreeAut.wreathMulEquiv.symm ⟨f, σ⟩

/-- Definitional unfolding of `wreathPair`. -/
theorem wreathPair_def (f : X → TreeAut X) (σ : Equiv.Perm X) :
    wreathPair f σ = TreeAut.wreathMulEquiv.symm ⟨f, σ⟩ := by rfl

/-- Applying `wreathPair f σ` to a cons word `x :: w` gives `σ x :: f (σ x) w`. -/
@[grind =]
theorem wreathPair_cons (f : X → TreeAut X) (σ : Equiv.Perm X) (x : X) (w : List X) :
    wreathPair f σ (x :: w) = σ x :: f (σ x) w := by rfl

/-- First-level permutation of `wreathPair f σ` is `σ`. -/
@[simp, grind =]
theorem firstLevelPerm_wreathPair (f : X → TreeAut X) (σ : Equiv.Perm X) :
    (wreathPair f σ).firstLevelPerm = σ :=
  TreeAut.firstLevelPerm_wreathMulEquiv_symm ⟨f, σ⟩

/-- First-level section of `wreathPair f σ` at `x` is `f (σ x)`. -/
@[simp, grind =]
theorem restrictLetter_wreathPair (f : X → TreeAut X) (σ : Equiv.Perm X) (x : X) :
    (wreathPair f σ).restrictLetter x = f (σ x) :=
  TreeAut.restrictLetter_wreathMulEquiv_symm ⟨f, σ⟩ x

/-- Forward `TreeAut.wreathMulEquiv` on `wreathPair f σ` recovers `⟨f, σ⟩`. -/
@[simp, grind =]
theorem wreathMulEquiv_wreathPair (f : X → TreeAut X) (σ : Equiv.Perm X) :
    TreeAut.wreathMulEquiv (wreathPair f σ) = ⟨f, σ⟩ :=
  TreeAut.wreathMulEquiv.apply_symm_apply ⟨f, σ⟩

/-- Reconstruction of any `g : TreeAut X` in `wreathPair` form. -/
@[simp]
theorem wreathPair_firstLevelPerm_inv (g : TreeAut X) :
    wreathPair (fun y ↦ g.restrictLetter (g.firstLevelPerm.symm y)) g.firstLevelPerm = g :=
  TreeAut.wreathMulEquiv.symm_apply_apply g

/-- Characterization of equality for `wreathPair` elements. -/
@[simp]
theorem wreathPair_eq_iff {f₁ f₂ : X → TreeAut X} {σ₁ σ₂ : Equiv.Perm X} :
    wreathPair f₁ σ₁ = wreathPair f₂ σ₂ ↔ f₁ = f₂ ∧ σ₁ = σ₂ := by
  constructor
  · intro h
    have h' := congrArg TreeAut.wreathMulEquiv h
    simp only [wreathMulEquiv_wreathPair, SemidirectProduct.ext_iff] at h'
    exact h'
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `wreathPair 1 1 = 1`. -/
@[simp, grind =]
theorem wreathPair_one : wreathPair (1 : X → TreeAut X) 1 = 1 :=
  TreeAut.wreathMulEquiv.symm.map_one

/-- Formula `(f1)`: multiplication of `wreathPair` elements. -/
@[simp, grind =]
theorem wreathPair_mul (f₁ f₂ : X → TreeAut X) (σ₁ σ₂ : Equiv.Perm X) :
    wreathPair f₁ σ₁ * wreathPair f₂ σ₂ =
      wreathPair (fun i ↦ f₁ i * f₂ (σ₁⁻¹ i)) (σ₁ * σ₂) := by
  apply TreeAut.wreathMulEquiv.injective
  rw [map_mul, wreathMulEquiv_wreathPair, wreathMulEquiv_wreathPair, wreathMulEquiv_wreathPair]
  apply SemidirectProduct.ext
  · funext i
    simp [TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def]
  · rfl

/-- Formula `(f2)`: inversion of a `wreathPair` element. -/
@[simp, grind =]
theorem wreathPair_inv (f : X → TreeAut X) (σ : Equiv.Perm X) :
    (wreathPair f σ)⁻¹ = wreathPair (fun i ↦ (f (σ i))⁻¹) σ⁻¹ := by
  apply TreeAut.wreathMulEquiv.injective
  ext i <;> simp [wreathPair_def, Equiv.Perm.smul_def]

/-- Rooted tree automorphism `rootedPermHom σ := wreathPair 1 σ` induced by `σ : Equiv.Perm X`. -/
def rootedPermHom : Equiv.Perm X →* TreeAut X where
  toFun σ := wreathPair 1 σ
  map_one' := wreathPair_one
  map_mul' σ₁ σ₂ := by
    simp only [wreathPair_mul, Pi.one_apply, mul_one]
    rfl

/-- Definitional unfolding of `rootedPermHom`. -/
theorem rootedPermHom_apply (σ : Equiv.Perm X) :
    rootedPermHom σ = wreathPair 1 σ := by rfl

/-- `rootedPermHom` is injective. -/
theorem rootedPermHom_injective : Function.Injective (rootedPermHom (X := X)) := by
  intro σ₁ σ₂ h
  simpa [rootedPermHom_apply] using (wreathPair_eq_iff.mp h).2

/-- First-level permutation of `rootedPermHom σ` is `σ`. -/
@[simp, grind =]
theorem firstLevelPerm_rootedPermHom (σ : Equiv.Perm X) :
    (rootedPermHom σ).firstLevelPerm = σ :=
  firstLevelPerm_wreathPair 1 σ

/-- Right conjugation $g^h := h^{-1} g h$ matching the paper convention. -/
def paperConj {G : Type*} [Group G] (g h : G) : G := h⁻¹ * g * h

/-- Definitional unfolding of `paperConj`. -/
theorem paperConj_def {G : Type*} [Group G] (g h : G) :
    paperConj g h = h⁻¹ * g * h := by rfl

@[simp, grind =]
theorem paperConj_one_right {G : Type*} [Group G] (g : G) :
    paperConj g 1 = g := by simp [paperConj_def]

@[simp, grind =]
theorem paperConj_one_left {G : Type*} [Group G] (h : G) :
    paperConj 1 h = 1 := by simp [paperConj_def]

@[simp, grind =]
theorem paperConj_mul_right {G : Type*} [Group G] (g h₁ h₂ : G) :
    paperConj g (h₁ * h₂) = paperConj (paperConj g h₁) h₂ := by
  simp [paperConj_def, mul_assoc]

@[simp, grind =]
theorem paperConj_mul_left {G : Type*} [Group G] (g₁ g₂ h : G) :
    paperConj (g₁ * g₂) h = paperConj g₁ h * paperConj g₂ h := by
  simp [paperConj_def, mul_assoc]

@[simp, grind =]
theorem paperConj_inv_left {G : Type*} [Group G] (g h : G) :
    paperConj g⁻¹ h = (paperConj g h)⁻¹ := by
  simp [paperConj_def, mul_assoc]

/-- Commutator $[g, h] := g^{-1} h^{-1} g h$ matching the paper convention. -/
def paperComm {G : Type*} [Group G] (g h : G) : G := g⁻¹ * h⁻¹ * g * h

/-- Definitional unfolding of `paperComm`. -/
theorem paperComm_def {G : Type*} [Group G] (g h : G) :
    paperComm g h = g⁻¹ * h⁻¹ * g * h := by rfl

/-- Bridge between `paperComm` and Mathlib's `⁅g, h⁆`. -/
theorem paperComm_eq_commutatorElement {G : Type*} [Group G] (g h : G) :
    paperComm g h = ⁅g⁻¹, h⁻¹⁆ := by
  simp [paperComm_def, commutatorElement_def, mul_assoc]

/-- Mathlib's `commutator G` coincides with the subgroup generated by all `paperComm g h`. -/
theorem commutator_eq_closure_paperComm (G : Type*) [Group G] :
    commutator G = Subgroup.closure {x : G | ∃ g h : G, paperComm g h = x} := by
  rw [commutator_eq_closure]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a⁻¹, b⁻¹, by simp [paperComm_eq_commutatorElement]⟩
  · rintro ⟨g, h, rfl⟩
    exact ⟨g⁻¹, h⁻¹, (paperComm_eq_commutatorElement g h).symm⟩

/-- `paperComm g h` always belongs to `commutator G`. -/
theorem paperComm_mem_commutator {G : Type*} [Group G] (g h : G) :
    paperComm g h ∈ commutator G := by
  rw [paperComm_eq_commutatorElement]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Formula `(f)`: conjugating `wreathPair g σ` by `rootedPermHom τ`. -/
@[simp, grind =]
theorem wreathPair_conj_rootedPermHom (g : X → TreeAut X) (σ τ : Equiv.Perm X) :
    paperConj (wreathPair g σ) (rootedPermHom τ) =
      wreathPair (fun i ↦ g (τ i)) (τ⁻¹ * σ * τ) := by
  simp only [paperConj_def, rootedPermHom_apply, wreathPair_inv, wreathPair_mul, inv_one,
    Pi.one_apply, one_mul, mul_one]
  refine congrArg (wreathPair · _) (funext fun i ↦ ?_)
  simp

/-- Formula `(f3)`: conjugating `wreathPair g σ` by `wreathPair h τ`. -/
theorem wreathPair_conj (g h : X → TreeAut X) (σ τ : Equiv.Perm X) :
    paperConj (wreathPair g σ) (wreathPair h τ) =
      wreathPair (fun i ↦ (h (τ i))⁻¹ * g (τ i) * h ((σ⁻¹ * τ) i)) (τ⁻¹ * σ * τ) := by
  simp only [paperConj_def, wreathPair_inv, wreathPair_mul, Equiv.Perm.coe_mul,
    Function.comp_apply, inv_inv, mul_inv_rev, mul_assoc]

/-- Formula `(f4)`: paper commutator `[g, h]` of two `wreathPair` elements. -/
theorem wreathPair_comm (g h : X → TreeAut X) (σ τ : Equiv.Perm X) :
    paperComm (wreathPair g σ) (wreathPair h τ) =
      wreathPair
        (fun i ↦ (g (σ i))⁻¹ * (h ((τ * σ) i))⁻¹ * g ((τ * σ) i) * h ((σ⁻¹ * τ * σ) i))
        (paperComm σ τ) := by
  simp only [paperComm_def, wreathPair_inv, wreathPair_mul, Equiv.Perm.coe_mul,
    Function.comp_apply, mul_inv_rev, inv_inv, mul_assoc]

/-- Decomposition `(Equation:expressionelements)`: `g = v * rootedPerm σ` with `v ∈ St(1)`. -/
theorem wreathPair_eq_section_mul_rootedPerm (f : X → TreeAut X) (σ : Equiv.Perm X) :
    wreathPair f σ = wreathPair f 1 * rootedPermHom σ := by
  simp [rootedPermHom_apply]

/-- List product of first-level stabilizer wreath elements. -/
@[simp]
theorem wreathPair_listProd (L : List (X → TreeAut X)) :
    (L.map (fun f ↦ wreathPair f (1 : Equiv.Perm X))).prod =
      wreathPair (fun i ↦ (L.map (fun f ↦ f i)).prod) 1 := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact wreathPair_one.symm
  | cons f L ih =>
    simp only [List.map_cons, List.prod_cons, ih, wreathPair_mul, inv_one, Equiv.Perm.one_apply,
      mul_one]

/-- Bridge between `wreathPair` and `TreeAut.wreathMk`. -/
theorem wreathPair_eq_wreathMk (f : X → TreeAut X) (σ : Equiv.Perm X) :
    wreathPair f σ = TreeAut.wreathMk σ (fun x ↦ f (σ x)) := by
  ext w
  cases w with
  | nil => simp
  | cons x w => simp

/-- Bridge between `IsConj` and `paperConj`: `IsConj a b ↔ ∃ x, paperConj a x = b`. -/
theorem isConj_iff_exists_paperConj {G : Type*} [Group G] {a b : G} :
    IsConj a b ↔ ∃ x : G, paperConj a x = b := by
  rw [isConj_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c⁻¹, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x⁻¹, ?_⟩⟩
  · simpa [paperConj_def, mul_assoc] using hc
  · simpa [paperConj_def, mul_assoc] using hx

/-- Formula `(power)`: `n`-th power of `v * rootedPerm σ` with `v ∈ St(1)`. -/
theorem wreathPair_pow (f : X → TreeAut X) (σ : Equiv.Perm X) (n : ℕ) :
    (wreathPair f σ) ^ n =
      ((List.range n).map (fun k ↦ paperConj (wreathPair f 1) (rootedPermHom (σ⁻¹ ^ k)))).prod *
        rootedPermHom (σ ^ n) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, ih, mul_assoc]
    have hconj : rootedPermHom (σ ^ n) * wreathPair f σ =
        paperConj (wreathPair f 1) (rootedPermHom (σ⁻¹ ^ n)) * rootedPermHom (σ ^ (n + 1)) := by
      have h1 : (rootedPermHom (σ⁻¹ ^ n))⁻¹ = rootedPermHom (σ ^ n) := by
        rw [← map_inv, inv_pow, inv_inv]
      have h2 : rootedPermHom (σ⁻¹ ^ n) * rootedPermHom (σ ^ (n + 1)) = rootedPermHom σ := by
        rw [← map_mul, pow_succ, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
      rw [wreathPair_eq_section_mul_rootedPerm, paperConj_def, h1, mul_assoc, mul_assoc, h2]
    rw [hconj, ← mul_assoc, List.range_succ, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- Coordinatewise `wreathPair` formula for `(wreathPair f σ) ^ n`. -/
theorem wreathPair_pow_eq (f : X → TreeAut X) (σ : Equiv.Perm X) (n : ℕ) :
    (wreathPair f σ) ^ n =
      wreathPair (fun i ↦ ((List.range n).map (fun k ↦ f ((σ⁻¹ ^ k) i))).prod) (σ ^ n) := by
  rw [wreathPair_pow]
  have hprod :
      ((List.range n).map (fun k ↦ paperConj (wreathPair f 1) (rootedPermHom (σ⁻¹ ^ k)))).prod =
        wreathPair (fun i ↦ ((List.range n).map (fun k ↦ f ((σ⁻¹ ^ k) i))).prod) 1 := by
    have hmap :
        (List.range n).map (fun k ↦ paperConj (wreathPair f 1) (rootedPermHom (σ⁻¹ ^ k))) =
          ((List.range n).map (fun k i ↦ f ((σ⁻¹ ^ k) i))).map (fun g ↦ wreathPair g 1) := by
      rw [List.map_map]
      refine List.map_congr_left fun k _ ↦ ?_
      rw [wreathPair_conj_rootedPermHom]
      simp
    rw [hmap, wreathPair_listProd]
    simp only [List.map_map]
    rfl
  rw [hprod, ← wreathPair_eq_section_mul_rootedPerm]

end WreathCalculus

/-! ### 2. Portrait Labels and Level-Stabilizer Section Isomorphisms -/

section PortraitsAndLevelSections

variable {X : Type*}

/-- Portrait label $g_{(u)} := (g|_u)_{\emptyset} \in \mathrm{Sym}(X)$ of `g` at vertex `u`. -/
def vertexLabel (g : TreeAut X) (u : List X) : Equiv.Perm X :=
  (g.restrict u).firstLevelPerm

/-- Definitional unfolding of `vertexLabel`. -/
theorem vertexLabel_def (g : TreeAut X) (u : List X) :
    vertexLabel g u = (g.restrict u).firstLevelPerm := by rfl

/-- The portrait label at the root `[]` is `g.firstLevelPerm`. -/
@[simp, grind =]
theorem vertexLabel_nil (g : TreeAut X) : vertexLabel g [] = g.firstLevelPerm := by
  simp [vertexLabel_def]

/-- All portrait labels of the identity automorphism are `1`. -/
@[simp, grind =]
theorem vertexLabel_one (u : List X) : vertexLabel (1 : TreeAut X) u = 1 := by
  simp [vertexLabel_def]

/-- Portrait label cocycle identity: `(g * h)_{(u)} = g_{(h u)} * h_{(u)}`. -/
@[simp, grind =]
theorem vertexLabel_mul (g h : TreeAut X) (u : List X) :
    vertexLabel (g * h) u = vertexLabel g (h u) * vertexLabel h u := by
  simp [vertexLabel_def]

/-- Portrait label inversion identity: `(g⁻¹)_{(u)} = (g_{(g⁻¹ u)})⁻¹`. -/
@[simp, grind =]
theorem vertexLabel_inv (g : TreeAut X) (u : List X) :
    vertexLabel g⁻¹ u = (vertexLabel g (g⁻¹ u))⁻¹ := by
  simp [vertexLabel_def]

/-- Portrait label of a vertex section: `(g.restrict u)_{(v)} = g_{(u ++ v)}`. -/
@[simp, grind =]
theorem vertexLabel_restrict (g : TreeAut X) (u v : List X) :
    vertexLabel (g.restrict u) v = vertexLabel g (u ++ v) := by
  simp [vertexLabel_def]

/-- Portrait label on `wreathPair f σ` at `x :: u` equals `vertexLabel (f (σ x)) u`. -/
@[simp, grind =]
theorem vertexLabel_wreathPair_cons (f : X → TreeAut X) (σ : Equiv.Perm X) (x : X)
    (u : List X) :
    vertexLabel (wreathPair f σ) (x :: u) = vertexLabel (f (σ x)) u := by
  simp [vertexLabel_def]

/-- Action formula `(Eq:sequenceportrait)` on `x :: w`: root label on `x` and shifted action. -/
theorem apply_cons_vertexLabel (g : TreeAut X) (x : X) (w : List X) :
    g (x :: w) = vertexLabel g [] x :: g.restrict [x] w := by
  simp [vertexLabel_nil]

/-- Sequence portrait formula `(Eq:sequenceportrait)`: the `k`-th output letter of `g w` is the
portrait label `g_{(w.take k)}` applied to `w[k]`. -/
theorem getElem_apply_eq_vertexLabel (g : TreeAut X) (w : List X) {k : ℕ}
    (hk : k < w.length) :
    (g w)[k]'(by simpa [TreeAut.length_apply] using hk) =
      vertexLabel g (w.take k) (w[k]'hk) := by
  induction w generalizing g k with
  | nil => simp at hk
  | cons x w ih =>
    cases k with
    | zero => simp [vertexLabel_nil]
    | succ k =>
      have hk' : k < w.length := Nat.lt_of_succ_lt_succ hk
      have h1 :
          (g (x :: w))[k + 1]'(by simpa [TreeAut.length_apply] using hk) =
            (g.restrictLetter x w)[k]'(by simpa [TreeAut.length_apply] using hk') := by
        simp [TreeAut.apply_cons]
      rw [h1, List.getElem_cons_succ, List.take_succ_cons, ← TreeAut.restrict_singleton,
        ← List.singleton_append (l := List.take k w), ← vertexLabel_restrict]
      exact ih (g.restrict [x]) hk'

/-- Portrait uniqueness: every `g : TreeAut X` is uniquely determined by all labels `g_{(u)}`. -/
theorem eq_of_forall_vertexLabel_eq {g h : TreeAut X}
    (H : ∀ u : List X, vertexLabel g u = vertexLabel h u) : g = h := by
  ext1 w
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  have hk : k < w.length := by simpa [TreeAut.length_apply] using hk₁
  rw [getElem_apply_eq_vertexLabel g w hk, getElem_apply_eq_vertexLabel h w hk, H]

end PortraitsAndLevelSections

section LevelSectionEquiv

variable {X : Type*}

private def levelSectionFun {n : ℕ} (f : List.Vector X n → TreeAut X) (w : List X) : List X :=
  if h : n ≤ w.length then
    w.take n ++ f ⟨w.take n, by rw [List.length_take, Nat.min_eq_left h]⟩ (w.drop n)
  else w

private lemma levelSectionFun_of_le {n : ℕ} (f : List.Vector X n → TreeAut X) {w : List X}
    (h : n ≤ w.length) (u : List.Vector X n) (hu : u.1 = w.take n) :
    levelSectionFun f w = u.1 ++ f u (w.drop n) := by
  have hsub : (⟨w.take n, by rw [List.length_take, Nat.min_eq_left h]⟩ : List.Vector X n) = u :=
    Subtype.ext hu.symm
  rw [levelSectionFun, dite_eq_left_of_eq_true (eq_true h), hsub, ← hu]

private lemma levelSectionFun_of_lt {n : ℕ} (f : List.Vector X n → TreeAut X) {w : List X}
    (h : w.length < n) : levelSectionFun f w = w := by
  rw [levelSectionFun, dite_eq_right_of_eq_false (eq_false (Nat.not_le_of_lt h))]

private lemma length_levelSectionFun {n : ℕ} (f : List.Vector X n → TreeAut X) (w : List X) :
    (levelSectionFun f w).length = w.length := by
  by_cases h : n ≤ w.length
  · let u : List.Vector X n := ⟨w.take n, by rw [List.length_take, Nat.min_eq_left h]⟩
    rw [levelSectionFun_of_le f h u rfl, List.length_append, TreeAut.length_apply, u.2,
      List.length_drop]
    omega
  · rw [levelSectionFun_of_lt f (Nat.lt_of_not_ge h)]

private lemma take_levelSectionFun {n : ℕ} (f : List.Vector X n → TreeAut X) {w : List X}
    (h : n ≤ w.length) : (levelSectionFun f w).take n = w.take n := by
  let u : List.Vector X n := ⟨w.take n, by rw [List.length_take, Nat.min_eq_left h]⟩
  rw [levelSectionFun_of_le f h u rfl, List.take_append_of_le_length u.2.ge,
    List.take_of_length_le u.2.le]

private lemma drop_levelSectionFun {n : ℕ} (f : List.Vector X n → TreeAut X) {w : List X}
    (h : n ≤ w.length) (u : List.Vector X n) (hu : u.1 = w.take n) :
    (levelSectionFun f w).drop n = f u (w.drop n) := by
  rw [levelSectionFun_of_le f h u hu, List.drop_append_of_le_length u.2.ge,
    List.drop_of_length_le u.2.le, List.nil_append]

private lemma levelSectionFun_comp_inv {n : ℕ} (f : List.Vector X n → TreeAut X) (w : List X) :
    levelSectionFun (fun u ↦ (f u)⁻¹) (levelSectionFun f w) = w := by
  by_cases h : n ≤ w.length
  · have h' : n ≤ (levelSectionFun f w).length := by rwa [length_levelSectionFun]
    let u : List.Vector X n := ⟨w.take n, by rw [List.length_take, Nat.min_eq_left h]⟩
    rw [levelSectionFun_of_le _ h' u (take_levelSectionFun f h).symm,
      drop_levelSectionFun f h u rfl, TreeAut.inv_apply_self, List.take_append_drop]
  · rw [levelSectionFun_of_lt f (Nat.lt_of_not_ge h),
      levelSectionFun_of_lt _ (Nat.lt_of_not_ge h)]

private lemma isPrefix_levelSectionFun {n : ℕ} (f : List.Vector X n → TreeAut X)
    {v w : List X} (hvw : v <+: w) : levelSectionFun f v <+: levelSectionFun f w := by
  have hlen : v.length ≤ w.length := hvw.length_le
  by_cases hv : n ≤ v.length
  · have hw : n ≤ w.length := hv.trans hlen
    let u : List.Vector X n := ⟨w.take n, by rw [List.length_take, Nat.min_eq_left hw]⟩
    have htake : u.1 = v.take n := by
      rw [List.prefix_iff_eq_take] at hvw
      dsimp [u]
      rw [hvw, List.take_take, Nat.min_eq_left hv]
    have hdrop : v.drop n <+: w.drop n := by
      obtain ⟨s, rfl⟩ := hvw
      rw [List.drop_append_of_le_length hv]
      exact List.prefix_append (v.drop n) s
    rw [levelSectionFun_of_le f hv u htake, levelSectionFun_of_le f hw u rfl,
      List.prefix_append_right_inj]
    exact (f u).isPrefix_apply hdrop
  · by_cases hw : n ≤ w.length
    · let u : List.Vector X n := ⟨w.take n, by rw [List.length_take, Nat.min_eq_left hw]⟩
      have hvt : v <+: u.1 := by
        rw [List.prefix_iff_eq_take] at hvw ⊢
        dsimp [u]
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_not_ge hv), ← hvw]
      rw [levelSectionFun_of_lt f (Nat.lt_of_not_ge hv), levelSectionFun_of_le f hw u rfl]
      exact hvt.trans (List.prefix_append _ _)
    · rw [levelSectionFun_of_lt f (Nat.lt_of_not_ge hv),
        levelSectionFun_of_lt f (Nat.lt_of_not_ge hw)]
      exact hvw

private def levelSectionBuild {n : ℕ} (f : List.Vector X n → TreeAut X) : TreeAut X :=
  ⟨{ toFun := levelSectionFun f
     invFun := levelSectionFun (fun u ↦ (f u)⁻¹)
     left_inv := levelSectionFun_comp_inv f
     right_inv := fun w ↦ by
       have hcomp := levelSectionFun_comp_inv (fun u ↦ (f u)⁻¹) w
       simpa only [inv_inv] using hcomp },
    length_levelSectionFun f,
    fun _ _ hvw ↦ isPrefix_levelSectionFun f hvw⟩

/-- Level-$n$ section isomorphism $\psi_n : \mathrm{St}(n) \xrightarrow{\sim}
(\mathrm{List.Vector}\;X\;n \to \mathrm{Aut}(X^*))$. -/
def levelSectionEquiv (n : ℕ) :
    TreeAut.levelStabilizer (⊤ : Subgroup (TreeAut X)) n ≃* (List.Vector X n → TreeAut X) where
  toFun g u := g.1.restrict u.1
  invFun f := ⟨levelSectionBuild f, (TreeAut.mem_levelStabilizer_iff_forall_length_le).mpr
    ⟨Subgroup.mem_top _, fun w hw ↦ by
      by_cases hn : n ≤ w.length
      · have hlen : w.length = n := le_antisymm hw hn
        let u : List.Vector X n := ⟨w.take n, by rw [List.length_take, Nat.min_eq_left hn]⟩
        change levelSectionFun f w = w
        rw [levelSectionFun_of_le f hn u rfl, List.drop_eq_nil_of_le (le_of_eq hlen),
          TreeAut.apply_nil, List.append_nil]
        exact List.take_of_length_le (le_of_eq hlen)
      · change levelSectionFun f w = w
        exact levelSectionFun_of_lt f (Nat.lt_of_not_ge hn)⟩⟩
  left_inv g := Subtype.ext <| TreeAut.ext fun w ↦ by
    by_cases hn : n ≤ w.length
    · let u : List.Vector X n := ⟨w.take n, by rw [List.length_take, Nat.min_eq_left hn]⟩
      change levelSectionFun (fun v ↦ g.1.restrict v.1) w = g.1 w
      have hfix : g.1 u.1 = u.1 :=
        (TreeAut.mem_levelStabilizer_iff_forall_length_le.mp g.2).2 _ (by simp [u])
      rw [levelSectionFun_of_le _ hn u rfl]
      conv_rhs => rw [← List.take_append_drop n w, TreeAut.apply_append]
      rw [show w.take n = u.1 from rfl, hfix]
    · change levelSectionFun (fun v ↦ g.1.restrict v.1) w = g.1 w
      rw [levelSectionFun_of_lt _ (Nat.lt_of_not_ge hn)]
      exact ((TreeAut.mem_levelStabilizer_iff_forall_length_le.mp g.2).2 w
        (Nat.le_of_not_ge hn)).symm
  right_inv f := funext fun u ↦ TreeAut.ext fun w ↦ by
    change (levelSectionBuild f).restrict u.1 w = f u w
    have hfix : (levelSectionBuild f) u.1 = u.1 := by
      change levelSectionFun f u.1 = u.1
      rw [levelSectionFun_of_le f u.2.ge u (List.take_of_length_le u.2.le).symm,
        List.drop_eq_nil_of_le u.2.le, TreeAut.apply_nil, List.append_nil]
    apply List.append_cancel_left (as := u.1)
    have happ : levelSectionBuild f (u.1 ++ w) =
        levelSectionBuild f u.1 ++ (levelSectionBuild f).restrict u.1 w :=
      TreeAut.apply_append (levelSectionBuild f) u.1 w
    rw [hfix] at happ
    rw [← happ]
    change levelSectionFun f (u.1 ++ w) = u.1 ++ f u w
    have hlen : n ≤ (u.1 ++ w).length := by rw [List.length_append, u.2]; omega
    have htake : u.1 = (u.1 ++ w).take n := by
      rw [List.take_append_of_le_length u.2.ge, List.take_of_length_le u.2.le]
    have hdrop : (u.1 ++ w).drop n = w := by
      rw [List.drop_append_of_le_length u.2.ge, List.drop_of_length_le u.2.le, List.nil_append]
    rw [levelSectionFun_of_le f hlen u htake, hdrop]
  map_mul' g h := funext fun u ↦ by
    have hu : h.1 u.1 = u.1 :=
      (TreeAut.mem_levelStabilizer_iff_forall_length_eq.mp h.2).2 u.1 u.2
    change (g.1 * h.1).restrict u.1 = g.1.restrict u.1 * h.1.restrict u.1
    rw [TreeAut.restrict_mul, hu]

/-- Evaluation of `levelSectionEquiv n`. -/
@[simp, grind =]
theorem levelSectionEquiv_apply (n : ℕ)
    (g : TreeAut.levelStabilizer (⊤ : Subgroup (TreeAut X)) n) (u : List.Vector X n) :
    levelSectionEquiv n g u = g.1.restrict u.1 := by rfl

/-- Section recovery for `(levelSectionEquiv n).symm`. -/
@[simp, grind =]
theorem restrict_levelSectionEquiv_symm (n : ℕ) (f : List.Vector X n → TreeAut X)
    (u : List.Vector X n) :
    ((levelSectionEquiv n).symm f : TreeAut X).restrict u.1 = f u :=
  congrFun ((levelSectionEquiv n).apply_symm_apply f) u

/-- Characterization of `TreeAut.branchingProduct K` in `wreathPair` coordinates. -/
theorem mem_branchingProduct_iff_wreathPair {K : Subgroup (TreeAut X)} {f : X → TreeAut X}
    {σ : Equiv.Perm X} :
    wreathPair f σ ∈ TreeAut.branchingProduct K ↔ σ = 1 ∧ ∀ x : X, f x ∈ K := by
  rw [TreeAut.mem_branchingProduct_iff_firstLevelPerm, firstLevelPerm_wreathPair]
  refine and_congr_right fun hσ ↦ ?_
  subst hσ
  simp

end LevelSectionEquiv

/-! ### 3. Coherent Depth-Truncation Limit Automorphisms -/

section LimitTreeAut

variable {X : Type*}

/-- Construct a `TreeAut X` from a depth-coherent sequence `approx : ℕ → TreeAut X`. -/
def limitTreeAut (approx : ℕ → TreeAut X)
    (hcoh : ∀ ⦃m n : ℕ⦄ ⦃w : List X⦄, m ≤ n → w.length ≤ m → approx n w = approx m w) :
    TreeAut X :=
  ⟨{ toFun := fun w ↦ approx w.length w
     invFun := fun w ↦ (approx w.length)⁻¹ w
     left_inv := fun w ↦ by
       dsimp only
       have hlen : (approx w.length w).length = w.length := (approx w.length).length_apply w
       rw [hlen, TreeAut.inv_apply_self]
     right_inv := fun w ↦ by
       dsimp only
       have hlen : ((approx w.length)⁻¹ w).length = w.length :=
         (approx w.length)⁻¹.length_apply w
       rw [hlen, TreeAut.apply_inv_self] },
    fun w ↦ (approx w.length).length_apply w,
    fun {v w} hvw ↦ by
      have hlen : v.length ≤ w.length := hvw.length_le
      change approx v.length v <+: approx w.length w
      rw [← hcoh hlen le_rfl]
      exact (approx w.length).isPrefix_apply hvw⟩

/-- Evaluation of `limitTreeAut approx hcoh` on `w : List X`. -/
@[simp, grind =]
theorem limitTreeAut_apply (approx : ℕ → TreeAut X)
    (hcoh : ∀ ⦃m n : ℕ⦄ ⦃w : List X⦄, m ≤ n → w.length ≤ m → approx n w = approx m w)
    (w : List X) :
    limitTreeAut approx hcoh w = approx w.length w := by rfl

/-- On words of length `≤ n`, `limitTreeAut approx hcoh` agrees with `approx n`. -/
theorem limitTreeAut_eq_approx_of_le (approx : ℕ → TreeAut X)
    (hcoh : ∀ ⦃m n : ℕ⦄ ⦃w : List X⦄, m ≤ n → w.length ≤ m → approx n w = approx m w)
    {n : ℕ} {w : List X} (hw : w.length ≤ n) :
    limitTreeAut approx hcoh w = approx n w :=
  (hcoh hw le_rfl).symm

/-- Portrait label of `limitTreeAut approx hcoh` at `u` agrees with `approx n` whenever
`u.length + 1 ≤ n`. -/
theorem vertexLabel_limitTreeAut (approx : ℕ → TreeAut X)
    (hcoh : ∀ ⦃m n : ℕ⦄ ⦃w : List X⦄, m ≤ n → w.length ≤ m → approx n w = approx m w)
    {u : List X} {n : ℕ} (hn : u.length + 1 ≤ n) :
    vertexLabel (limitTreeAut approx hcoh) u = vertexLabel (approx n) u := by
  ext x
  have h1 : limitTreeAut approx hcoh (u ++ [x]) =
      limitTreeAut approx hcoh u ++ [vertexLabel (limitTreeAut approx hcoh) u x] := by
    rw [TreeAut.apply_append, vertexLabel_def, TreeAut.apply_singleton]
  have h2 : approx n (u ++ [x]) = approx n u ++ [vertexLabel (approx n) u x] := by
    rw [TreeAut.apply_append, vertexLabel_def, TreeAut.apply_singleton]
  rw [limitTreeAut_eq_approx_of_le approx hcoh (n := n) (by simp; omega),
    limitTreeAut_eq_approx_of_le approx hcoh (n := n) (by omega), h2] at h1
  simpa using (List.append_cancel_left h1).symm

end LimitTreeAut

section CompositionWitness

/-- Formalization-note witness for `survey.tex` line 204 vs line 238 (`f1`): left-to-right
composition `u ↦ h (g u)` disagrees with formula `(f1)` on `TreeAut (Fin 3)` for
`g = wreathPair 1 σ` (`σ = swap 0 1 * swap 1 2`) and
`h = wreathPair (fun i ↦ if i = 0 then rootedPermHom (swap 0 1) else 1) 1` at `u = [2, 0]`
(independent of `Sym(3)` composition convention since `τ = 1`), whereas right-to-left `TreeAut`
multiplication `g * h` satisfies `(f1)` verbatim. -/
theorem counterexample_leftToRight_ne_f1 :
    let i₀ : Fin 3 := 0
    let i₁ : Fin 3 := 1
    let i₂ : Fin 3 := 2
    let σ : Equiv.Perm (Fin 3) := Equiv.swap i₀ i₁ * Equiv.swap i₁ i₂
    let g : TreeAut (Fin 3) := wreathPair 1 σ
    let h_f : Fin 3 → TreeAut (Fin 3) :=
      fun i ↦ if i = i₀ then rootedPermHom (Equiv.swap i₀ i₁) else 1
    let h : TreeAut (Fin 3) := wreathPair h_f 1
    let f1_rhs : TreeAut (Fin 3) :=
      wreathPair (fun i ↦ (1 : TreeAut (Fin 3)) * h_f (σ⁻¹ i)) (σ * 1)
    h (g [i₂, i₀]) ≠ f1_rhs [i₂, i₀] ∧ g * h = f1_rhs := by
  intro i₀ i₁ i₂ σ g h_f h f1_rhs
  constructor
  · have hσ2 : σ i₂ = i₀ := by decide
    have hσ1 : (σ * 1) i₂ = i₀ := by decide
    have hσinv0 : σ.symm i₀ = i₂ := by decide
    have h20 : i₂ ≠ i₀ := by decide
    have h_g : g [i₂, i₀] = [i₀, i₀] := by
      dsimp [g]
      rw [wreathPair_cons, hσ2, Pi.one_apply, TreeAut.one_apply]
    have h_hg : h (g [i₂, i₀]) = [i₀, i₁] := by
      rw [h_g]
      dsimp [h]
      rw [wreathPair_cons, Equiv.Perm.one_apply,
        show h_f i₀ = rootedPermHom (Equiv.swap i₀ i₁) by simp [h_f],
        rootedPermHom_apply, wreathPair_cons, Equiv.swap_apply_left]
      rfl
    have h_f1 : f1_rhs [i₂, i₀] = [i₀, i₀] := by
      dsimp [f1_rhs]
      rw [wreathPair_cons, hσ1, hσinv0, show h_f i₂ = 1 by simp [h_f, h20], one_mul,
        TreeAut.one_apply]
    rw [h_hg, h_f1]
    decide
  · dsimp [g, h, f1_rhs]
    exact wreathPair_mul _ _ _ _

end CompositionWitness

end Papers.arxiv_2402_08501
