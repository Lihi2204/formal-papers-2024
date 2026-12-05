module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Laura Bussi, Vincenzo
   Ciancia, David Fernández-Duque, David Gabelaia, "Logics of polyhedral reachability",
   arXiv:2406.16056, https://arxiv.org/abs/2406.16056. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.Path
public import Papers.arxiv_2406_16056.Syntax
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Order.IntermediateValue

/-!
# Topological and Alexandroff Semantics and Soundness of `ALR` and `PLR`

This module formalizes topological models (`TopModel`), Alexandroff / Kripke models
(`AlexandroffModel`), the reachability relation `R^φ` (`PreorderReachRel` and
`AlexandroffModel.ReachRel`), up-down paths (`UpDownPath`), the equivalence between reachability,
up-down paths, and continuous paths in Alexandroff spaces (Lemma `lemmUDR`, `main.tex:381-408`),
and soundness of `ALR` on Alexandroff models and `PLR` on finite poset models
(Proposition `prop:sound`, `main.tex:577-645`).

## Main definitions

- `TopModel` and `TopModel.Sat`: topological semantics of `ℒ_γ` (`main.tex:318-335`).
- `AlexandroffModel` and `AlexandroffModel.Sat`: Alexandroff / Kripke semantics via the upper-set
  topology `Topology.WithUpperSet` (`main.tex:349-355`).
- `PreorderReachRel` and `AlexandroffModel.ReachRel`: the reachability relation `R^φ`
  (`main.tex:361-368`).
- `UpDownPath`: alternating strict up-down paths in a preorder (`main.tex:372-376`).

## Main results

- `preorderReachRel_tfae` and `AlexandroffModel.reachRel_tfae`: Lemma `lemmUDR` (`main.tex:381`),
  proved for arbitrary (not only finite) Alexandroff models.
- `alr_sound` and `plr_sound`: Proposition `prop:sound` (`main.tex:577`).
-/

public section

namespace Papers.arxiv_2406_16056

open Set Topology Filter

/-- A topological model `𝒳 = (X, τ, ⟦·⟧)` for `ℒ_γ` (`main.tex:318-320`). -/
@[ext]
structure TopModel (X : Type*) [TopologicalSpace X] (α : Type*) where
  /-- Valuation assigning a subset of `X` to each propositional variable. -/
  val : α → Set X

namespace TopModel

variable {X : Type*} [TopologicalSpace X] {α : Type*}

/-- Topological satisfaction relation `𝒳, x ⊨ φ` (`main.tex:322-334`). -/
def Sat (M : TopModel X α) : X → Formula α → Prop
  | x, .atom p => x ∈ M.val p
  | x, .neg φ => ¬ M.Sat x φ
  | x, .and φ ψ => M.Sat x φ ∧ M.Sat x ψ
  | x, .box φ => x ∈ interior {y | M.Sat y φ}
  | x, .reach φ ψ =>
      ∃ (y : X) (π : Path x y),
        M.Sat y ψ ∧ ∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 → M.Sat (π t) φ

/-- Semantic denotation `⟦φ⟧ = {x ∈ X | 𝒳, x ⊨ φ}` (`main.tex:322`). -/
def eval (M : TopModel X α) (φ : Formula α) : Set X :=
  {x | M.Sat x φ}

/-- Validity of `φ` in a topological model `M`. -/
def Valid (M : TopModel X α) (φ : Formula α) : Prop :=
  ∀ x : X, M.Sat x φ

@[simp] theorem sat_atom (M : TopModel X α) (x : X) (p : α) :
    M.Sat x (.atom p) ↔ x ∈ M.val p := by rfl

@[simp] theorem sat_neg (M : TopModel X α) (x : X) (φ : Formula α) :
    M.Sat x (.neg φ) ↔ ¬ M.Sat x φ := by rfl

theorem sat_and (M : TopModel X α) (x : X) (φ ψ : Formula α) :
    M.Sat x (.and φ ψ) ↔ M.Sat x φ ∧ M.Sat x ψ := by rfl

theorem sat_box (M : TopModel X α) (x : X) (φ : Formula α) :
    M.Sat x (.box φ) ↔ x ∈ interior (M.eval φ) := by rfl

theorem sat_reach (M : TopModel X α) (x : X) (φ ψ : Formula α) :
    M.Sat x (.reach φ ψ) ↔
      ∃ (y : X) (π : Path x y),
        M.Sat y ψ ∧ ∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 → M.Sat (π t) φ := by rfl

@[simp] theorem mem_eval (M : TopModel X α) (x : X) (φ : Formula α) :
    x ∈ M.eval φ ↔ M.Sat x φ := by rfl

theorem sat_or (M : TopModel X α) (x : X) (φ ψ : Formula α) :
    M.Sat x (φ.or ψ) ↔ M.Sat x φ ∨ M.Sat x ψ := by
  change M.Sat x (.neg (.and (.neg φ) (.neg ψ))) ↔ _
  simp only [sat_neg, sat_and]
  tauto

theorem sat_imp (M : TopModel X α) (x : X) (φ ψ : Formula α) :
    M.Sat x (φ.imp ψ) ↔ (M.Sat x φ → M.Sat x ψ) := by
  change M.Sat x (.neg (.and φ (.neg ψ))) ↔ _
  simp only [sat_neg, sat_and]
  tauto

theorem sat_iff (M : TopModel X α) (x : X) (φ ψ : Formula α) :
    M.Sat x (φ.iff ψ) ↔ (M.Sat x φ ↔ M.Sat x ψ) := by
  change M.Sat x (.and (φ.imp ψ) (ψ.imp φ)) ↔ _
  simp only [sat_and, sat_imp]
  tauto

theorem sat_diamond (M : TopModel X α) (x : X) (φ : Formula α) :
    M.Sat x φ.diamond ↔ x ∈ closure (M.eval φ) := by
  change M.Sat x (.neg (.box (.neg φ))) ↔ _
  simp only [sat_neg, sat_box, eval, mem_closure_iff_nhds,
    mem_interior_iff_mem_nhds]
  constructor
  · intro h t ht
    by_contra hempty
    apply h
    refine Filter.mem_of_superset ht ?_
    intro y hy hφ
    exact hempty ⟨y, hy, hφ⟩
  · intro h hmem
    obtain ⟨y, hy, hφ⟩ := h _ hmem
    exact hy hφ

theorem sat_tautology (M : TopModel X α) (x : X) {φ : Formula α} (ht : φ.IsTautology) :
    M.Sat x φ := by
  classical
  let v : Formula α → Bool := fun ψ => decide (M.Sat x ψ)
  have hv : v φ = true := ht.apply v
    (fun ψ => by simp [v])
    (fun ψ χ => by simp [v, sat_and])
  exact of_decide_eq_true hv

end TopModel

/-- An Alexandroff (or `S4` Kripke) model `ℳ = (W, ≼, ⟦·⟧)` (`main.tex:349-355`). -/
@[ext]
structure AlexandroffModel (W : Type*) [Preorder W] (α : Type*) where
  /-- Valuation assigning a subset of `W` to each propositional variable. -/
  val : α → Set W

namespace AlexandroffModel

variable {W : Type*} [Preorder W] {α : Type*}

/-- Topological model associated to an Alexandroff model via the upper-set topology
`Topology.WithUpperSet W` (`main.tex:354`). -/
def toTopModel (M : AlexandroffModel W α) : TopModel (WithUpperSet W) α where
  val p := WithUpperSet.ofUpperSet ⁻¹' M.val p

/-- Satisfaction `ℳ, w ⊨ φ` in an Alexandroff model, defined via its Alexandroff topology. -/
def Sat (M : AlexandroffModel W α) (w : W) (φ : Formula α) : Prop :=
  M.toTopModel.Sat (WithUpperSet.toUpperSet w) φ

/-- Semantic denotation `⟦φ⟧ = {w ∈ W | ℳ, w ⊨ φ}`. -/
def eval (M : AlexandroffModel W α) (φ : Formula α) : Set W :=
  {w | M.Sat w φ}

/-- Validity of `φ` in an Alexandroff model `M`. -/
def Valid (M : AlexandroffModel W α) (φ : Formula α) : Prop :=
  ∀ w : W, M.Sat w φ

theorem valid_iff (M : AlexandroffModel W α) (φ : Formula α) :
    M.Valid φ ↔ ∀ w : W, M.Sat w φ := by rfl

@[simp] theorem sat_atom (M : AlexandroffModel W α) (w : W) (p : α) :
    M.Sat w (.atom p) ↔ w ∈ M.val p := by
  simp [Sat, toTopModel]

@[simp] theorem sat_neg (M : AlexandroffModel W α) (w : W) (φ : Formula α) :
    M.Sat w (.neg φ) ↔ ¬ M.Sat w φ := by rfl

theorem sat_and (M : AlexandroffModel W α) (w : W) (φ ψ : Formula α) :
    M.Sat w (.and φ ψ) ↔ M.Sat w φ ∧ M.Sat w ψ := by rfl

theorem sat_or (M : AlexandroffModel W α) (w : W) (φ ψ : Formula α) :
    M.Sat w (φ.or ψ) ↔ M.Sat w φ ∨ M.Sat w ψ :=
  M.toTopModel.sat_or _ φ ψ

theorem sat_imp (M : AlexandroffModel W α) (w : W) (φ ψ : Formula α) :
    M.Sat w (φ.imp ψ) ↔ (M.Sat w φ → M.Sat w ψ) :=
  M.toTopModel.sat_imp _ φ ψ

theorem sat_iff (M : AlexandroffModel W α) (w : W) (φ ψ : Formula α) :
    M.Sat w (φ.iff ψ) ↔ (M.Sat w φ ↔ M.Sat w ψ) :=
  M.toTopModel.sat_iff _ φ ψ

@[simp] theorem mem_eval (M : AlexandroffModel W α) (w : W) (φ : Formula α) :
    w ∈ M.eval φ ↔ M.Sat w φ := by rfl

/-- Kripke semantics of `□ φ` in an Alexandroff model: `w ⊨ □ φ ↔ ∀ v ≥ w, v ⊨ φ`. -/
theorem sat_box (M : AlexandroffModel W α) (w : W) (φ : Formula α) :
    M.Sat w (.box φ) ↔ ∀ v : W, w ≤ v → M.Sat v φ := by
  change WithUpperSet.toUpperSet w ∈ interior {y | M.toTopModel.Sat y φ} ↔ _
  rw [mem_interior_iff_mem_nhds, Topology.IsUpperSet.nhds_eq_principal_Ici, mem_principal]
  constructor
  · intro h v hwv
    exact h (show WithUpperSet.toUpperSet w ≤ WithUpperSet.toUpperSet v from hwv)
  · intro h y hy
    exact h (WithUpperSet.ofUpperSet y) hy

/-- Kripke semantics of `◇ φ` in an Alexandroff model: `w ⊨ ◇ φ ↔ ∃ v ≥ w, v ⊨ φ`. -/
theorem sat_diamond (M : AlexandroffModel W α) (w : W) (φ : Formula α) :
    M.Sat w φ.diamond ↔ ∃ v : W, w ≤ v ∧ M.Sat v φ := by
  change M.Sat w (.neg (.box (.neg φ))) ↔ _
  simp only [sat_neg, sat_box]
  push Not
  rfl

/-- Topological-path semantics of `γ(φ, ψ)` in an Alexandroff model. -/
theorem sat_reach_path (M : AlexandroffModel W α) (w : W) (φ ψ : Formula α) :
    M.Sat w (.reach φ ψ) ↔
      ∃ (v : W) (π : Path (WithUpperSet.toUpperSet w) (WithUpperSet.toUpperSet v)),
        M.Sat v ψ ∧
        ∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 →
          M.Sat (WithUpperSet.ofUpperSet (π t)) φ := by
  rfl

/-- Order isomorphisms preserving valuations preserve satisfaction of all `ℒ_γ`-formulas. -/
theorem sat_of_orderIso {W' : Type*} [Preorder W']
    (M : AlexandroffModel W α) (M' : AlexandroffModel W' α)
    (e : W ≃o W') (hval : ∀ p w, w ∈ M.val p ↔ e w ∈ M'.val p) :
    ∀ (φ : Formula α) (w : W), M.Sat w φ ↔ M'.Sat (e w) φ := by
  let eh : WithUpperSet W ≃ₜ WithUpperSet W' :=
    { toFun := WithUpperSet.toUpperSet ∘ e ∘ WithUpperSet.ofUpperSet
      invFun := WithUpperSet.toUpperSet ∘ e.symm ∘ WithUpperSet.ofUpperSet
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun :=
        Topology.IsUpperSet.monotone_iff_continuous.1 fun a b hab => e.monotone hab
      continuous_invFun :=
        Topology.IsUpperSet.monotone_iff_continuous.1 fun a b hab => e.symm.monotone hab }
  intro φ
  induction φ with
  | atom p =>
    intro w
    simpa [sat_atom] using hval p w
  | neg φ ih =>
    intro w
    simp [sat_neg, ih]
  | and φ ψ ih₁ ih₂ =>
    intro w
    simp [sat_and, ih₁, ih₂]
  | box φ ih =>
    intro w
    simp only [sat_box]
    constructor
    · intro h v' hwv'
      have := h (e.symm v') (by simpa using e.symm.monotone hwv')
      simpa [ih] using this
    · intro h v hwv
      exact (ih v).2 (h (e v) (e.monotone hwv))
  | reach φ ψ ih₁ ih₂ =>
    intro w
    simp only [sat_reach_path]
    constructor
    · rintro ⟨v, π, hv, hπ⟩
      refine ⟨e v, π.map eh.continuous, (ih₂ v).1 hv, fun t ht0 ht1 => ?_⟩
      exact (ih₁ (WithUpperSet.ofUpperSet (π t))).1 (hπ t ht0 ht1)
    · rintro ⟨v', π', hv', hπ'⟩
      refine ⟨e.symm v',
        (π'.map eh.symm.continuous).cast (by simp [eh]) (by simp [eh]),
        (ih₂ (e.symm v')).2 (by simpa using hv'), fun t ht0 ht1 => ?_⟩
      exact (ih₁ (e.symm (WithUpperSet.ofUpperSet (π' t)))).2 (by simpa using hπ' t ht0 ht1)

end AlexandroffModel

/-- The reachability relation `R^S` on a preorder `(W, ≼)` through a subset `S ⊆ W`,
generalizing `R^φ` (`main.tex:361-368`) to an arbitrary predicate `S`. -/
inductive PreorderReachRel {W : Type*} [Preorder W] (S : Set W) : W → W → Prop where
  /-- Base step: `w ≼ u ≽ v` for some `u ∈ S`. -/
  | base {w u v : W} : u ∈ S → w ≤ u → v ≤ u → PreorderReachRel S w v
  /-- Transitive step through `u ∈ S`. -/
  | trans {w u v : W} : u ∈ S → PreorderReachRel S w u → PreorderReachRel S u v →
      PreorderReachRel S w v

namespace PreorderReachRel

variable {W : Type*} [Preorder W] {S T : Set W} {w u v : W}

/-- `PreorderReachRel S` is symmetric (`main.tex:710`). -/
theorem symm (h : PreorderReachRel S w v) : PreorderReachRel S v w := by
  induction h with
  | base hu hwu hvu => exact .base hu hvu hwu
  | trans hu _ _ ih₁ ih₂ => exact .trans hu ih₂ ih₁

/-- `PreorderReachRel` is monotone in the intermediate subset `S`. -/
theorem mono (hST : S ⊆ T) (h : PreorderReachRel S w v) : PreorderReachRel T w v := by
  induction h with
  | base hu hwu hvu => exact .base (hST hu) hwu hvu
  | trans hu _ _ ih₁ ih₂ => exact .trans (hST hu) ih₁ ih₂

end PreorderReachRel

/-- The reachability relation `R^φ` on an Alexandroff model (`main.tex:361-368`). -/
def AlexandroffModel.ReachRel {W : Type*} [Preorder W] {α : Type*}
    (M : AlexandroffModel W α) (φ : Formula α) : W → W → Prop :=
  PreorderReachRel (M.eval φ)

theorem AlexandroffModel.reachRel_iff_preorderReachRel {W : Type*} [Preorder W] {α : Type*}
    (M : AlexandroffModel W α) (φ : Formula α) (w v : W) :
    M.ReachRel φ w v ↔ PreorderReachRel (M.eval φ) w v := by rfl

/-- An up-down path `(w_0, ..., w_{2j})` from `w` to `v` in a preorder `(W, ≼)`
(`main.tex:372-376`), with `j > 0`, `w_0 ≼ w_1`, `w_{2j-1} ≽ w_{2j}`, and strict interior
alternation `w_{2i-1} ≻ w_{2i} ≺ w_{2i+1}` for `0 < i < j`. -/
@[ext]
structure UpDownPath {W : Type*} [Preorder W] (w v : W) where
  /-- Half-length `j > 0`; the path has `2 * j + 1` vertices indexed by `Fin (2 * j + 1)`. -/
  halfLen : ℕ
  /-- Positivity of the half-length `j > 0`. -/
  halfLen_pos : 0 < halfLen
  /-- Vertex sequence `(w_0, ..., w_{2j})`. -/
  pts : Fin (2 * halfLen + 1) → W
  /-- Initial endpoint `w_0 = w`. -/
  start_eq : pts ⟨0, by omega⟩ = w
  /-- Terminal endpoint `w_{2j} = v`. -/
  end_eq : pts ⟨2 * halfLen, by omega⟩ = v
  /-- First step goes up: `w_0 ≼ w_1`. -/
  first_le : pts ⟨0, by omega⟩ ≤ pts ⟨1, by omega⟩
  /-- Last step goes down: `w_{2j} ≼ w_{2j - 1}`. -/
  last_le : pts ⟨2 * halfLen, by omega⟩ ≤ pts ⟨2 * halfLen - 1, by omega⟩
  /-- Interior odd-to-even step goes strictly down: `w_{2i} ≺ w_{2i - 1}` for `0 < i < j`. -/
  step_down : ∀ i : ℕ, (hi0 : 0 < i) → (hij : i < halfLen) →
    pts ⟨2 * i, by omega⟩ < pts ⟨2 * i - 1, by omega⟩
  /-- Interior even-to-odd step goes strictly up: `w_{2i} ≺ w_{2i + 1}` for `0 < i < j`. -/
  step_up : ∀ i : ℕ, (hi0 : 0 < i) → (hij : i < halfLen) →
    pts ⟨2 * i, by omega⟩ < pts ⟨2 * i + 1, by omega⟩

namespace UpDownPath

variable {W : Type*} [Preorder W] {w v : W}

/-- The set of strict interior vertices `{w_1, ..., w_{2j - 1}}` of an up-down path. -/
def interiorSet (p : UpDownPath w v) : Set W :=
  {x | ∃ i : Fin (2 * p.halfLen + 1), 0 < i.1 ∧ i.1 < 2 * p.halfLen ∧ p.pts i = x}

theorem mem_interiorSet_iff (p : UpDownPath w v) (x : W) :
    x ∈ p.interiorSet ↔
      ∃ i : Fin (2 * p.halfLen + 1), 0 < i.1 ∧ i.1 < 2 * p.halfLen ∧ p.pts i = x := by
  rfl

/-- Construct a length-2 up-down path `(w, u, v)` from `w ≤ u` and `v ≤ u`. -/
def single {u : W} (hwu : w ≤ u) (hvu : v ≤ u) : UpDownPath w v where
  halfLen := 1
  halfLen_pos := by omega
  pts
    | ⟨0, _⟩ => w
    | ⟨1, _⟩ => u
    | ⟨2, _⟩ => v
  start_eq := rfl
  end_eq := rfl
  first_le := hwu
  last_le := hvu
  step_down i hi0 hij := by omega
  step_up i hi0 hij := by omega

theorem single_pts_one {u : W} (hwu : w ≤ u) (hvu : v ≤ u) :
    (single hwu hvu).pts ⟨1, by have := (single hwu hvu).halfLen_pos; omega⟩ = u := by
  rfl

theorem interiorSet_single {u : W} (hwu : w ≤ u) (hvu : v ≤ u) :
    (single hwu hvu).interiorSet = {u} := by
  ext x
  rw [mem_interiorSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, hi0, hi1, rfl⟩
    change 0 < i at hi0
    change i < 2 * 1 at hi1
    have hi_eq : i = 1 := by omega
    subst hi_eq
    rfl
  · rintro rfl
    exact ⟨⟨1, by change 1 < 2 * 1 + 1; omega⟩, by dsimp; omega, by change 1 < 2 * 1; omega, rfl⟩

/-- All interior vertices of `p` belong to `S`. -/
def InteriorIn (p : UpDownPath w v) (S : Set W) : Prop :=
  ∀ i : Fin (2 * p.halfLen + 1), 0 < i.1 → i.1 < 2 * p.halfLen → p.pts i ∈ S

theorem interiorIn_iff_forall (p : UpDownPath w v) (S : Set W) :
    p.InteriorIn S ↔
      ∀ i : Fin (2 * p.halfLen + 1), 0 < i.1 → i.1 < 2 * p.halfLen → p.pts i ∈ S := by rfl

theorem interiorIn_iff_subset (p : UpDownPath w v) (S : Set W) :
    p.InteriorIn S ↔ p.interiorSet ⊆ S := by
  constructor
  · rintro h x ⟨i, hi0, hi1, rfl⟩
    exact h i hi0 hi1
  · intro h i hi0 hi1
    exact h ⟨i, hi0, hi1, rfl⟩

/-- Every step from an even index `2k` (`k < j`) to `2k + 1` is `≤`. -/
theorem even_le_succ (p : UpDownPath w v) {k : ℕ} (hk : k < p.halfLen) :
    p.pts ⟨2 * k, by omega⟩ ≤ p.pts ⟨2 * k + 1, by omega⟩ := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact p.first_le
  · exact (p.step_up k hkpos hk).le

/-- Every step from an even index `2k` (`0 < k ≤ j`) to `2k - 1` is `≤`. -/
theorem even_le_pred (p : UpDownPath w v) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ p.halfLen) :
    p.pts ⟨2 * k, by omega⟩ ≤ p.pts ⟨2 * k - 1, by omega⟩ := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact p.last_le
  · exact (p.step_down k hk0 hlt).le

end UpDownPath

/-! ### Equivalence of `R^S`, up-down paths, and topological paths (Lemma `lemmUDR`) -/

section UpDownEquiv

variable {W : Type*} [Preorder W]

/-- Internal helper: weak up-down chain of length `j ≥ 1` with peaks and valleys in `S`. -/
private structure WeakZigzag (S : Set W) (w v : W) (j : ℕ) where
  j_pos : 0 < j
  peaks : Fin j → W
  valleys : Fin (j + 1) → W
  start_eq : valleys ⟨0, by omega⟩ = w
  end_eq : valleys ⟨j, by omega⟩ = v
  peaks_mem : ∀ i : Fin j, peaks i ∈ S
  valleys_mem : ∀ i : Fin (j + 1), 0 < i.1 → i.1 < j → valleys i ∈ S
  left_le : ∀ i : Fin j, valleys ⟨i.1, by omega⟩ ≤ peaks i
  right_le : ∀ i : Fin j, valleys ⟨i.1 + 1, by omega⟩ ≤ peaks i

private lemma weakZigzag_of_reach {S : Set W} {w v : W} (h : PreorderReachRel S w v) :
    ∃ j, Nonempty (WeakZigzag S w v j) := by
  induction h with
  | @base w u v hu hwu hvu =>
    refine ⟨1, ⟨{
      j_pos := by omega
      peaks := fun _ => u
      valleys := fun i => if i.1 = 0 then w else v
      start_eq := by simp
      end_eq := by simp
      peaks_mem := fun _ => hu
      valleys_mem := fun i hi0 hi1 => by omega
      left_le := fun i => by
        have hi : i.1 = 0 := by omega
        simpa [hi] using hwu
      right_le := fun i => by
        have hi : i.1 = 0 := by omega
        simpa [hi] using hvu }⟩⟩
  | @trans w u v hu _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨j₁, ⟨z₁⟩⟩
    rcases ih₂ with ⟨j₂, ⟨z₂⟩⟩
    refine ⟨j₁ + j₂, ⟨{
      j_pos := by have := z₁.j_pos; omega
      peaks := fun i =>
        if hi : i.1 < j₁ then z₁.peaks ⟨i.1, hi⟩ else z₂.peaks ⟨i.1 - j₁, by omega⟩
      valleys := fun i =>
        if hi : i.1 ≤ j₁ then z₁.valleys ⟨i.1, by omega⟩ else z₂.valleys ⟨i.1 - j₁, by omega⟩
      start_eq := by
        simp only [Nat.zero_le, ↓reduceDIte]
        exact z₁.start_eq
      end_eq := by
        have hj₂ : 0 < j₂ := z₂.j_pos
        have hnot : ¬ (j₁ + j₂ ≤ j₁) := by omega
        simp only [hnot, ↓reduceDIte]
        convert z₂.end_eq using 2
        ext; dsimp; omega
      peaks_mem := fun i => by
        by_cases hi : i.1 < j₁
        · simp [hi, z₁.peaks_mem]
        · simp [hi, z₂.peaks_mem]
      valleys_mem := fun i hi0 hi1 => by
        by_cases hi : i.1 < j₁
        · have hle : i.1 ≤ j₁ := by omega
          simp only [hle, ↓reduceDIte]
          exact z₁.valleys_mem ⟨i.1, by omega⟩ hi0 hi
        · by_cases heq : i.1 = j₁
          · have hle : i.1 ≤ j₁ := by omega
            simp only [hle, ↓reduceDIte]
            have : z₁.valleys ⟨i.1, by omega⟩ = u := by
              convert z₁.end_eq using 2
              ext; exact heq
            rw [this]
            exact hu
          · have hnot : ¬ (i.1 ≤ j₁) := by omega
            simp only [hnot, ↓reduceDIte]
            exact z₂.valleys_mem ⟨i.1 - j₁, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      left_le := fun i => by
        by_cases hi : i.1 < j₁
        · have hle : i.1 ≤ j₁ := by omega
          simp only [hi, hle, ↓reduceDIte]
          exact z₁.left_le ⟨i.1, hi⟩
        · by_cases heq : i.1 = j₁
          · have hle : i.1 ≤ j₁ := by omega
            simp only [hi, hle, ↓reduceDIte]
            have h1 : z₁.valleys ⟨i.1, by omega⟩ = u := by
              convert z₁.end_eq using 2; ext; exact heq
            have h2 : z₂.valleys ⟨0, by omega⟩ = u := z₂.start_eq
            have h3 : z₂.valleys ⟨0, by omega⟩ ≤ z₂.peaks ⟨i.1 - j₁, by omega⟩ := by
              convert z₂.left_le ⟨0, z₂.j_pos⟩ using 2
              ext; dsimp; omega
            exact le_of_eq_of_le (h1.trans h2.symm) h3
          · have hnot : ¬ (i.1 ≤ j₁) := by omega
            simp only [hi, hnot, ↓reduceDIte]
            exact z₂.left_le ⟨i.1 - j₁, by omega⟩
      right_le := fun i => by
        by_cases hi : i.1 < j₁
        · have hle : i.1 + 1 ≤ j₁ := by omega
          simp only [hi, hle, ↓reduceDIte]
          exact z₁.right_le ⟨i.1, hi⟩
        · have hnot : ¬ (i.1 + 1 ≤ j₁) := by omega
          simp only [hi, hnot, ↓reduceDIte]
          convert z₂.right_le ⟨i.1 - j₁, by omega⟩ using 2
          ext; dsimp; omega }⟩⟩

/-- Delete `(peaks (k-1), valleys k)` when `peaks (k-1) ≤ valleys k`, shrinking `j` by 1. -/
private def WeakZigzag.shrinkLeft {S : Set W} {w v : W} {j : ℕ}
    (z : WeakZigzag S w v j) {k : ℕ} (hk0 : 0 < k) (hkj : k < j)
    (hle : z.peaks ⟨k - 1, by omega⟩ ≤ z.valleys ⟨k, by omega⟩) :
    WeakZigzag S w v (j - 1) where
  j_pos := by omega
  peaks := fun i =>
    if hi : i.1 < k - 1 then z.peaks ⟨i.1, by omega⟩ else z.peaks ⟨i.1 + 1, by omega⟩
  valleys := fun i =>
    if hi : i.1 < k then z.valleys ⟨i.1, by omega⟩ else z.valleys ⟨i.1 + 1, by omega⟩
  start_eq := by
    simp only [hk0, ↓reduceDIte]
    exact z.start_eq
  end_eq := by
    have hnot : ¬ (j - 1 < k) := by omega
    simp only [hnot, ↓reduceDIte]
    convert z.end_eq using 2
    ext; dsimp; omega
  peaks_mem := fun i => by
    by_cases hi : i.1 < k - 1 <;> simp [hi, z.peaks_mem]
  valleys_mem := fun i hi0 hi1 => by
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceDIte]
      exact z.valleys_mem ⟨i.1, by omega⟩ hi0 (by dsimp; omega)
    · simp only [hi, ↓reduceDIte]
      exact z.valleys_mem ⟨i.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  left_le := fun i => by
    by_cases hi : i.1 < k - 1
    · have hik : i.1 < k := by omega
      simp only [hi, hik, ↓reduceDIte]
      exact z.left_le ⟨i.1, by omega⟩
    · by_cases heq : i.1 = k - 1
      · have hik : i.1 < k := by omega
        simp only [hi, hik, ↓reduceDIte]
        have h1 : z.valleys ⟨i.1, by omega⟩ ≤ z.peaks ⟨k - 1, by omega⟩ := by
          convert z.left_le ⟨k - 1, by omega⟩ using 2; ext; dsimp; omega
        have h2 : z.valleys ⟨k, by omega⟩ ≤ z.peaks ⟨i.1 + 1, by omega⟩ := by
          convert z.left_le ⟨k, hkj⟩ using 2
          ext; dsimp; omega
        exact h1.trans (hle.trans h2)
      · have hnot : ¬ (i.1 < k) := by omega
        simp only [hi, hnot, ↓reduceDIte]
        exact z.left_le ⟨i.1 + 1, by omega⟩
  right_le := fun i => by
    by_cases hi : i.1 < k - 1
    · have hik : i.1 + 1 < k := by omega
      simp only [hi, hik, ↓reduceDIte]
      exact z.right_le ⟨i.1, by omega⟩
    · have hnot : ¬ (i.1 + 1 < k) := by omega
      simp only [hi, hnot, ↓reduceDIte]
      exact z.right_le ⟨i.1 + 1, by omega⟩

/-- Delete `(valleys k, peaks k)` when `peaks k ≤ valleys k`, shrinking `j` by 1. -/
private def WeakZigzag.shrinkRight {S : Set W} {w v : W} {j : ℕ}
    (z : WeakZigzag S w v j) {k : ℕ} (hk0 : 0 < k) (hkj : k < j)
    (hle : z.peaks ⟨k, hkj⟩ ≤ z.valleys ⟨k, by omega⟩) :
    WeakZigzag S w v (j - 1) where
  j_pos := by omega
  peaks := fun i =>
    if hi : i.1 < k then z.peaks ⟨i.1, by omega⟩ else z.peaks ⟨i.1 + 1, by omega⟩
  valleys := fun i =>
    if hi : i.1 < k then z.valleys ⟨i.1, by omega⟩ else z.valleys ⟨i.1 + 1, by omega⟩
  start_eq := by
    simp only [hk0, ↓reduceDIte]
    exact z.start_eq
  end_eq := by
    have hnot : ¬ (j - 1 < k) := by omega
    simp only [hnot, ↓reduceDIte]
    convert z.end_eq using 2
    ext; dsimp; omega
  peaks_mem := fun i => by
    by_cases hi : i.1 < k <;> simp [hi, z.peaks_mem]
  valleys_mem := fun i hi0 hi1 => by
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceDIte]
      exact z.valleys_mem ⟨i.1, by omega⟩ hi0 (by dsimp; omega)
    · simp only [hi, ↓reduceDIte]
      exact z.valleys_mem ⟨i.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  left_le := fun i => by
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceDIte]
      exact z.left_le ⟨i.1, by omega⟩
    · simp only [hi, ↓reduceDIte]
      exact z.left_le ⟨i.1 + 1, by omega⟩
  right_le := fun i => by
    by_cases hi : i.1 < k
    · by_cases heq : i.1 + 1 = k
      · have hnot : ¬ (i.1 + 1 < k) := by omega
        simp only [hi, hnot, ↓reduceDIte]
        have h1 : z.valleys ⟨i.1 + 1 + 1, by omega⟩ ≤ z.peaks ⟨k, hkj⟩ := by
          convert z.right_le ⟨k, hkj⟩ using 2; ext; dsimp; omega
        have h2 : z.valleys ⟨k, by omega⟩ ≤ z.peaks ⟨i.1, by omega⟩ := by
          convert z.right_le ⟨i.1, by omega⟩ using 2; ext; dsimp; omega
        exact h1.trans (hle.trans h2)
      · have hik : i.1 + 1 < k := by omega
        simp only [hi, hik, ↓reduceDIte]
        exact z.right_le ⟨i.1, by omega⟩
    · have hnot : ¬ (i.1 + 1 < k) := by omega
      simp only [hi, hnot, ↓reduceDIte]
      exact z.right_le ⟨i.1 + 1, by omega⟩

/-- Equivalence (1) ↔ (2) of Lemma `lemmUDR` (`main.tex:381-392`) for arbitrary preorders. -/
theorem preorderReachRel_iff_exists_upDownPath {S : Set W} {w v : W} :
    PreorderReachRel S w v ↔ ∃ p : UpDownPath w v, p.InteriorIn S := by
  classical
  constructor
  · intro hreach
    have hex : ∃ j, Nonempty (WeakZigzag S w v j) := weakZigzag_of_reach hreach
    let j := Nat.find hex
    have hmin : ∀ m < j, ¬ Nonempty (WeakZigzag S w v m) := fun m hm => Nat.find_min hex hm
    obtain ⟨z⟩ := Nat.find_spec hex
    let pts : Fin (2 * j + 1) → W := fun i =>
      if h : i.1 % 2 = 0 then z.valleys ⟨i.1 / 2, by omega⟩ else z.peaks ⟨i.1 / 2, by omega⟩
    have hpt_even : ∀ (k : ℕ) (hk : 2 * k < 2 * j + 1),
        pts ⟨2 * k, hk⟩ = z.valleys ⟨k, by omega⟩ := fun k hk => by
      simp [pts]
    have hpt_odd : ∀ (k : ℕ) (hk : 2 * k + 1 < 2 * j + 1),
        pts ⟨2 * k + 1, hk⟩ = z.peaks ⟨k, by omega⟩ := fun k hk => by
      simp only [pts, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    have hj_pos : 0 < j := z.j_pos
    refine ⟨{
      halfLen := j
      halfLen_pos := hj_pos
      pts := pts
      start_eq := by simpa using (hpt_even 0 (by omega)).trans z.start_eq
      end_eq := (hpt_even j (by omega)).trans z.end_eq
      first_le := by
        rw [show (⟨0, by omega⟩ : Fin (2 * j + 1)) = ⟨2 * 0, by omega⟩ from rfl, hpt_even 0,
          show (⟨1, by omega⟩ : Fin (2 * j + 1)) = ⟨2 * 0 + 1, by omega⟩ from rfl, hpt_odd 0]
        exact z.left_le ⟨0, hj_pos⟩
      last_le := by
        rw [hpt_even j]
        have hidx : (⟨2 * j - 1, by omega⟩ : Fin (2 * j + 1)) =
            ⟨2 * (j - 1) + 1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx, hpt_odd (j - 1)]
        convert z.right_le ⟨j - 1, by omega⟩ using 2
        ext; dsimp; omega
      step_down := fun i hi0 hij => by
        rw [hpt_even i]
        have hidx : (⟨2 * i - 1, by omega⟩ : Fin (2 * j + 1)) =
            ⟨2 * (i - 1) + 1, by omega⟩ := by ext; dsimp; omega
        rw [hidx, hpt_odd (i - 1), lt_iff_le_not_ge]
        refine ⟨?_, fun hge => hmin (j - 1) (by omega) ⟨z.shrinkLeft hi0 hij hge⟩⟩
        convert z.right_le ⟨i - 1, by omega⟩ using 2
        ext; dsimp; omega
      step_up := fun i hi0 hij => by
        rw [hpt_even i, hpt_odd i, lt_iff_le_not_ge]
        exact ⟨z.left_le ⟨i, hij⟩,
          fun hge => hmin (j - 1) (by omega) ⟨z.shrinkRight hi0 hij hge⟩⟩ }, ?_⟩
    intro i hi0 hi1
    dsimp only at hi1
    dsimp only [pts]
    by_cases hpar : i.1 % 2 = 0
    · simp only [hpar, ↓reduceDIte]
      exact z.valleys_mem ⟨i.1 / 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · simp only [hpar, ↓reduceDIte]
      exact z.peaks_mem ⟨i.1 / 2, by omega⟩
  · rintro ⟨p, hp⟩
    have hseg : ∀ (m : ℕ) (hm0 : 0 < m) (hm : m ≤ p.halfLen),
        PreorderReachRel S w (p.pts ⟨2 * m, by omega⟩) := by
      intro m
      induction m with
      | zero => intro hm0; omega
      | succ k ih =>
        intro _ hkj
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have h1 : w ≤ p.pts ⟨1, by omega⟩ := le_of_eq_of_le p.start_eq.symm p.first_le
          refine .base (hp ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) h1 ?_
          exact p.even_le_pred (by omega) hkj
        · have hprev := ih hkpos (by omega)
          have hstep : PreorderReachRel S
              (p.pts ⟨2 * k, by omega⟩) (p.pts ⟨2 * (k + 1), by omega⟩) := by
            refine .base (hp ⟨2 * k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
              (p.even_le_succ (by omega)) ?_
            convert p.even_le_pred (k := k + 1) (by omega) hkj using 2
            ext; dsimp; omega
          exact .trans (hp ⟨2 * k, by omega⟩ (by dsimp; omega) (by dsimp; omega)) hprev hstep
    have hfin := hseg p.halfLen p.halfLen_pos le_rfl
    rwa [p.end_eq] at hfin

/-- Equivalence (2) ↔ (3) of Lemma `lemmUDR` (`main.tex:381-408`) for arbitrary preorders. -/
theorem exists_upDownPath_iff_exists_topPath {S : Set W} {w v : W} :
    (∃ p : UpDownPath w v, p.InteriorIn S) ↔
      ∃ π : Path (WithUpperSet.toUpperSet w) (WithUpperSet.toUpperSet v),
        ∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 →
          WithUpperSet.ofUpperSet (π t) ∈ S := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    let j : ℕ := p.halfLen
    have hjpos : 0 < j := p.halfLen_pos
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hjpos
    let f : unitInterval → WithUpperSet W := fun t =>
      let n : ℕ := Nat.floor ((t : ℝ) * (j : ℝ))
      if h : (t : ℝ) * (j : ℝ) = (n : ℝ) then
        WithUpperSet.toUpperSet (p.pts ⟨2 * min n j, by omega⟩)
      else
        WithUpperSet.toUpperSet (p.pts ⟨2 * min n (j - 1) + 1, by omega⟩)
    have hf_eq : ∀ (s : unitInterval) (k : ℕ) (hk : k ≤ j),
        (s : ℝ) * (j : ℝ) = (k : ℝ) →
        f s = WithUpperSet.toUpperSet (p.pts ⟨2 * k, by omega⟩) := by
      intro s k hk hsk
      have hfl : Nat.floor ((s : ℝ) * (j : ℝ)) = k := by rw [hsk, Nat.floor_natCast]
      dsimp only [f]
      rw [dite_eq_left (by rw [hfl, hsk])]
      congr 2; ext; dsimp; omega
    have hf_ne : ∀ (s : unitInterval) (k : ℕ) (hk : k < j),
        (k : ℝ) < (s : ℝ) * (j : ℝ) → (s : ℝ) * (j : ℝ) < (k : ℝ) + 1 →
        f s = WithUpperSet.toUpperSet (p.pts ⟨2 * k + 1, by omega⟩) := by
      intro s k hk hlo hhi
      have hfl : Nat.floor ((s : ℝ) * (j : ℝ)) = k :=
        (Nat.floor_eq_iff (mul_nonneg s.2.1 hjR.le)).2 ⟨hlo.le, hhi⟩
      dsimp only [f]
      rw [dite_eq_right (by rw [hfl]; exact ne_of_gt hlo)]
      congr 2; ext; dsimp; omega
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro t
      rw [ContinuousAt, Topology.IsUpperSet.nhds_eq_principal_Ici (f t), Filter.tendsto_principal]
      set n : ℕ := Nat.floor ((t : ℝ) * (j : ℝ))
      have ht0 : 0 ≤ (t : ℝ) * (j : ℝ) := mul_nonneg t.2.1 hjR.le
      have ht1 : (t : ℝ) * (j : ℝ) ≤ (j : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right t.2.2 hjR.le
      have hn_le_val : (n : ℝ) ≤ (t : ℝ) * (j : ℝ) := Nat.floor_le ht0
      have hval_lt : (t : ℝ) * (j : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hn_le_j : n ≤ j := by exact_mod_cast hn_le_val.trans ht1
      by_cases heq : (t : ℝ) * (j : ℝ) = (n : ℝ)
      · have hopen : IsOpen {s : unitInterval |
            ((n : ℝ) - 1) < (s : ℝ) * (j : ℝ) ∧ (s : ℝ) * (j : ℝ) < (n : ℝ) + 1} :=
          (isOpen_lt continuous_const (continuous_subtype_val.mul continuous_const)).inter
            (isOpen_lt (continuous_subtype_val.mul continuous_const) continuous_const)
        have hmem : t ∈ {s : unitInterval |
            ((n : ℝ) - 1) < (s : ℝ) * (j : ℝ) ∧ (s : ℝ) * (j : ℝ) < (n : ℝ) + 1} :=
          ⟨by linarith, by linarith⟩
        filter_upwards [hopen.mem_nhds hmem] with s ⟨hs1, hs2⟩
        change f t ≤ f s
        rw [hf_eq t n hn_le_j heq]
        have hs0 : 0 ≤ (s : ℝ) * (j : ℝ) := mul_nonneg s.2.1 hjR.le
        have hsj : (s : ℝ) * (j : ℝ) ≤ (j : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right s.2.2 hjR.le
        rcases lt_trichotomy ((s : ℝ) * (j : ℝ)) (n : ℝ) with hlt | hseq | hgt
        · have hn0 : 0 < n := by
            by_contra h0
            have hn_zero : n = 0 := by omega
            rw [hn_zero, Nat.cast_zero] at hlt
            linarith
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub hn0, Nat.cast_one]
          rw [hf_ne s (n - 1) (by omega) (by linarith) (by linarith),
            WithUpperSet.toUpperSet_le_iff]
          convert p.even_le_pred hn0 hn_le_j using 2
          ext; dsimp; omega
        · rw [hf_eq s n hn_le_j hseq]
        · have hnj : n < j := by exact_mod_cast hgt.trans_le hsj
          rw [hf_ne s n hnj hgt hs2, WithUpperSet.toUpperSet_le_iff]
          exact p.even_le_succ hnj
      · have hgt : (n : ℝ) < (t : ℝ) * (j : ℝ) := lt_of_le_of_ne hn_le_val (Ne.symm heq)
        have hnj : n < j := by exact_mod_cast hgt.trans_le ht1
        have hopen : IsOpen {s : unitInterval |
            (n : ℝ) < (s : ℝ) * (j : ℝ) ∧ (s : ℝ) * (j : ℝ) < (n : ℝ) + 1} :=
          (isOpen_lt continuous_const (continuous_subtype_val.mul continuous_const)).inter
            (isOpen_lt (continuous_subtype_val.mul continuous_const) continuous_const)
        filter_upwards [hopen.mem_nhds ⟨hgt, hval_lt⟩] with s ⟨hs1, hs2⟩
        change f t ≤ f s
        rw [hf_ne t n hnj hgt hval_lt, hf_ne s n hnj hs1 hs2]
    refine ⟨{
      toFun := f
      continuous_toFun := hf_cont
      source' := by
        have hf0 := hf_eq 0 0 (Nat.zero_le j) (by change (0 : ℝ) * (j : ℝ) = (0 : ℕ); simp)
        exact hf0.trans (congrArg WithUpperSet.toUpperSet p.start_eq)
      target' := by
        have hf1 := hf_eq 1 j le_rfl (by change (1 : ℝ) * (j : ℝ) = (j : ℕ); simp)
        exact hf1.trans (congrArg WithUpperSet.toUpperSet p.end_eq) }, ?_⟩
    intro t ht0 ht1
    change WithUpperSet.ofUpperSet (f t) ∈ S
    set n : ℕ := Nat.floor ((t : ℝ) * (j : ℝ))
    have hmul0 : 0 < (t : ℝ) * (j : ℝ) := mul_pos ht0 hjR
    have hmul1 : (t : ℝ) * (j : ℝ) < (j : ℝ) := by
      simpa using mul_lt_mul_of_pos_right ht1 hjR
    have hn_le : (n : ℝ) ≤ (t : ℝ) * (j : ℝ) := Nat.floor_le hmul0.le
    have hval_lt : (t : ℝ) * (j : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnj : n < j := by exact_mod_cast hn_le.trans_lt hmul1
    by_cases heq : (t : ℝ) * (j : ℝ) = (n : ℝ)
    · have hn0 : 0 < n := by
        by_contra h0
        have hn_zero : n = 0 := by omega
        rw [hn_zero, Nat.cast_zero] at heq
        linarith
      rw [hf_eq t n hnj.le heq, WithUpperSet.ofUpperSet_toUpperSet]
      exact hp ⟨2 * n, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · have hgt : (n : ℝ) < (t : ℝ) * (j : ℝ) := lt_of_le_of_ne hn_le (Ne.symm heq)
      rw [hf_ne t n hnj hgt hval_lt, WithUpperSet.ofUpperSet_toUpperSet]
      exact hp ⟨2 * n + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  · rintro ⟨π, hπ⟩
    rw [← preorderReachRel_iff_exists_upDownPath]
    let I : Set unitInterval := Set.Ioo (0 : unitInterval) 1
    have hI_conn : IsPreconnected I := isPreconnected_Ioo
    have hhalf : (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ : unitInterval) ∈ I := by
      constructor <;> exact Subtype.mk_lt_mk.2 (by norm_num)
    let A : Set W := WithUpperSet.ofUpperSet '' (π '' I)
    have hAS : A ⊆ S := by
      rintro x ⟨_, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
      exact hπ t (Subtype.mk_lt_mk.1 ht0) (Subtype.mk_lt_mk.1 ht1)
    have h0_cl : (0 : unitInterval) ∈ closure I := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℝ := min (1 / 2) (ε / 2)
      have hr0 : 0 < r := lt_min (by norm_num) (half_pos hε)
      have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨⟨r, hr0.le, hr1.le⟩, ⟨Subtype.mk_lt_mk.2 hr0, Subtype.mk_lt_mk.2 hr1⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      change |0 - r| < ε
      rw [zero_sub, abs_neg, abs_of_pos hr0]
      exact (min_le_right _ _).trans_lt (half_lt_self hε)
    have h1_cl : (1 : unitInterval) ∈ closure I := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℝ := max (1 / 2) (1 - ε / 2)
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
      refine ⟨⟨r, hr0.le, hr1.le⟩, ⟨Subtype.mk_lt_mk.2 hr0, Subtype.mk_lt_mk.2 hr1⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      change |1 - r| < ε
      rw [abs_of_pos (sub_pos.2 hr1)]
      have hge : 1 - ε / 2 ≤ r := le_max_right _ _
      linarith
    have hw_cl : WithUpperSet.toUpperSet w ∈ closure (π '' I) := by
      have := image_closure_subset_closure_image π.continuous ⟨0, h0_cl, π.source⟩
      exact this
    have hv_cl : WithUpperSet.toUpperSet v ∈ closure (π '' I) := by
      have := image_closure_subset_closure_image π.continuous ⟨1, h1_cl, π.target⟩
      exact this
    rw [Topology.IsUpperSet.closure_eq_lowerClosure] at hw_cl hv_cl
    obtain ⟨x₀, hx₀, hwx₀⟩ := hw_cl
    obtain ⟨x₁, hx₁, hvx₁⟩ := hv_cl
    let w₁ : W := WithUpperSet.ofUpperSet x₀
    let v₁ : W := WithUpperSet.ofUpperSet x₁
    have hw₁A : w₁ ∈ A := ⟨x₀, hx₀, rfl⟩
    have hv₁A : v₁ ∈ A := ⟨x₁, hx₁, rfl⟩
    have hww₁ : w ≤ w₁ := hwx₀
    have hvv₁ : v ≤ v₁ := hvx₁
    -- Connectedness of `π '' I` forces `PreorderReachRel A w₁ v₁`.
    let U₁ : Set (WithUpperSet W) :=
      {y | ∃ a ∈ A, PreorderReachRel A w₁ a ∧ a ≤ WithUpperSet.ofUpperSet y}
    let U₂ : Set (WithUpperSet W) :=
      {y | ∃ a ∈ A, ¬ PreorderReachRel A w₁ a ∧ a ≤ WithUpperSet.ofUpperSet y}
    have hU₁_open : IsOpen U₁ := by
      rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
      rintro x y hxy ⟨a, haA, hwa, hax⟩
      exact ⟨a, haA, hwa, hax.trans hxy⟩
    have hU₂_open : IsOpen U₂ := by
      rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
      rintro x y hxy ⟨a, haA, hwa, hax⟩
      exact ⟨a, haA, hwa, hax.trans hxy⟩
    have hcover : π '' I ⊆ U₁ ∪ U₂ := by
      intro y hy
      by_cases hr : PreorderReachRel A w₁ (WithUpperSet.ofUpperSet y)
      · exact Or.inl ⟨WithUpperSet.ofUpperSet y, ⟨y, hy, rfl⟩, hr, le_rfl⟩
      · exact Or.inr ⟨WithUpperSet.ofUpperSet y, ⟨y, hy, rfl⟩, hr, le_rfl⟩
    have hconn : IsPreconnected (π '' I) := hI_conn.image π π.continuous.continuousOn
    have hne₁ : (π '' I ∩ U₁).Nonempty :=
      ⟨x₀, hx₀, w₁, hw₁A, .base hw₁A le_rfl le_rfl, le_rfl⟩
    have hdisj : ¬ (π '' I ∩ (U₁ ∩ U₂)).Nonempty := by
      rintro ⟨y, hy, ⟨a₁, ha₁A, hwa₁, ha₁y⟩, ⟨a₂, _, hwa₂, ha₂y⟩⟩
      have hyA : WithUpperSet.ofUpperSet y ∈ A := ⟨y, hy, rfl⟩
      have h12 : PreorderReachRel A a₁ a₂ := .base hyA ha₁y ha₂y
      exact hwa₂ (.trans ha₁A hwa₁ h12)
    have hreach_wv : PreorderReachRel A w₁ v₁ := by
      by_contra hnot
      have hne₂ : (π '' I ∩ U₂).Nonempty := ⟨x₁, hx₁, v₁, hv₁A, hnot, le_rfl⟩
      exact hdisj (hconn U₁ U₂ hU₁_open hU₂_open hcover hne₁ hne₂)
    have hww₁_r : PreorderReachRel A w w₁ := .base hw₁A hww₁ le_rfl
    have hv₁v_r : PreorderReachRel A v₁ v := .base hv₁A le_rfl hvv₁
    have hwvA : PreorderReachRel A w v := .trans hv₁A (.trans hw₁A hww₁_r hreach_wv) hv₁v_r
    exact hwvA.mono hAS

/-- **Lemma `lemmUDR`** (`main.tex:381-408`): in any Alexandroff model `M`, the reachability
relation `R^φ`, up-down paths through `⟦φ⟧`, and topological paths through `⟦φ⟧` coincide. -/
theorem AlexandroffModel.reachRel_tfae {α : Type*}
    (M : AlexandroffModel W α) (w v : W) (φ : Formula α) :
    List.TFAE [
      M.ReachRel φ w v,
      ∃ p : UpDownPath w v, p.InteriorIn (M.eval φ),
      ∃ π : Path (WithUpperSet.toUpperSet w) (WithUpperSet.toUpperSet v),
        ∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 →
          M.Sat (WithUpperSet.ofUpperSet (π t)) φ
    ] := by
  tfae_have 1 ↔ 2 := preorderReachRel_iff_exists_upDownPath
  tfae_have 2 ↔ 3 := exists_upDownPath_iff_exists_topPath
  tfae_finish

/-- Combinatorial characterization of `γ(φ, ψ)` in an Alexandroff model via `R^φ`. -/
theorem AlexandroffModel.sat_reach {α : Type*}
    (M : AlexandroffModel W α) (w : W) (φ ψ : Formula α) :
    M.Sat w (.reach φ ψ) ↔ ∃ v : W, M.ReachRel φ w v ∧ M.Sat v ψ := by
  rw [AlexandroffModel.sat_reach_path]
  constructor
  · rintro ⟨v, π, hv, hπ⟩
    refine ⟨v, ?_, hv⟩
    exact preorderReachRel_iff_exists_upDownPath.2
      (exists_upDownPath_iff_exists_topPath.2 ⟨π, hπ⟩)
  · rintro ⟨v, hrel, hv⟩
    obtain ⟨π, hπ⟩ := exists_upDownPath_iff_exists_topPath.1
      (preorderReachRel_iff_exists_upDownPath.1 hrel)
    exact ⟨v, π, hv, hπ⟩

end UpDownEquiv

/-! ### Soundness of `ALR` and `PLR` (Proposition `prop:sound`, `main.tex:577-645`) -/

section Soundness

variable {α : Type*}

private lemma grz_valid_of_finite_poset {W : Type*} [PartialOrder W] [Finite W]
    (M : AlexandroffModel W α) (φ : Formula α) :
    M.Valid ((((φ.imp φ.box).box.imp φ).box).imp φ.box) := by
  intro w
  rw [AlexandroffModel.sat_imp, AlexandroffModel.sat_box, AlexandroffModel.sat_box]
  intro hgrz v hwv
  -- Well-founded induction along `(· > ·)` on the finite poset `W`.
  have hwf : WellFounded (fun a b : W => b < a) := Finite.wellFounded_of_trans_of_irrefl _
  induction v using hwf.induction generalizing w with
  | h v ih =>
    have hv_step : M.Sat v ((φ.imp φ.box).box.imp φ) := hgrz v hwv
    rw [AlexandroffModel.sat_imp] at hv_step
    apply hv_step
    rw [AlexandroffModel.sat_box]
    intro u hvu
    rw [AlexandroffModel.sat_imp, AlexandroffModel.sat_box]
    intro hu z huz
    by_cases hzu : z = u
    · exact hzu ▸ hu
    · have hvz : v < z := lt_of_le_of_lt hvu (lt_of_le_of_ne huz (Ne.symm hzu))
      exact ih z hvz w hgrz (hwv.trans hvz.le)

/-- **Proposition `prop:sound` (Part 1)** (`main.tex:577-643`): `ALR` is sound for the class of
all Alexandroff models. -/
theorem alr_sound {φ : Formula α} (h : Provable .ALR φ)
    {W : Type*} [Preorder W] (M : AlexandroffModel W α) :
    M.Valid φ := by
  induction h with
  | taut ht =>
    intro w
    exact M.toTopModel.sat_tautology (WithUpperSet.toUpperSet w) ht
  | mp _ _ ih₁ ih₂ =>
    intro w
    exact (M.sat_imp w _ _).1 (ih₁ w) (ih₂ w)
  | axK φ ψ =>
    intro w
    rw [M.sat_imp, M.sat_imp, M.sat_box, M.sat_box, M.sat_box]
    intro h1 h2 v hwv
    exact (M.sat_imp v φ ψ).1 (h1 v hwv) (h2 v hwv)
  | axT φ =>
    intro w
    rw [M.sat_imp, M.sat_box]
    intro h
    exact h w le_rfl
  | ax4 φ =>
    intro w
    rw [M.sat_imp, M.sat_box, M.sat_box]
    intro h v hwv
    rw [M.sat_box]
    exact fun u hvu => h u (hwv.trans hvu)
  | nec _ ih =>
    intro w
    rw [M.sat_box]
    exact fun v _ => ih v
  | ax1 φ ψ =>
    intro w
    rw [M.sat_imp, M.sat_or, M.sat_and, M.sat_box]
    intro h v hwv
    rw [M.sat_imp]
    intro hvφ
    rw [M.sat_reach]
    rcases h with hwψ | ⟨hwφ, hwγ⟩
    · exact ⟨w, .base hvφ le_rfl hwv, hwψ⟩
    · obtain ⟨u, hwu, huψ⟩ := (M.sat_reach w φ ψ).1 hwγ
      exact ⟨u, .trans hwφ (.base hvφ le_rfl hwv) hwu, huψ⟩
  | ax2 φ ψ =>
    intro w
    rw [M.sat_imp, M.sat_diamond, M.sat_reach]
    rintro ⟨v, hwv, hv⟩
    rw [M.sat_and, M.sat_reach] at hv
    obtain ⟨hvφ, u, hvu, huψ⟩ := hv
    exact ⟨u, .trans hvφ (.base hvφ hwv le_rfl) hvu, huψ⟩
  | rule1 _ _ ih₁ ih₂ =>
    intro w
    rw [M.sat_imp, M.sat_reach, M.sat_reach]
    rintro ⟨v, hrel, hvψ⟩
    refine ⟨v, hrel.mono ?_, (M.sat_imp v _ _).1 (ih₂ v) hvψ⟩
    intro u hu
    exact (M.sat_imp u _ _).1 (ih₁ u) hu
  | @rule2 φ ψ _ _ ih₁ ih₂ =>
    intro w
    rw [M.sat_imp, M.sat_reach]
    rintro ⟨v, hrel, hvψ⟩
    -- Induction on `R^φ` backward from `v` to `w`.
    have hind : ∀ {a b : W}, M.ReachRel φ a b → M.Sat b ψ → M.Sat a (φ.and ψ).diamond := by
      intro a b hab
      induction hab with
      | @base a x b hxφ hax hbx =>
        intro hbψ
        have hbox : M.Sat b (φ.imp ψ).box := (M.sat_imp b _ _).1 (ih₁ b) hbψ
        have hxψ : M.Sat x ψ := (M.sat_imp x _ _).1 ((M.sat_box b _).1 hbox x hbx) hxφ
        exact (M.sat_diamond a _).2 ⟨x, hax, hxφ, hxψ⟩
      | @trans a x b hxφ _ _ ih_ax ih_xb =>
        intro hbψ
        have hx_diam : M.Sat x (φ.and ψ).diamond := ih_xb hbψ
        have hxψ : M.Sat x ψ := (M.sat_imp x _ _).1 (ih₂ x) ⟨hxφ, hx_diam⟩
        exact ih_ax hxψ
    exact hind hrel hvψ
  | axGrz _ h => cases h

/-- **Proposition `prop:sound` (Part 2)** (`main.tex:577-645`): `PLR` is sound for the class of
all finite poset models. -/
theorem plr_sound {φ : Formula α} (h : Provable .PLR φ)
    {W : Type*} [PartialOrder W] [Finite W] (M : AlexandroffModel W α) :
    M.Valid φ := by
  induction h with
  | taut ht =>
    intro w
    exact M.toTopModel.sat_tautology (WithUpperSet.toUpperSet w) ht
  | mp _ _ ih₁ ih₂ =>
    intro w
    exact (M.sat_imp w _ _).1 (ih₁ w) (ih₂ w)
  | axK φ ψ =>
    exact alr_sound (.axK φ ψ) M
  | axT φ =>
    exact alr_sound (.axT φ) M
  | ax4 φ =>
    exact alr_sound (.ax4 φ) M
  | nec _ ih =>
    intro w
    rw [M.sat_box]
    exact fun v _ => ih v
  | ax1 φ ψ =>
    exact alr_sound (.ax1 φ ψ) M
  | ax2 φ ψ =>
    exact alr_sound (.ax2 φ ψ) M
  | rule1 _ _ ih₁ ih₂ =>
    intro w
    rw [M.sat_imp, M.sat_reach, M.sat_reach]
    rintro ⟨v, hrel, hvψ⟩
    refine ⟨v, hrel.mono ?_, (M.sat_imp v _ _).1 (ih₂ v) hvψ⟩
    intro u hu
    exact (M.sat_imp u _ _).1 (ih₁ u) hu
  | @rule2 φ ψ _ _ ih₁ ih₂ =>
    intro w
    rw [M.sat_imp, M.sat_reach]
    rintro ⟨v, hrel, hvψ⟩
    have hind : ∀ {a b : W}, M.ReachRel φ a b → M.Sat b ψ → M.Sat a (φ.and ψ).diamond := by
      intro a b hab
      induction hab with
      | @base a x b hxφ hax hbx =>
        intro hbψ
        have hbox : M.Sat b (φ.imp ψ).box := (M.sat_imp b _ _).1 (ih₁ b) hbψ
        have hxψ : M.Sat x ψ := (M.sat_imp x _ _).1 ((M.sat_box b _).1 hbox x hbx) hxφ
        exact (M.sat_diamond a _).2 ⟨x, hax, hxφ, hxψ⟩
      | @trans a x b hxφ _ _ ih_ax ih_xb =>
        intro hbψ
        have hx_diam : M.Sat x (φ.and ψ).diamond := ih_xb hbψ
        have hxψ : M.Sat x ψ := (M.sat_imp x _ _).1 (ih₂ x) ⟨hxφ, hx_diam⟩
        exact ih_ax hxψ
    exact hind hrel hvψ
  | axGrz φ _ =>
    exact grz_valid_of_finite_poset M φ

end Soundness

end Papers.arxiv_2406_16056
