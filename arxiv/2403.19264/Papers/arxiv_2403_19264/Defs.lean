module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Shirdareh Haghighi, Amir
   Mohammad Ghazanfari, Seyed Ali Reza Talebpour Shirazi Fard, "Distinguishing Polynomials of
   Graphs", arXiv:2403.19264v1, https://arxiv.org/abs/2403.19264v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Distinguishing
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Core Definitions and Theorem 1.2 for Distinguishing Polynomials

Formalizes Section 1 of Shirdareh Haghighi, Ghazanfari, and Talebpour Shirazi Fard,
*Distinguishing Polynomials of Graphs* (`arXiv:2403.19264`):

* Finiteness of automorphism groups on finite graphs (`finite_aut`), coloring equivalence
  (eq. (1.1)), coloring support (Definition 1.1), and coloring stabilizer $S_c$.
* Counting functions $\mathfrak{D}_k(G)$, $\Phi_k(G)$, and $\phi_k(G)$, plus the repaired eq.
  (1.2) and counterexample to the printed `\phi_k(G)` typo.
* Theorem 1.2 and Definition 1.3: the distinguishing polynomial $\mathfrak{D}_G(X) \in
  \mathbb{Z}[X]$ is monic of degree $|V(G)|$, satisfies $\mathfrak{D}_G(k) = \mathfrak{D}_k(G)$
  for all $k \in \mathbb{N}$, and is invariant under graph complement and graph isomorphism.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_19264

open Polynomial SimpleGraph

variable {V W C : Type*}

/-- Finiteness of the automorphism group of a graph on a finite vertex type. -/
theorem finite_aut (G : SimpleGraph V) [Finite V] : Finite (G ≃g G) :=
  Finite.of_injective G.autToPermHom G.autToPermHom_injective

/-! ### Support, Stabilizer, and Coloring Equivalence -/

/-- A coloring `c : V → C` of a graph `G` supports an automorphism `f : G ≃g G` if `f` preserves
the colors of all vertices (Definition 1.1). -/
def SupportsAut (G : SimpleGraph V) (c : V → C) (f : G ≃g G) : Prop :=
  ∀ v : V, c (f v) = c v

/-- Definitional expansion of `SupportsAut`. -/
lemma supportsAut_def (G : SimpleGraph V) (c : V → C) (f : G ≃g G) :
    SupportsAut G c f = ∀ v : V, c (f v) = c v := by
  unfold SupportsAut; rfl

@[simp]
lemma supportsAut_iff {G : SimpleGraph V} {c : V → C} {f : G ≃g G} :
    SupportsAut G c f ↔ ∀ v : V, c (f v) = c v := by
  unfold SupportsAut; rfl

/-- The stabilizer subgroup $S_c = \{f \in \mathrm{Aut}(G) : c \text{ supports } f\}$ of a
coloring `c`. -/
def coloringStabilizer (G : SimpleGraph V) (c : V → C) : Subgroup (G ≃g G) where
  carrier := {f | SupportsAut G c f}
  mul_mem' {f g} hf hg v := by
    change c (f (g v)) = c v
    rw [hf (g v), hg v]
  one_mem' v := rfl
  inv_mem' {f} hf v := by
    change c (f.symm v) = c v
    have h := hf (f.symm v)
    simpa using h.symm

@[simp]
lemma mem_coloringStabilizer_iff {G : SimpleGraph V} {c : V → C} {f : G ≃g G} :
    f ∈ coloringStabilizer G c ↔ SupportsAut G c f := by
  unfold coloringStabilizer; rfl

/-- A coloring `c` is distinguishing if and only if its stabilizer $S_c$ is the trivial subgroup. -/
theorem isDistinguishingColoring_iff_stabilizer_eq_bot (G : SimpleGraph V) (c : V → C) :
    G.IsDistinguishingColoring c ↔ coloringStabilizer G c = ⊥ := by
  constructor
  · intro hc
    ext f
    simp only [mem_coloringStabilizer_iff, supportsAut_iff, Subgroup.mem_bot]
    exact ⟨hc f, fun hf ↦ by subst hf; intro v; rfl⟩
  · intro hbot f hf
    have hfmem : f ∈ coloringStabilizer G c := hf
    rw [hbot, Subgroup.mem_bot] at hfmem
    exact hfmem

/-- Two colorings `c` and `c'` of `G` are equivalent if there is an automorphism `f : G ≃g G`
such that `c' (f v) = c v` for all `v : V` (eq. (1.1)). -/
def ColoringEquiv (G : SimpleGraph V) (c c' : V → C) : Prop :=
  ∃ f : G ≃g G, ∀ v : V, c' (f v) = c v

/-- Definitional expansion of `ColoringEquiv`. -/
lemma coloringEquiv_def (G : SimpleGraph V) (c c' : V → C) :
    ColoringEquiv G c c' = ∃ f : G ≃g G, ∀ v : V, c' (f v) = c v := by
  unfold ColoringEquiv; rfl

/-- `ColoringEquiv G` is an equivalence relation on `V → C`. -/
theorem coloringEquiv_equivalence (G : SimpleGraph V) (C : Type*) :
    Equivalence (ColoringEquiv (C := C) G) where
  refl c := ⟨1, fun _ ↦ rfl⟩
  symm {c c'} := fun ⟨f, hf⟩ ↦ ⟨f⁻¹, fun v ↦ by
    change c (f.symm v) = c' v
    have h := hf (f.symm v)
    simpa using h.symm⟩
  trans {c₁ c₂ c₃} := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨g * f, fun v ↦ by
    change c₃ (g (f v)) = c₁ v
    rw [hg (f v), hf v]⟩

/-- The setoid of colorings of `G` modulo automorphism equivalence. -/
def coloringSetoid (G : SimpleGraph V) (C : Type*) : Setoid (V → C) where
  r := ColoringEquiv G
  iseqv := coloringEquiv_equivalence G C

/-- Equivalent colorings are simultaneously distinguishing. -/
theorem ColoringEquiv.isDistinguishingColoring_iff {G : SimpleGraph V} {c c' : V → C}
    (h : ColoringEquiv G c c') :
    G.IsDistinguishingColoring c ↔ G.IsDistinguishingColoring c' := by
  obtain ⟨f, hf⟩ := h
  have hcomp : c = c' ∘ f := funext fun v ↦ (hf v).symm
  rw [hcomp]
  exact SimpleGraph.Iso.isDistinguishingColoring_iff f c'

/-- Equivalent colorings have the same range of used colors. -/
theorem ColoringEquiv.range_eq {G : SimpleGraph V} {c c' : V → C} (h : ColoringEquiv G c c') :
    Set.range c = Set.range c' := by
  obtain ⟨f, hf⟩ := h
  ext col
  simp only [Set.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨f v, hf v⟩
  · rintro ⟨v, rfl⟩
    exact ⟨f.symm v, by simpa using (hf (f.symm v)).symm⟩

/-- Equivalent colorings are simultaneously surjective. -/
theorem ColoringEquiv.surjective_iff {G : SimpleGraph V} {c c' : V → C}
    (h : ColoringEquiv G c c') :
    Function.Surjective c ↔ Function.Surjective c' := by
  rw [← Set.range_eq_univ, ← Set.range_eq_univ, h.range_eq]

/-- The number of colorings equivalent to `c` equals the index $[\mathrm{Aut}(G) : S_c]$. -/
theorem natCard_coloringEquivClass_eq_index (G : SimpleGraph V) (c : V → C) :
    Nat.card {c' : V → C // ColoringEquiv G c c'} = (coloringStabilizer G c).index := by
  let S := coloringStabilizer G c
  let act : (G ≃g G) → (V → C) := fun f v ↦ c (f.symm v)
  have hact_mem : ∀ f : G ≃g G, ColoringEquiv G c (act f) := fun f ↦
    ⟨f, fun v ↦ by simp [act]⟩
  have hact_eq : ∀ f g : G ≃g G, act f = act g ↔ f⁻¹ * g ∈ S := by
    intro f g
    constructor
    · intro h v
      have hfg := congrFun h (g v)
      simp only [act, RelIso.symm_apply_apply] at hfg
      change c (f.symm (g v)) = c v
      exact hfg
    · intro h
      funext v
      have hv : c (f.symm (g (g.symm v))) = c (g.symm v) := h (g.symm v)
      simpa [act] using hv
  have hbij : Function.Bijective
      (Quotient.lift (fun f : G ≃g G ↦ (⟨act f, hact_mem f⟩ :
          {c' : V → C // ColoringEquiv G c c'}))
        (fun f g hfg ↦ by
          apply Subtype.ext
          rw [hact_eq]
          exact QuotientGroup.leftRel_apply.mp hfg) :
        (G ≃g G) ⧸ S → {c' : V → C // ColoringEquiv G c c'}) := by
    constructor
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun f g h ↦ ?_) hq
      apply Quotient.sound
      exact QuotientGroup.leftRel_apply.mpr ((hact_eq f g).mp (congrArg Subtype.val h))
    · rintro ⟨c', f, hf⟩
      refine ⟨Quotient.mk _ f, Subtype.ext ?_⟩
      funext v
      have h := hf (f.symm v)
      simpa [act] using h.symm
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
  exact (Subgroup.index_eq_card S).symm

/-- Every distinguishing coloring has an equivalence class of cardinality `Nat.card (G ≃g G)`. -/
theorem natCard_coloringEquivClass_of_isDistinguishing {G : SimpleGraph V} {c : V → C}
    (hc : G.IsDistinguishingColoring c) :
    Nat.card {c' : V → C // ColoringEquiv G c c'} = Nat.card (G ≃g G) := by
  rw [natCard_coloringEquivClass_eq_index,
    (isDistinguishingColoring_iff_stabilizer_eq_bot G c).mp hc, Subgroup.index_bot]

/-! ### Counting Functions $\mathfrak{D}_k(G)$, $\Phi_k(G)$, and $\phi_k(G)$ -/

/-- The number $\mathfrak{D}_k(G)$ of distinguishing $k$-colorings of a graph `G`. -/
def distinguishingCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {c : V → Fin k // G.IsDistinguishingColoring c}

/-- Definitional expansion of `distinguishingCount` as `Nat.card`. -/
lemma distinguishingCount_eq_natCard (G : SimpleGraph V) (k : ℕ) :
    distinguishingCount G k = Nat.card {c : V → Fin k // G.IsDistinguishingColoring c} := by
  unfold distinguishingCount; rfl

/-- The number of surjective distinguishing $k$-colorings of `G` (using all $k$ colors). -/
def exactDistinguishingCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {c : V → Fin k // G.IsDistinguishingColoring c ∧ Function.Surjective c}

/-- Restricted equivalence relation on distinguishing `C`-colorings of `G`. -/
def distColoringSetoid (G : SimpleGraph V) (C : Type*) :
    Setoid {c : V → C // G.IsDistinguishingColoring c} where
  r x y := ColoringEquiv G x.1 y.1
  iseqv :=
    ⟨fun x ↦ (coloringEquiv_equivalence G C).refl x.1,
     fun h ↦ (coloringEquiv_equivalence G C).symm h,
     fun h₁ h₂ ↦ (coloringEquiv_equivalence G C).trans h₁ h₂⟩

/-- Restricted equivalence relation on surjective distinguishing `C`-colorings of `G`. -/
def exactDistColoringSetoid (G : SimpleGraph V) (C : Type*) :
    Setoid {c : V → C // G.IsDistinguishingColoring c ∧ Function.Surjective c} where
  r x y := ColoringEquiv G x.1 y.1
  iseqv :=
    ⟨fun x ↦ (coloringEquiv_equivalence G C).refl x.1,
     fun h ↦ (coloringEquiv_equivalence G C).symm h,
     fun h₁ h₂ ↦ (coloringEquiv_equivalence G C).trans h₁ h₂⟩

/-- The number $\Phi_k(G)$ of non-equivalent distinguishing $k$-colorings of `G`. -/
def nonEquivDistinguishingCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card (Quotient (distColoringSetoid G (Fin k)))

/-- The number $\phi_k(G)$ of non-equivalent distinguishing $k$-colorings of `G` using all $k$
colors. -/
def nonEquivExactDistinguishingCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card (Quotient (exactDistColoringSetoid G (Fin k)))

/-- `exactDistinguishingCount G i = 0` whenever `i < G.distinguishingNumber`. -/
theorem exactDistinguishingCount_eq_zero_of_lt_distinguishingNumber
    (G : SimpleGraph V) {i : ℕ} (hi : i < G.distinguishingNumber) :
    exactDistinguishingCount G i = 0 := by
  unfold exactDistinguishingCount
  have : IsEmpty {c : V → Fin i // G.IsDistinguishingColoring c ∧ Function.Surjective c} :=
    ⟨fun ⟨c, hc, _⟩ ↦
      not_le_of_gt hi (G.distinguishingNumber_le_of_isDistinguishingColoring hc)⟩
  simp

/-- `exactDistinguishingCount G i = 0` whenever `Fintype.card V < i`. -/
theorem exactDistinguishingCount_eq_zero_of_card_lt
    (G : SimpleGraph V) [Fintype V] {i : ℕ} (hi : Fintype.card V < i) :
    exactDistinguishingCount G i = 0 := by
  unfold exactDistinguishingCount
  have : IsEmpty {c : V → Fin i // G.IsDistinguishingColoring c ∧ Function.Surjective c} :=
    ⟨fun ⟨c, _, hsurj⟩ ↦ by
      have hle := Fintype.card_le_of_surjective c hsurj
      rw [Fintype.card_fin] at hle
      omega⟩
  simp

/-- For `i = |V|`, every surjective coloring `V → Fin |V|` is bijective and hence distinguishing,
so `exactDistinguishingCount G (Fintype.card V) = (Fintype.card V)!`. -/
theorem exactDistinguishingCount_card (G : SimpleGraph V) [Fintype V] :
    exactDistinguishingCount G (Fintype.card V) = (Fintype.card V).factorial := by
  classical
  unfold exactDistinguishingCount
  let e : {c : V → Fin (Fintype.card V) //
      G.IsDistinguishingColoring c ∧ Function.Surjective c} ≃
      (V ≃ Fin (Fintype.card V)) :=
    { toFun := fun ⟨c, _, hsurj⟩ ↦
        Equiv.ofBijective c ((Fintype.bijective_iff_surjective_and_card c).mpr
          ⟨hsurj, by simp⟩)
      invFun := fun f ↦
        ⟨f, fun φ hφ ↦ RelIso.ext fun v ↦ f.injective (hφ v), f.surjective⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl }
  let e2 : (V ≃ Fin (Fintype.card V)) ≃ Equiv.Perm (Fin (Fintype.card V)) :=
    Equiv.equivCongr (Fintype.equivFin V) (Equiv.refl _)
  rw [Nat.card_congr (e.trans e2), Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Helper: if every fiber of `Quotient.mk s` on a finite type `α` has cardinality `m`, then
`Nat.card α = Nat.card (Quotient s) * m`. -/
private lemma natCard_eq_natCard_quotient_mul_of_fiber {α : Type*} [Finite α] (s : Setoid α)
    (m : ℕ) (hfib : ∀ q : Quotient s, Nat.card {x : α // Quotient.mk s x = q} = m) :
    Nat.card α = Nat.card (Quotient s) * m := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype (Quotient s) := Quotient.fintype s
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := Quotient s)]
  have hsum := Fintype.card_sigma (α := fun q : Quotient s ↦ {x : α // Quotient.mk s x = q})
  have heq : Fintype.card α = Fintype.card (Σ q : Quotient s, {x : α // Quotient.mk s x = q}) :=
    Fintype.card_congr
      { toFun := fun x ↦ ⟨Quotient.mk s x, ⟨x, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨q, ⟨x, hx⟩⟩ ↦ by subst hx; rfl }
  rw [heq, hsum]
  have hfib' : ∀ q : Quotient s, Fintype.card {x : α // Quotient.mk s x = q} = m := fun q ↦ by
    rw [← Nat.card_eq_fintype_card, hfib q]
  simp [hfib']

/-- Helper: every fiber of the quotient map on distinguishing colorings has cardinality
`Nat.card (G ≃g G)`. -/
private lemma distinguishingCount_eq_nonEquiv_mul_card_aut_aux (G : SimpleGraph V) [Finite V]
    (k : ℕ) :
    distinguishingCount G k = nonEquivDistinguishingCount G k * Nat.card (G ≃g G) := by
  classical
  rw [distinguishingCount_eq_natCard]
  unfold nonEquivDistinguishingCount
  let s := distColoringSetoid G (Fin k)
  refine natCard_eq_natCard_quotient_mul_of_fiber s (Nat.card (G ≃g G)) fun q ↦ ?_
  refine Quotient.inductionOn q fun x ↦ ?_
  let e : {y : {c : V → Fin k // G.IsDistinguishingColoring c} //
      Quotient.mk s y = Quotient.mk s x} ≃ {c' : V → Fin k // ColoringEquiv G x.1 c'} :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y.1, (coloringEquiv_equivalence G (Fin k)).symm (Quotient.exact hy)⟩
      invFun := fun ⟨c', hc'⟩ ↦
        ⟨⟨c', hc'.isDistinguishingColoring_iff.mp x.2⟩,
         Quotient.sound ((coloringEquiv_equivalence G (Fin k)).symm hc')⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, natCard_coloringEquivClass_of_isDistinguishing x.2]

/-- Every equivalence class of surjective distinguishing $k$-colorings has cardinality
`Nat.card (G ≃g G)`, so
`exactDistinguishingCount G k = nonEquivExactDistinguishingCount G k * |Aut G|`. -/
theorem exactDistinguishingCount_eq_nonEquiv_mul_card_aut (G : SimpleGraph V) [Finite V]
    (k : ℕ) :
    exactDistinguishingCount G k = nonEquivExactDistinguishingCount G k * Nat.card (G ≃g G) := by
  classical
  unfold exactDistinguishingCount nonEquivExactDistinguishingCount
  let s := exactDistColoringSetoid G (Fin k)
  refine natCard_eq_natCard_quotient_mul_of_fiber s (Nat.card (G ≃g G)) fun q ↦ ?_
  refine Quotient.inductionOn q fun x ↦ ?_
  let e : {y : {c : V → Fin k // G.IsDistinguishingColoring c ∧ Function.Surjective c} //
      Quotient.mk s y = Quotient.mk s x} ≃ {c' : V → Fin k // ColoringEquiv G x.1 c'} :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y.1, (coloringEquiv_equivalence G (Fin k)).symm (Quotient.exact hy)⟩
      invFun := fun ⟨c', hc'⟩ ↦
        ⟨⟨c', hc'.isDistinguishingColoring_iff.mp x.2.1, hc'.surjective_iff.mp x.2.2⟩,
         Quotient.sound ((coloringEquiv_equivalence G (Fin k)).symm hc')⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, natCard_coloringEquivClass_of_isDistinguishing x.2.1]

/-- Counting distinguishing $k$-colorings by the subset of colors actually used:
$\mathfrak{D}_k(G) = \sum_{i=0}^{k} \binom{k}{i} \cdot \mathrm{exactDistinguishingCount}(G, i)$. -/
theorem distinguishingCount_eq_sum_exact (G : SimpleGraph V) [Finite V] (k : ℕ) :
    distinguishingCount G k =
      ∑ i ∈ Finset.range (k + 1), k.choose i * exactDistinguishingCount G i := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [distinguishingCount_eq_natCard, Nat.card_eq_fintype_card]
  let imgFinset : (V → Fin k) → Finset (Fin k) := fun c ↦ Finset.univ.image c
  have heq1 :
      Fintype.card {c : V → Fin k // G.IsDistinguishingColoring c} =
      ∑ S : Finset (Fin k),
        Fintype.card {c : V → Fin k // G.IsDistinguishingColoring c ∧ imgFinset c = S} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun c ↦ ⟨imgFinset c.1, ⟨c.1, c.2, rfl⟩⟩
        invFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨S, ⟨c, hc, hS⟩⟩ ↦ by subst hS; rfl }
  have hfiber : ∀ S : Finset (Fin k),
      Fintype.card {c : V → Fin k // G.IsDistinguishingColoring c ∧ imgFinset c = S} =
        exactDistinguishingCount G S.card := by
    intro S
    unfold exactDistinguishingCount
    rw [Nat.card_eq_fintype_card]
    let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc, hS⟩ ↦
          ⟨fun v ↦ eS ⟨c v, by rw [← hS]; exact Finset.mem_image_of_mem c (Finset.mem_univ v)⟩,
           fun φ hφ ↦ hc φ fun v ↦ by
             have h := eS.injective (hφ v)
             exact congrArg Subtype.val h,
           fun y ↦ by
             have hy : (eS.symm y).1 ∈ imgFinset c := by rw [hS]; exact (eS.symm y).2
             rcases Finset.mem_image.mp hy with ⟨v, _, hv⟩
             refine ⟨v, ?_⟩
             apply eS.symm.injective
             apply Subtype.ext
             simpa using hv⟩
        invFun := fun ⟨c, hc, hsurj⟩ ↦
          ⟨fun v ↦ (eS.symm (c v)).1,
           hc.comp_injective (Subtype.val_injective.comp eS.symm.injective),
           by
             ext x
             simp only [imgFinset, Finset.mem_image, Finset.mem_univ, true_and]
             constructor
             · rintro ⟨v, rfl⟩; exact (eS.symm (c v)).2
             · intro hx
               obtain ⟨v, hv⟩ := hsurj (eS ⟨x, hx⟩)
               exact ⟨v, by simp [hv]⟩⟩
        left_inv := fun ⟨c, _, _⟩ ↦ by ext v; simp
        right_inv := fun ⟨c, _, _⟩ ↦ by ext v; simp }
  rw [heq1]
  simp_rw [hfiber]
  have hgroup :
      (∑ S : Finset (Fin k), exactDistinguishingCount G S.card) =
      ∑ i ∈ Finset.range (k + 1),
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))) with S.card = i,
          exactDistinguishingCount G S.card := by
    symm
    simpa [Fintype.card_fin] using
      Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin k))))
        (g := Finset.card) (f := fun S ↦ exactDistinguishingCount G S.card)
        (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S)))
  rw [hgroup]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ S.card = i) =
      Finset.powersetCard i (Finset.univ : Finset (Fin k)) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hconst :
      ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin k)),
        exactDistinguishingCount G S.card =
      ∑ _S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin k)),
        exactDistinguishingCount G i :=
    Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- The same sum restricted to `i ∈ [D(G), |V|]`, since terms outside vanish. -/
theorem distinguishingCount_eq_sum_Icc_exact (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    distinguishingCount G k =
      ∑ i ∈ Finset.Icc G.distinguishingNumber (Fintype.card V),
        k.choose i * exactDistinguishingCount G i := by
  rw [distinguishingCount_eq_sum_exact]
  let N := max k (Fintype.card V)
  have h1 :
      ∑ i ∈ Finset.range (k + 1), k.choose i * exactDistinguishingCount G i =
      ∑ i ∈ Finset.range (N + 1), k.choose i * exactDistinguishingCount G i := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left k _))) ?_
    intro i _ hi
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hi
    rw [Nat.choose_eq_zero_of_lt hi, zero_mul]
  have h2 :
      ∑ i ∈ Finset.Icc G.distinguishingNumber (Fintype.card V),
        k.choose i * exactDistinguishingCount G i =
      ∑ i ∈ Finset.range (N + 1), k.choose i * exactDistinguishingCount G i := by
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (le_trans hi.2 (le_max_right _ _))
    · intro i _ hi
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
      rcases hi with hlt | hgt
      · rw [exactDistinguishingCount_eq_zero_of_lt_distinguishingNumber G hlt, mul_zero]
      · rw [exactDistinguishingCount_eq_zero_of_card_lt G hgt, mul_zero]
  rw [h1, h2]

/-- Repaired Equation (1.2): $\Phi_k(G) = \sum_{i = D(G)}^{k} \binom{k}{i} \phi_i(G)$. -/
theorem nonEquivDistinguishingCount_eq_sum (G : SimpleGraph V) [Finite V] (k : ℕ) :
    nonEquivDistinguishingCount G k =
      ∑ i ∈ Finset.Icc G.distinguishingNumber k,
        k.choose i * nonEquivExactDistinguishingCount G i := by
  have hpos : 0 < Nat.card (G ≃g G) := by
    have : Nonempty (G ≃g G) := ⟨1⟩
    have : Finite (G ≃g G) := finite_aut G
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← distinguishingCount_eq_nonEquiv_mul_card_aut_aux, distinguishingCount_eq_sum_exact,
    Finset.sum_mul]
  have hsub :
      ∑ i ∈ Finset.Icc G.distinguishingNumber k,
        k.choose i * nonEquivExactDistinguishingCount G i * Nat.card (G ≃g G) =
      ∑ i ∈ Finset.range (k + 1),
        k.choose i * exactDistinguishingCount G i := by
    have hrew : ∀ i,
        k.choose i * nonEquivExactDistinguishingCount G i * Nat.card (G ≃g G) =
        k.choose i * exactDistinguishingCount G i := fun i ↦ by
      rw [mul_assoc, ← exactDistinguishingCount_eq_nonEquiv_mul_card_aut]
    simp_rw [hrew]
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2)
    · intro i hi hni
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      rw [Finset.mem_Icc, not_and_or, not_le] at hni
      rcases hni with hlt | hgt
      · rw [exactDistinguishingCount_eq_zero_of_lt_distinguishingNumber G hlt, mul_zero]
      · exact absurd hi hgt
  exact hsub.symm

/-- Counterexample for printed eq. (1.2) (`main.tex:177`): replacing `\phi_i(G)`
by `\phi_k(G)` fails for $G = K_2$ and $k = 3$, where $\Phi_3(K_2) = 3 \neq 0$. -/
theorem erratum_eq_phi_phi_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    nonEquivDistinguishingCount G 3 ≠
      ∑ i ∈ Finset.Icc G.distinguishingNumber 3,
        Nat.choose 3 i * nonEquivExactDistinguishingCount G 3 := by
  intro G
  have : Finite (G ≃g G) := finite_aut G
  have hphi3 : nonEquivExactDistinguishingCount G 3 = 0 := by
    have hpos : 0 < Nat.card (G ≃g G) := by
      have : Nonempty (G ≃g G) := ⟨1⟩
      exact Nat.card_pos
    have hmul : nonEquivExactDistinguishingCount G 3 * Nat.card (G ≃g G) = 0 := by
      rw [← exactDistinguishingCount_eq_nonEquiv_mul_card_aut]
      exact exactDistinguishingCount_eq_zero_of_card_lt G (by simp)
    exact (Nat.mul_eq_zero.mp hmul).resolve_right hpos.ne'
  have hPhi3_pos : 0 < nonEquivDistinguishingCount G 3 := by
    have hD3 : 0 < distinguishingCount G 3 := by
      rw [distinguishingCount_eq_natCard]
      have : Nonempty {c : Fin 2 → Fin 3 // G.IsDistinguishingColoring c} :=
        ⟨⟨fun x ↦ ⟨x.1, by omega⟩,
          (SimpleGraph.isDistinguishingColoring_top_iff _).mpr fun a b hab ↦
            Fin.ext (by simpa [Fin.ext_iff] using hab)⟩⟩
      exact Nat.card_pos
    rw [distinguishingCount_eq_nonEquiv_mul_card_aut_aux] at hD3
    exact Nat.pos_of_mul_pos_right hD3
  simp [hphi3, hPhi3_pos.ne']

/-! ### Divisibility by $i!$ and the Distinguishing Polynomial (Theorem 1.2 & Definition 1.3) -/

/-- `i!` divides `exactDistinguishingCount G i`, since `Equiv.Perm (Fin i)` acts freely by
post-composition on surjective distinguishing colorings `V → Fin i`. -/
theorem factorial_dvd_exactDistinguishingCount (G : SimpleGraph V) [Finite V] (i : ℕ) :
    i.factorial ∣ exactDistinguishingCount G i := by
  classical
  let X := {c : V → Fin i // G.IsDistinguishingColoring c ∧ Function.Surjective c}
  let _instAct : MulAction (Equiv.Perm (Fin i)) X :=
    { smul := fun σ c ↦
        ⟨σ ∘ c.1, c.2.1.comp_injective σ.injective, σ.surjective.comp c.2.2⟩
      one_smul := fun _ ↦ Subtype.ext rfl
      mul_smul := fun _ _ _ ↦ Subtype.ext rfl }
  have hfree : ∀ (σ : Equiv.Perm (Fin i)) (x : X), σ • x = x → σ = 1 := by
    intro σ x hσ
    ext y
    obtain ⟨v, rfl⟩ := x.2.2 y
    exact congrArg Fin.val (congrFun (congrArg Subtype.val hσ) v)
  let s := MulAction.orbitRel (Equiv.Perm (Fin i)) X
  unfold exactDistinguishingCount
  have hmul : Nat.card X = Nat.card (Quotient s) * i.factorial := by
    refine natCard_eq_natCard_quotient_mul_of_fiber s i.factorial fun q ↦ ?_
    refine Quotient.inductionOn q fun x ↦ ?_
    let e : Equiv.Perm (Fin i) ≃ {y : X // Quotient.mk s y = Quotient.mk s x} :=
      Equiv.ofBijective
        (fun σ ↦ ⟨σ • x, Quotient.sound ⟨σ, rfl⟩⟩)
        ⟨fun σ τ h ↦ by
          have hval : σ • x = τ • x := congrArg Subtype.val h
          have h1 : (σ⁻¹ * τ) • x = x := by rw [mul_smul, ← hval, inv_smul_smul]
          exact eq_of_inv_mul_eq_one (hfree _ x h1),
         fun ⟨y, hy⟩ ↦ by
           obtain ⟨σ, hσ⟩ := Quotient.exact hy
           exact ⟨σ, Subtype.ext hσ⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hmul]
  exact dvd_mul_left i.factorial _

/-- The number of distinguishing partitions of `G` into `i` nonempty color classes, equal to
`exactDistinguishingCount G i / i!`. -/
def distinguishingPartitionCount (G : SimpleGraph V) (i : ℕ) : ℕ :=
  exactDistinguishingCount G i / i.factorial

/-- `i! * distinguishingPartitionCount G i = exactDistinguishingCount G i`. -/
theorem factorial_mul_distinguishingPartitionCount (G : SimpleGraph V) [Finite V] (i : ℕ) :
    i.factorial * distinguishingPartitionCount G i = exactDistinguishingCount G i :=
  Nat.mul_div_cancel' (factorial_dvd_exactDistinguishingCount G i)

/-- For `i = |V|`, there is a unique distinguishing partition into `|V|` singleton blocks. -/
theorem distinguishingPartitionCount_card (G : SimpleGraph V) [Fintype V] :
    distinguishingPartitionCount G (Fintype.card V) = 1 := by
  unfold distinguishingPartitionCount
  rw [exactDistinguishingCount_card, Nat.div_self (Nat.factorial_pos _)]

/-- The **distinguishing polynomial** $\mathfrak{D}_G(X) \in \mathbb{Z}[X]$ of a finite graph `G`
(Theorem 1.2 & Definition 1.3). -/
def distinguishingPoly (G : SimpleGraph V) [Fintype V] : Polynomial ℤ :=
  ∑ i ∈ Finset.Icc G.distinguishingNumber (Fintype.card V),
    (distinguishingPartitionCount G i : ℤ) • descPochhammer ℤ i

/-- Definitional expansion of `distinguishingPoly`. -/
lemma distinguishingPoly_def (G : SimpleGraph V) [Fintype V] :
    distinguishingPoly G =
      ∑ i ∈ Finset.Icc G.distinguishingNumber (Fintype.card V),
        (distinguishingPartitionCount G i : ℤ) • descPochhammer ℤ i := by
  unfold distinguishingPoly; rfl

/-- Evaluating `distinguishingPoly G` at any natural number `k` yields `distinguishingCount G k`. -/
theorem distinguishingPoly_eval_nat (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    (distinguishingPoly G).eval (k : ℤ) = (distinguishingCount G k : ℤ) := by
  rw [distinguishingPoly_def,
    show (∑ i ∈ Finset.Icc G.distinguishingNumber (Fintype.card V),
        (distinguishingPartitionCount G i : ℤ) • descPochhammer ℤ i).eval (k : ℤ) =
      ∑ i ∈ Finset.Icc G.distinguishingNumber (Fintype.card V),
        ((distinguishingPartitionCount G i : ℤ) • descPochhammer ℤ i).eval (k : ℤ) from
      map_sum (Polynomial.evalRingHom (k : ℤ)) _ _,
    distinguishingCount_eq_sum_Icc_exact, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_smul, descPochhammer_eval_eq_descFactorial, zsmul_eq_mul,
    Nat.descFactorial_eq_factorial_mul_choose]
  have h := factorial_mul_distinguishingPartitionCount G i
  push_cast
  have hcast : (i.factorial : ℤ) * (distinguishingPartitionCount G i : ℤ) =
      (exactDistinguishingCount G i : ℤ) := by exact_mod_cast h
  calc
    (distinguishingPartitionCount G i : ℤ) * ((i.factorial : ℤ) * (k.choose i : ℤ))
      = (k.choose i : ℤ) * ((i.factorial : ℤ) * (distinguishingPartitionCount G i : ℤ)) := by ring
    _ = (k.choose i : ℤ) * (exactDistinguishingCount G i : ℤ) := by rw [hcast]

/-- Uniqueness characterization: any polynomial `P : ℤ[X]` whose evaluations at all `k : ℕ` equal
`distinguishingCount G k` is equal to `distinguishingPoly G`. -/
theorem eq_distinguishingPoly_of_eval_nat (G : SimpleGraph V) [Fintype V] (P : Polynomial ℤ)
    (hP : ∀ k : ℕ, P.eval (k : ℤ) = (distinguishingCount G k : ℤ)) :
    P = distinguishingPoly G := by
  apply Polynomial.funext
  have hinf : Set.Infinite {x : ℤ | P.eval x = (distinguishingPoly G).eval x} := by
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨k, rfl⟩
    simp [hP k, distinguishingPoly_eval_nat]
  have hzero : P - distinguishingPoly G = 0 := by
    by_contra hne
    have hsub : {x : ℤ | P.eval x = (distinguishingPoly G).eval x} ⊆
        ((P - distinguishingPoly G).roots.toFinset : Set ℤ) := by
      intro x hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub,
        sub_eq_zero]
      exact hx
    exact hinf (((P - distinguishingPoly G).roots.toFinset).finite_toSet.subset hsub)
  intro x
  have hx := congrArg (fun q : Polynomial ℤ ↦ q.eval x) hzero
  rw [eval_sub, eval_zero] at hx
  exact sub_eq_zero.mp hx

/-- Theorem 1.2 (formula part): for any finite graph `G` of order `n`,
$\mathfrak{D}_k(G) = \sum_{i = D(G)}^n \binom{k}{i} \phi_i(G) |\mathrm{Aut}(G)| =
\Phi_k(G) |\mathrm{Aut}(G)|$. -/
theorem distinguishingCount_eq_sum_nonEquiv_and_Phi (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    distinguishingCount G k =
      ∑ i ∈ Finset.Icc G.distinguishingNumber (Fintype.card V),
        k.choose i * nonEquivExactDistinguishingCount G i * Nat.card (G ≃g G) ∧
    distinguishingCount G k = nonEquivDistinguishingCount G k * Nat.card (G ≃g G) := by
  refine ⟨?_, distinguishingCount_eq_nonEquiv_mul_card_aut_aux G k⟩
  rw [distinguishingCount_eq_sum_Icc_exact]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, ← exactDistinguishingCount_eq_nonEquiv_mul_card_aut]

/-- `descPochhammer ℤ i` is monic of degree `i`. -/
private lemma descPochhammer_monic (i : ℕ) : (descPochhammer ℤ i).Monic := by
  induction i with
  | zero => simp [descPochhammer_zero]
  | succ i ih =>
    rw [descPochhammer_succ_right]
    exact ih.mul (Polynomial.monic_X_sub_C _)

/-- Theorem 1.2 (polynomial part): `distinguishingPoly G` is a monic polynomial of degree
`Fintype.card V`. -/
theorem distinguishingPoly_monic_and_natDegree (G : SimpleGraph V) [Fintype V] :
    (distinguishingPoly G).Monic ∧ (distinguishingPoly G).natDegree = Fintype.card V := by
  set n := Fintype.card V
  set d := G.distinguishingNumber
  have hd_le : d ≤ n := by
    have := G.distinguishingNumber_le_natCard
    rwa [Nat.card_eq_fintype_card] at this
  have hmem : n ∈ Finset.Icc d n := Finset.mem_Icc.mpr ⟨hd_le, le_rfl⟩
  rw [distinguishingPoly_def, ← Finset.add_sum_erase _ _ hmem,
    distinguishingPartitionCount_card G, Nat.cast_one, one_smul]
  set P := descPochhammer ℤ n
  set Q := ∑ i ∈ (Finset.Icc d n).erase n,
    (distinguishingPartitionCount G i : ℤ) • descPochhammer ℤ i
  have hP_monic : P.Monic := descPochhammer_monic n
  have hP_deg : P.natDegree = n := descPochhammer_natDegree ℤ n
  have hQ_deg : Q.degree < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi ↦ ?_
    have hlt : i < n := lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).2
      (Finset.ne_of_mem_erase hi)
    calc
      (((distinguishingPartitionCount G i : ℤ) • descPochhammer ℤ i).degree)
        ≤ (descPochhammer ℤ i).degree := Polynomial.degree_smul_le _ _
      _ = (i : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree (descPochhammer_monic i).ne_zero,
            descPochhammer_natDegree ℤ i]
      _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt
  refine ⟨hP_monic.add_of_left hQ_deg, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hQ_deg, hP_deg]

/-- `distinguishingPoly G` is monic. -/
theorem distinguishingPoly_monic (G : SimpleGraph V) [Fintype V] :
    (distinguishingPoly G).Monic :=
  (distinguishingPoly_monic_and_natDegree G).1

/-- `distinguishingPoly G` has degree `Fintype.card V`. -/
theorem distinguishingPoly_natDegree (G : SimpleGraph V) [Fintype V] :
    (distinguishingPoly G).natDegree = Fintype.card V :=
  (distinguishingPoly_monic_and_natDegree G).2

/-- `distinguishingPoly G` is nonzero. -/
theorem distinguishingPoly_ne_zero (G : SimpleGraph V) [Fintype V] :
    distinguishingPoly G ≠ 0 :=
  (distinguishingPoly_monic G).ne_zero

/-! ### Complement and Isomorphism Invariance -/

/-- A graph and its complement have the same number of distinguishing $k$-colorings. -/
theorem distinguishingCount_compl (G : SimpleGraph V) (k : ℕ) :
    distinguishingCount Gᶜ k = distinguishingCount G k := by
  rw [distinguishingCount_eq_natCard, distinguishingCount_eq_natCard]
  exact Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c, SimpleGraph.isDistinguishingColoring_compl_iff.mp hc⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c, SimpleGraph.isDistinguishingColoring_compl_iff.mpr hc⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A graph and its complement have the same distinguishing polynomial. -/
theorem distinguishingPoly_compl (G : SimpleGraph V) [Fintype V] :
    distinguishingPoly Gᶜ = distinguishingPoly G := by
  apply eq_distinguishingPoly_of_eval_nat G (distinguishingPoly Gᶜ)
  intro k
  rw [distinguishingPoly_eval_nat, distinguishingCount_compl]

/-- Isomorphic graphs have the same number of distinguishing $k$-colorings. -/
theorem distinguishingCount_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    distinguishingCount G k = distinguishingCount H k := by
  rw [distinguishingCount_eq_natCard, distinguishingCount_eq_natCard]
  exact Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦
        ⟨c ∘ e.symm, (SimpleGraph.Iso.isDistinguishingColoring_iff e.symm c).mpr hc⟩
      invFun := fun ⟨c, hc⟩ ↦
        ⟨c ∘ e, (SimpleGraph.Iso.isDistinguishingColoring_iff e c).mpr hc⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (funext fun v ↦ by simp)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (funext fun w ↦ by simp) }

/-- Isomorphic graphs have the same distinguishing polynomial. -/
theorem distinguishingPoly_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (e : G ≃g H) :
    distinguishingPoly G = distinguishingPoly H := by
  apply eq_distinguishingPoly_of_eval_nat H (distinguishingPoly G)
  intro k
  rw [distinguishingPoly_eval_nat, distinguishingCount_eq_of_iso e]

/-- Isomorphic graphs have the same number of non-equivalent distinguishing $k$-colorings. -/
theorem nonEquivDistinguishingCount_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite W] (e : G ≃g H) (k : ℕ) :
    nonEquivDistinguishingCount G k = nonEquivDistinguishingCount H k := by
  have : Finite V := Finite.of_equiv W e.toEquiv.symm
  have hpos : 0 < Nat.card (H ≃g H) := by
    have : Nonempty (H ≃g H) := ⟨1⟩
    have : Finite (H ≃g H) := finite_aut H
    exact Nat.card_pos
  have haut : Nat.card (G ≃g G) = Nat.card (H ≃g H) :=
    Nat.card_congr
      { toFun := fun f ↦ (e.symm.trans f).trans e
        invFun := fun g ↦ (e.trans g).trans e.symm
        left_inv := fun f ↦ RelIso.ext fun v ↦ by simp
        right_inv := fun g ↦ RelIso.ext fun w ↦ by simp }
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← distinguishingCount_eq_nonEquiv_mul_card_aut_aux,
    ← haut, ← distinguishingCount_eq_nonEquiv_mul_card_aut_aux,
    distinguishingCount_eq_of_iso e]

end Papers.arxiv_2403_19264

end
