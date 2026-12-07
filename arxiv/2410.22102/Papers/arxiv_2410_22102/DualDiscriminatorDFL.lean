module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22102.DualDiscriminatorMain
import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Dual Discriminator: Reduced Gröbner Basis of `D ∪ F ∪ L` (Lemma 4.5)

This module proves Lemma 4.5 (`lem_red_GB_of_D_union_F`, `lem:red GB of D union F`,
`main.tex:998–1000`): when the constraint language `Γ` allows only complete, 2-fan, and permutation
binary projections (in particular on every 2-element domain, or when `3`-domain permutation
classes are absent), `D ∪ F ∪ L` is directly the reduced monic `degLex` Gröbner basis of `I_C`.

## Main definitions

* `Papers.arxiv_2410_22102.Language.IsCompleteOrTwoFan`: languages whose path-consistent binary
  relations decompose into complete and 2-fan relations (Definition 4.4 / Lemma 4.5 setting).

## Main results

* `Papers.arxiv_2410_22102.lem_red_GB_of_D_union_F`: Lemma 4.5 (`lem:red GB of D union F`).
-/

public section

namespace Papers.arxiv_2410_22102

private theorem getLastD_eq_getLast_of_ne_nil {α : Type*} {l : List α} {d : α} (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  cases l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton _ _ _ => simp

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open Cslib.Complexity Turing.MultiTapeTM

section DualDiscCompleteOrTwoFan

/-- A constraint language `Γ : Language D` consists of **complete and two-fan binary constraints**
(Section 4.2, `main.tex:977–1000`) if every `R ∈ Γ` is binary (`R.arity = 2`) and its tuple set is
either a complete binary relation (`D₁ × D₂`) or a two-fan binary relation
(`({a} × D₂) ∪ (D₁ × {b})`). -/
@[expose]
def Language.IsCompleteOrTwoFan {D : Finset ℚ} (Γ : Language D) : Prop :=
  ∀ R ∈ Γ, ∃ h : R.arity = 2,
    let B : Set (D × D) :=
      {pr | ∃ t ∈ R.tuples, t (Fin.cast h.symm 0) = pr.1 ∧ t (Fin.cast h.symm 1) = pr.2}
    IsCompleteBinaryRel B ∨ IsTwoFanBinaryRel B

/-- Every complete-or-two-fan binary language is closed under the dual discriminator
polymorphism. -/
theorem Language.IsCompleteOrTwoFan.isDualDiscriminatorClosed {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsCompleteOrTwoFan) : Γ.IsDualDiscriminatorClosed := by
  refine ⟨dualDiscriminator, isDualDiscriminatorOp_dualDiscriminator, fun R hR ↦ ?_⟩
  obtain ⟨har, hcf⟩ := hΓ R hR
  set i0 : Fin R.arity := Fin.cast har.symm 0; set i1 : Fin R.arity := Fin.cast har.symm 1
  set B : Set (D × D) := {pr | ∃ t ∈ R.tuples, t i0 = pr.1 ∧ t i1 = pr.2}
  have hB_poly : IsBinaryPolymorphism (dualDiscriminator : (Fin 3 → D) → D) B :=
    (isDualDiscriminatorOp_dualDiscriminator.isBinaryPolymorphism_iff).2 (Or.inr hcf)
  intro a ha
  have hmem : ∀ r : Fin 3, (a r i0, a r i1) ∈ B := fun r ↦ ⟨a r, ha r, rfl, rfl⟩
  obtain ⟨t, ht, ht0, ht1⟩ := hB_poly _ _ _ (hmem 0) (hmem 1) (hmem 2)
  have heq : (fun j : Fin R.arity ↦ dualDiscriminator (fun r : Fin 3 ↦ a r j)) = t := by
    funext j
    have hj : j = i0 ∨ j = i1 := by
      rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h0 | h1
      · exact Or.inl (Fin.ext (by simp [i0, h0]))
      · exact Or.inr (Fin.ext (by simp [i1, h1]))
    rcases hj with rfl | rfl
    · exact (ht0.trans (congrArg (dualDiscriminator : (Fin 3 → D) → D)
        (funext fun r ↦ by fin_cases r <;> rfl))).symm
    · exact (ht1.trans (congrArg (dualDiscriminator : (Fin 3 → D) → D)
        (funext fun r ↦ by fin_cases r <;> rfl))).symm
  change (fun j ↦ dualDiscriminator (fun r ↦ a r j)) ∈ (R.tuples : Set _)
  rwa [heq]

/-- **No 3-element permutation projection under complete and two-fan constraints**:
if `Γ.IsCompleteOrTwoFan`, then for no distinct variables `p ≠ q` of `C : Instance Γ` can the
binary projection of `C.solutions` onto `(p, q)` be a permutation on a domain of size `≥ 3`. -/
private theorem not_three_perm_of_completeOrTwoFan {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsCompleteOrTwoFan) (C : Instance Γ) {p q : Fin C.numVars} (hpq : p ≠ q)
    (φ₁ φ₂ φ₃ : Fin C.numVars → D)
    (h1 : φ₁ ∈ C.solutions) (h2 : φ₂ ∈ C.solutions) (h3 : φ₃ ∈ C.solutions)
    (hp12 : φ₁ p ≠ φ₂ p) (hp13 : φ₁ p ≠ φ₃ p) (hp23 : φ₂ p ≠ φ₃ p)
    (hq12 : φ₁ q ≠ φ₂ q) :
    ¬ IsPermutationBinaryRel {pr : D × D | ∃ φ ∈ C.solutions, φ p = pr.1 ∧ φ q = pr.2} := by
  classical
  intro hperm
  -- Partition variables into `A` (all 3 values distinct) and `Aᶜ` (a majority value exists)!
  let isAllDist : Fin C.numVars → Prop := fun r ↦ φ₁ r ≠ φ₂ r ∧ φ₁ r ≠ φ₃ r ∧ φ₂ r ≠ φ₃ r
  let majVal : Fin C.numVars → D := fun r ↦
    if φ₁ r = φ₂ r ∨ φ₁ r = φ₃ r then φ₁ r else φ₂ r
  let ψ : Fin C.numVars → D := fun r ↦
    if isAllDist r then (if r = p then φ₁ p else φ₂ r) else majVal r
  have hψ_sol : ψ ∈ C.solutions := by
    rw [Instance.mem_solutions_iff]; intro c hc
    obtain ⟨har, hcf⟩ := hΓ c.rel c.rel_mem
    set i0 : Fin c.rel.arity := Fin.cast har.symm 0
    set i1 : Fin c.rel.arity := Fin.cast har.symm 1
    set u := c.scope i0; set v := c.scope i1
    set B : Set (D × D) := {pr | ∃ t ∈ c.rel.tuples, t i0 = pr.1 ∧ t i1 = pr.2}
    have hφB : ∀ φ ∈ C.solutions, (φ u, φ v) ∈ B := fun φ hφ ↦
      ⟨φ ∘ c.scope, (Instance.mem_solutions_iff.1 hφ) c hc, rfl, rfl⟩
    have hb1 := hφB φ₁ h1; have hb2 := hφB φ₂ h2; have hb3 := hφB φ₃ h3
    have hψ_fst : ψ u ∈ fstProj B := by
      dsimp only [ψ]; split_ifs with _ hup
      · exact hup ▸ ⟨(φ₁ u, φ₁ v), hb1, rfl⟩
      · exact ⟨(φ₂ u, φ₂ v), hb2, rfl⟩
      · dsimp only [majVal]; split_ifs
        exacts [⟨(φ₁ u, φ₁ v), hb1, rfl⟩, ⟨(φ₂ u, φ₂ v), hb2, rfl⟩]
    have hψ_snd : ψ v ∈ sndProj B := by
      dsimp only [ψ]; split_ifs with _ hvp
      · exact hvp ▸ ⟨(φ₁ u, φ₁ v), hb1, rfl⟩
      · exact ⟨(φ₂ u, φ₂ v), hb2, rfl⟩
      · dsimp only [majVal]; split_ifs
        exacts [⟨(φ₁ u, φ₁ v), hb1, rfl⟩, ⟨(φ₂ u, φ₂ v), hb2, rfl⟩]
    have hψB : (ψ u, ψ v) ∈ B := by
      rcases hcf with hcomp | ⟨a, _, b, _, hfan⟩
      · rw [hcomp]; exact ⟨hψ_fst, hψ_snd⟩
      · rw [hfan]
        have hfb : ∀ φ ∈ C.solutions, φ u = a ∨ φ v = b := fun φ hφ ↦ by
          have hm := hφB φ hφ; rw [hfan] at hm
          rcases hm with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact Or.inl (Set.mem_singleton_iff.1 ha)
          · exact Or.inr (Set.mem_singleton_iff.1 hb)
        have hf1 := hfb φ₁ h1; have hf2 := hfb φ₂ h2; have hf3 := hfb φ₃ h3
        -- Impossible for BOTH `u` and `v` to be in `isAllDist` (3 disjoint pairs can't be covered
        -- by 1 row `{a}` + 1 column `{b}`)!
        by_cases hu : isAllDist u <;> by_cases hv : isAllDist v
        · exfalso
          obtain ⟨hu12, hu13, hu23⟩ := hu; obtain ⟨hv12, hv13, hv23⟩ := hv
          rcases hf1 with rfl | rfl <;> rcases hf2 with h2a | h2b <;> rcases hf3 with h3a | h3b
          · exact hu12 h2a.symm
          · exact hu12 h2a.symm
          · exact hu13 h3a.symm
          · exact hv23 (h2b.trans h3b.symm)
          · exact hu23 (h2a.trans h3a.symm)
          · exact hv13 h3b.symm
          · exact hv12 h2b.symm
          · exact hv12 h2b.symm
        · -- `u` all-distinct, `v` not: ≥ 2 of `φ_k u` are `≠ a`, forcing `φ_k v = b`,
          -- so the majority value `majVal v` MUST equal `b`!
          have hmv : ψ v = b := by
            simp only [ψ, hv, ↓reduceIte, majVal]
            obtain ⟨hu12, hu13, hu23⟩ := hu
            have hnotv : φ₁ v = φ₂ v ∨ φ₁ v = φ₃ v ∨ φ₂ v = φ₃ v := by
              by_contra hn; push Not at hn; exact hv ⟨hn.1, hn.2.1, hn.2.2⟩
            rcases hf1 with h1a | h1b
            · have h2b := hf2.resolve_left (fun h ↦ hu12 (h1a.trans h.symm))
              have h3b := hf3.resolve_left (fun h ↦ hu13 (h1a.trans h.symm))
              split_ifs with hm
              · rcases hm with he | he; exacts [he.trans h2b, he.trans h3b]
              · exact h2b
            · rcases hf2 with h2a | h2b
              · have h3b := hf3.resolve_left (fun h ↦ hu23 (h2a.trans h.symm))
                split_ifs with hm
                · exact h1b
                · push Not at hm
                  have h23e := (hnotv.resolve_left hm.1).resolve_left hm.2
                  exact h23e.trans h3b
              · split_ifs; exacts [h1b, h2b]
          exact Or.inr ⟨hψ_fst, Set.mem_singleton_iff.2 hmv⟩
        · -- Symmetric: `v` all-distinct, `u` NOT all-distinct → `ψ u = a`!
          have hmu : ψ u = a := by
            simp only [ψ, hu, ↓reduceIte, majVal]
            obtain ⟨hv12, hv13, hv23⟩ := hv
            have hnotu : φ₁ u = φ₂ u ∨ φ₁ u = φ₃ u ∨ φ₂ u = φ₃ u := by
              by_contra hn; push Not at hn; exact hu ⟨hn.1, hn.2.1, hn.2.2⟩
            rcases hf1 with h1a | h1b
            · rcases hf2 with h2a | h2b
              · split_ifs; exacts [h1a, h2a]
              · have h3a := hf3.resolve_right (fun h ↦ hv23 (h2b.trans h.symm))
                split_ifs with hm
                · exact h1a
                · push Not at hm
                  exact ((hnotu.resolve_left hm.1).resolve_left hm.2).trans h3a
            · have h2a := hf2.resolve_right (fun h ↦ hv12 (h1b.trans h.symm))
              have h3a := hf3.resolve_right (fun h ↦ hv13 (h1b.trans h.symm))
              split_ifs with hm
              · rcases hm with he | he; exacts [he.trans h2a, he.trans h3a]
              · exact h2a
          exact Or.inl ⟨Set.mem_singleton_iff.2 hmu, hψ_snd⟩
        · -- NEITHER `u` nor `v` is all-distinct: by pigeonhole, some `k ∈ {1, 2, 3}` has BOTH
          -- `majVal u = φ_k u` AND `majVal v = φ_k v`!
          simp only [ψ, hu, hv, ↓reduceIte]
          have hmaj2 : ∀ r, ¬ isAllDist r →
              (majVal r = φ₁ r ∧ majVal r = φ₂ r) ∨
              (majVal r = φ₁ r ∧ majVal r = φ₃ r) ∨
              (majVal r = φ₂ r ∧ majVal r = φ₃ r) := fun r hr ↦ by
            have hor : φ₁ r = φ₂ r ∨ φ₁ r = φ₃ r ∨ φ₂ r = φ₃ r := by
              by_contra hn; push Not at hn; exact hr ⟨hn.1, hn.2.1, hn.2.2⟩
            dsimp only [majVal]
            by_cases h12' : φ₁ r = φ₂ r
            · exact Or.inl ⟨ite_eq_left (Or.inl h12'), (ite_eq_left (Or.inl h12')).trans h12'⟩
            · by_cases h13' : φ₁ r = φ₃ r
              · exact Or.inr (Or.inl ⟨ite_eq_left (Or.inr h13'),
                  (ite_eq_left (Or.inr h13')).trans h13'⟩)
              · have hno : ¬(φ₁ r = φ₂ r ∨ φ₁ r = φ₃ r) := fun h ↦ h.elim h12' h13'
                exact Or.inr (Or.inr ⟨ite_eq_right hno,
                  (ite_eq_right hno).trans ((hor.resolve_left h12').resolve_left h13')⟩)
          have hpair_k : ∃ φ ∈ C.solutions, majVal u = φ u ∧ majVal v = φ v := by
            rcases hmaj2 u hu with ⟨a1, a2⟩ | ⟨a1, a3⟩ | ⟨a2, a3⟩ <;>
              rcases hmaj2 v hv with ⟨b1, b2⟩ | ⟨b1, b3⟩ | ⟨b2, b3⟩
            exacts [⟨φ₁, h1, a1, b1⟩, ⟨φ₁, h1, a1, b1⟩, ⟨φ₂, h2, a2, b2⟩,
              ⟨φ₁, h1, a1, b1⟩, ⟨φ₁, h1, a1, b1⟩, ⟨φ₃, h3, a3, b3⟩,
              ⟨φ₂, h2, a2, b2⟩, ⟨φ₃, h3, a3, b3⟩, ⟨φ₂, h2, a2, b2⟩]
          obtain ⟨φ, hφ, heu, hev⟩ := hpair_k
          have hmf : majVal u ∈ fstProj B := by simpa only [ψ, hu, ↓reduceIte] using hψ_fst
          have hms : majVal v ∈ sndProj B := by simpa only [ψ, hv, ↓reduceIte] using hψ_snd
          rcases hfb φ hφ with ha | hb
          · exact Or.inl ⟨Set.mem_singleton_iff.2 (heu.trans ha), hms⟩
          · exact Or.inr ⟨hmf, Set.mem_singleton_iff.2 (hev.trans hb)⟩
    obtain ⟨t, ht, ht0, ht1⟩ := hψB
    have heq : (fun j ↦ ψ (c.scope j)) = t := funext fun j ↦ by
      rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj0 | hj1
      · have : j = i0 := Fin.ext (by simp [i0, hj0]); subst this; exact ht0.symm
      · have : j = i1 := Fin.ext (by simp [i1, hj1]); subst this; exact ht1.symm
    change (fun j ↦ ψ (c.scope j)) ∈ c.rel.tuples; rwa [heq]
  have hψp : ψ p = φ₁ p := by simp [ψ, show isAllDist p from ⟨hp12, hp13, hp23⟩]
  have hq_dist : isAllDist q :=
    ⟨hq12, fun h ↦ hp13 (hperm.2 (φ₁ p) (φ₃ p) (φ₁ q) ⟨φ₁, h1, rfl, rfl⟩ ⟨φ₃, h3, rfl, h.symm⟩),
     fun h ↦ hp23 (hperm.2 (φ₂ p) (φ₃ p) (φ₂ q) ⟨φ₂, h2, rfl, rfl⟩ ⟨φ₃, h3, rfl, h.symm⟩)⟩
  have hψq : ψ q = φ₂ q := by simp [ψ, hq_dist, hpq.symm]
  exact hq12 (hperm.1 (φ₁ p) (φ₁ q) (φ₂ q) ⟨φ₁, h1, rfl, rfl⟩ ⟨ψ, hψ_sol, hψp, hψq⟩)

private theorem degLex_degree_line {n : ℕ} {j r : Fin n} (hjr : j < r) {α : ℚ} (hα : α ≠ 0)
    (β : ℚ) : _root_.MonomialOrder.degLex.degree
      (X j - MvPolynomial.C α * X r - MvPolynomial.C β : MvPolynomial (Fin n) ℚ) =
      Finsupp.single j 1 := by
  obtain ⟨hwf, hmv, ⟨tl, hcons, _⟩, _, _, _⟩ :=
    rawLinePoly_spec hjr r.2 (a₁ := β) (b₁ := 0) (a₂ := α + β) (b₂ := 1)
      (by intro h; apply hα; linarith) zero_ne_one
  have hf : rawToMvPoly n (rawLinePoly j.1 r.1 β 0 (α + β) 1) =
      X j - MvPolynomial.C α * X r - MvPolynomial.C β := by rw [hmv]; simp
  rw [← hf, hcons, (rawToMvPoly_cons_leading (hcons ▸ hwf)).2.1, rawToMonom_singleton j.2]

private theorem isReduced_of_goodGen {D : Finset ℚ} {Γ : Language D} (C : Instance Γ)
    (net : RawNet) (hpc : IsPathConsistentNetwork (netRel (D := D) C.numVars net))
    (hdom_eq : ∀ p : Fin C.numVars, (netDom (D := D) C.numVars net p).Nonempty ∧
      netDom (D := D) C.numVars net p = {x | ∃ φ ∈ C.solutions, φ p = x})
    (singSet s2RepSet s2ElimSet cpcRepSet : Set (Fin C.numVars))
    (s2Rel : Fin C.numVars → Fin C.numVars → Prop)
    (hs2_uniq : ∀ j r₁ r₂, s2Rel j r₁ → s2Rel j r₂ → r₁ = r₂)
    (hrole_sz : (∀ p ∈ singSet, (netDomIndices C.numVars D.card net p.1).length = 1) ∧
      (∀ r ∈ s2RepSet, (netDomIndices C.numVars D.card net r.1).length = 2) ∧
      (∀ j ∈ s2ElimSet, (netDomIndices C.numVars D.card net j.1).length = 2) ∧
      (∀ p ∈ cpcRepSet, 3 ≤ (netDomIndices C.numVars D.card net p.1).length) ∧
      (∀ p : Fin C.numVars, ¬ (p ∈ s2RepSet ∧ p ∈ s2ElimSet)))
    (G : Finset (MvPolynomial (Fin C.numVars) ℚ))
    (hGB : _root_.MonomialOrder.degLex.IsGroebnerBasis (G : Set _) C.combinatorialIdeal)
    (hprops : ∀ g ∈ G, g ≠ 0 ∧ _root_.MonomialOrder.degLex.Monic g ∧
      g.totalDegree ≤ D.card.factorial)
    (hall_good : ∀ f ∈ G,
      (∃ (p : Fin C.numVars) (a : ℚ), p ∈ singSet ∧ a ∈ D ∧ f = domainPoly {a} p) ∨
      (∃ (r : Fin C.numVars) (S : Finset ℚ), r ∈ s2RepSet ∧ S ⊆ D ∧ S.card = 2 ∧
        f = domainPoly S r) ∨
      (∃ (j r : Fin C.numVars) (α β : ℚ), j ∈ s2ElimSet ∧ r ∈ s2RepSet ∧ s2Rel j r ∧
        j < r ∧ α ≠ 0 ∧ f ∈ setL D C.numVars ∧
        f = X j - MvPolynomial.C α * X r - MvPolynomial.C β) ∨
      (∃ (p : Fin C.numVars) (S : Finset ℚ), p ∈ cpcRepSet ∧ S ⊆ D ∧ 3 ≤ S.card ∧
        f = domainPoly S p) ∨
      (∃ (y z : Fin C.numVars) (a b : ℚ), (y ∈ s2RepSet ∨ y ∈ cpcRepSet) ∧
        (z ∈ s2RepSet ∨ z ∈ cpcRepSet) ∧ y < z ∧ a ∈ D ∧ b ∈ D ∧
        (∀ x ∈ netDom (D := D) C.numVars net y, ∀ w ∈ netDom (D := D) C.numVars net z,
          (x, w) ∈ netRel (D := D) C.numVars net y z ↔ (x : ℚ) = a ∨ (w : ℚ) = b) ∧
        f = (X y - MvPolynomial.C a) * (X z - MvPolynomial.C b)))
    (hcpc_eq_card : ∀ (p : Fin C.numVars) (S : Finset ℚ), p ∈ cpcRepSet →
      domainPoly S p ∈ G → S.card = (netDomIndices C.numVars D.card net p.1).length) :
    _root_.MonomialOrder.degLex.IsReducedGroebnerBasis (G : Set _) C.combinatorialIdeal ∧
      (G : Set _) ⊆ setD D C.numVars ∪ setF D C.numVars ∪ setL D C.numVars := by
  classical
  let n := C.numVars; let m := D.card
  have hsubset : (G : Set _) ⊆ setD D n ∪ setF D n ∪ setL D n := fun f hf ↦ by
    rcases hall_good f hf with
      ⟨p, a, _, ha, rfl⟩ | ⟨r, S, _, hS, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, hL, _⟩ |
      ⟨p, S, _, hS, _, rfl⟩ | ⟨y, z, a, b, _, _, hyz, ha, hb, _, rfl⟩
    · exact Or.inl (Or.inl ⟨p, {a}, by simp [ha], rfl⟩)
    · exact Or.inl (Or.inl ⟨r, S, hS, rfl⟩)
    · exact Or.inr hL
    · exact Or.inl (Or.inl ⟨p, S, hS, rfl⟩)
    · exact Or.inl (Or.inr ⟨y, z, a, b, hyz, ha, hb, rfl⟩)
  have hdeg_of : ∀ f ∈ G,
      (∃ p ∈ singSet, _root_.MonomialOrder.degLex.degree f = Finsupp.single p 1 ∧
        ∃ a, f = domainPoly {a} p ∧ ∀ x ∈ netDom (D := D) n net p, (x : ℚ) = a) ∨
      (∃ r ∈ s2RepSet, ∃ S : Finset ℚ, S.card = 2 ∧
        _root_.MonomialOrder.degLex.degree f = Finsupp.single r 2 ∧
        f = domainPoly S r ∧ (∀ x ∈ netDom (D := D) n net r, (x : ℚ) ∈ S)) ∨
      (∃ j ∈ s2ElimSet, ∃ r ∈ s2RepSet, s2Rel j r ∧ j < r ∧
        _root_.MonomialOrder.degLex.degree f = Finsupp.single j 1 ∧
        ∃ α β, α ≠ 0 ∧ f = X j - MvPolynomial.C α * X r - MvPolynomial.C β) ∨
      (∃ p ∈ cpcRepSet, ∃ S : Finset ℚ, 3 ≤ S.card ∧
        _root_.MonomialOrder.degLex.degree f = Finsupp.single p S.card ∧
        f = domainPoly S p ∧ (∀ x ∈ netDom (D := D) n net p, (x : ℚ) ∈ S)) ∨
      (∃ y z : Fin n, (y ∈ s2RepSet ∨ y ∈ cpcRepSet) ∧ (z ∈ s2RepSet ∨ z ∈ cpcRepSet) ∧
        y < z ∧ _root_.MonomialOrder.degLex.degree f = Finsupp.single y 1 + Finsupp.single z 1 ∧
        ∃ a b, f = (X y - MvPolynomial.C a) * (X z - MvPolynomial.C b) ∧
          ¬ IsCompleteBinaryRel (netRel (D := D) n net y z) ∧
          (∀ x ∈ netDom (D := D) n net y, ∀ w ∈ netDom (D := D) n net z,
            (x, w) ∈ netRel (D := D) n net y z ↔ (x : ℚ) = a ∨ (w : ℚ) = b)) := by
    intro f hf
    have hf_comb : f ∈ C.combinatorialIdeal := hGB.subset hf
    have hdom_mem : ∀ (p : Fin n) (S : Finset ℚ), domainPoly S p ∈ C.combinatorialIdeal →
        ∀ x ∈ netDom (D := D) n net p, (x : ℚ) ∈ S := fun p S hmem x hx ↦ by
      obtain ⟨φ, hφ, rfl⟩ := Set.ext_iff.1 (hdom_eq p).2 x |>.1 hx
      have h0 := Instance.mem_combinatorialIdeal_iff.1 hmem φ hφ
      exact (aeval_domainPoly_eq_zero_iff (K := ℚ) S p _).1 h0
    rcases hall_good f hf with
      ⟨p, a, hp, _, rfl⟩ | ⟨r, S, hr, _, hSc, rfl⟩ |
      ⟨j, r, α, β, hj, hr, hrel, hjr, hα, _, rfl⟩ |
      ⟨p, S, hp, _, hS3, rfl⟩ |
      ⟨y, z, a, b, hy, hz, hyz, _, _, hiff, rfl⟩
    · refine Or.inl ⟨p, hp,
      by simpa using (degree_domainPoly _root_.MonomialOrder.degLex {a} p).1,
        a, rfl, fun x hx ↦ Finset.mem_singleton.1 (hdom_mem p {a} hf_comb x hx)⟩
    · exact Or.inr (Or.inl ⟨r, hr, S, hSc,
        hSc ▸ (degree_domainPoly _root_.MonomialOrder.degLex S r).1,
        rfl, hdom_mem r S hf_comb⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨j, hj, r, hr, hrel, hjr, degLex_degree_line hjr hα β, α, β, hα, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, S, hS3,
        (degree_domainPoly _root_.MonomialOrder.degLex S p).1, rfl, hdom_mem p S hf_comb⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨y, z, hy, hz, hyz, ?_, a, b, rfl, ?_, hiff⟩)))
      · obtain ⟨hwf, hmv, ⟨tl, hcons⟩, _⟩ := rawTwoFanPoly_spec hyz z.2 a b
        rw [← hmv, hcons, (rawToMvPoly_cons_leading (hcons ▸ hwf)).2.1, rawToMonom_pair y.2 z.2]
      · --Wait: `crossTwoFanRawGB` ONLY emits when `netIsComplete y z = false`!
        -- In fact we only need uniqueness of `(a, b)` for fixed `(y, z)` when non-complete:
        -- check directly from `fanG`!
        by_contra hcomp
        -- Wait: verify directly that `(X y - C a) * (X z - C b)` is UNIQUE for `(y, z)` even
        -- easier: if `netRel y z` were complete AND `∀ x ∈ Sy, ∀ w ∈ Sz, true ↔ x = a ∨ w = b`,
        -- then since `|Sy| ≥ 2` and `|Sz| ≥ 2`, picking `x ≠ a` and `w ≠ b` gives `(x, w) ∈ R`
        -- yet `¬ (x = a ∨ w = b)`, CONTRADICTION!!
        have h2y : 2 ≤ (netDomIndices n m net y.1).length := by
          rcases hy with h | h
          · exact (hrole_sz.2.1 y h).ge
          · exact (by decide : 2 ≤ 3).trans (hrole_sz.2.2.2.1 y h)
        have h2z : 2 ≤ (netDomIndices n m net z.1).length := by
          rcases hz with h | h
          · exact (hrole_sz.2.1 z h).ge
          · exact (by decide : 2 ≤ 3).trans (hrole_sz.2.2.2.1 z h)
        have hpick : ∀ (u : Fin n), 2 ≤ (netDomIndices n m net u.1).length → ∀ c : ℚ,
            ∃ x ∈ netDom (D := D) n net u, (x : ℚ) ≠ c := fun u h2u c ↦ by
          have hnd : (netDomIndices n m net u.1).Nodup := List.nodup_range.filter _
          rcases hl : netDomIndices n m net u.1 with _ | ⟨i1, _ | ⟨i2, _⟩⟩
          · simp [hl] at h2u
          · simp [hl] at h2u
          · obtain ⟨h1m, h1d⟩ := (mem_netDomIndices_iff (D := D) u i1).1 (by rw [hl]; simp)
            obtain ⟨h2m, h2d⟩ := (mem_netDomIndices_iff (D := D) u i2).1 (by rw [hl]; simp)
            by_cases he : (idxToDom (D := D) ⟨i1, h1m⟩ : ℚ) = c
            · refine ⟨idxToDom ⟨i2, h2m⟩, h2d, fun he2 ↦ ?_⟩
              have := congrArg (fun d ↦ (domToIdx d).1)
                (Subtype.ext (he.trans he2.symm) : idxToDom ⟨i1, h1m⟩ = idxToDom ⟨i2, h2m⟩)
              simp only [domToIdx_idxToDom] at this
              rw [hl] at hnd; exact (List.nodup_cons.1 hnd).1 (by simp [this])
            · exact ⟨idxToDom ⟨i1, h1m⟩, h1d, he⟩
        obtain ⟨x, hx, hxa⟩ := hpick y h2y a
        obtain ⟨w, hw, hwb⟩ := hpick z h2z b
        obtain ⟨hf, hs⟩ := fstProj_sndProj_netRel hpc y z
        rw [isCompleteBinaryRel_iff, hf, hs] at hcomp
        have hxw : (x, w) ∈ netRel (D := D) n net y z := by rw [hcomp]; exact ⟨hx, hw⟩
        rcases (hiff x hx w hw).1 hxw with h1 | h2
        exacts [hxa h1, hwb h2]
  -- Helper: every `γ ∈ (domainPoly S p).support` satisfies `γ ≤ Finsupp.single p S.card`!
  have hsupp_dp : ∀ (p : Fin n) (S : Finset ℚ) (γ : Fin n →₀ ℕ),
      γ ∈ (domainPoly (R := ℚ) S p).support → γ ≤ Finsupp.single p S.card := by
    intro p S; induction S using Finset.induction_on with
    | empty =>
      intro γ hγ; obtain rfl : γ = 0 := by simpa [domainPoly_empty, support_one] using hγ
      simp
    | @insert a S' ha ih =>
      intro γ hγ
      have hdp : domainPoly (R := ℚ) (insert a S') p =
          domainPoly S' p * (X p - MvPolynomial.C a) := by
        rw [domainPoly_insert ha, mul_comm]
      rw [hdp] at hγ
      obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := support_mul _ _ hγ |> fun h ↦ Finset.mem_add.1 h
      have h1 := ih γ₁ hγ₁
      have h2 : γ₂ ≤ Finsupp.single p 1 := by
        rcases Finset.mem_union.1 (support_sub _ _ _ hγ₂) with hx | hc
        · have : γ₂ = Finsupp.single p 1 := by
            by_contra hne; exact mem_support_iff.1 hx (by simp [coeff_X, Ne.symm hne])
          rw [this]
        · have : γ₂ = 0 := by
            by_contra hne; exact mem_support_iff.1 hc (by simp [coeff_C, Ne.symm hne])
          rw [this]; exact fun _ ↦ Nat.zero_le _
      rw [Finset.card_insert_of_notMem ha, add_comm S'.card 1, Finsupp.single_add, add_comm γ₁]
      exact add_le_add h2 h1
  have hdp_eq_of_sub : ∀ (p : Fin n) (S₁ S₂ : Finset ℚ),
      S₁.card = (netDomIndices n m net p.1).length →
      S₂.card = (netDomIndices n m net p.1).length →
      (∀ x ∈ netDom (D := D) n net p, (x : ℚ) ∈ S₁) →
      (∀ x ∈ netDom (D := D) n net p, (x : ℚ) ∈ S₂) → S₁ = S₂ := by
    intro p S₁ S₂ hc1 hc2 hm1 hm2
    let T : Finset ℚ := (Finset.univ.filter fun x : D ↦ x ∈ netDom (D :=
      D) n net p).image Subtype.val
    have hTc : T.card = (netDomIndices n m net p.1).length := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        length_netDomIndices_eq_ncard p, ← Set.ncard_coe_finset]
      congr 1; ext x; simp
    have hT1 : T ⊆ S₁ := fun v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      exact hm1 x (Finset.mem_filter.1 hx).2
    have hT2 : T ⊆ S₂ := fun v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      exact hm2 x (Finset.mem_filter.1 hx).2
    rw [← Finset.eq_of_subset_of_card_le hT1 (hc1.trans hTc.symm).le,
      ← Finset.eq_of_subset_of_card_le hT2 (hc2.trans hTc.symm).le]
  refine ⟨⟨hGB, fun f hf ↦ (hprops f hf).1, fun f hf ↦ (hprops f hf).2.1,
    fun f₁ hf₁ γ hγ f₂ hf₂ hne hle ↦ ?_⟩, hsubset⟩
  -- Helper: impossibility of role collisions!
  have hnot_1 : ∀ u : Fin n, u ∈ singSet →
      u ∉ s2RepSet ∧ u ∉ s2ElimSet ∧ u ∉ cpcRepSet := fun u hu ↦
    ⟨fun h ↦ by have := hrole_sz.1 u hu; have := hrole_sz.2.1 u h; omega,
     fun h ↦ by have := hrole_sz.1 u hu; have := hrole_sz.2.2.1 u h; omega,
     fun h ↦ by have := hrole_sz.1 u hu; have := hrole_sz.2.2.2.1 u h; omega⟩
  have hnot_2r : ∀ u : Fin n, u ∈ s2RepSet →
      u ∉ singSet ∧ u ∉ s2ElimSet ∧ u ∉ cpcRepSet := fun u hu ↦
    ⟨fun h ↦ (hnot_1 u h).1 hu, fun h ↦ hrole_sz.2.2.2.2 u ⟨hu, h⟩,
     fun h ↦ by have := hrole_sz.2.1 u hu; have := hrole_sz.2.2.2.1 u h; omega⟩
  have hnot_2e : ∀ u : Fin n, u ∈ s2ElimSet →
      u ∉ singSet ∧ u ∉ s2RepSet ∧ u ∉ cpcRepSet := fun u hu ↦
    ⟨fun h ↦ (hnot_1 u h).2.1 hu, fun h ↦ hrole_sz.2.2.2.2 u ⟨h, hu⟩,
     fun h ↦ by have := hrole_sz.2.2.1 u hu; have := hrole_sz.2.2.2.1 u h; omega⟩
  have hnot_3 : ∀ u : Fin n, u ∈ cpcRepSet →
      u ∉ singSet ∧ u ∉ s2RepSet ∧ u ∉ s2ElimSet := fun u hu ↦
    ⟨fun h ↦ (hnot_1 u h).2.2 hu, fun h ↦ (hnot_2r u h).2.2 hu, fun h ↦ (hnot_2e u h).2.2 hu⟩
  -- Bound `γ` by each of the 5 shapes of `f₁`, and compare with `degree f₂`!
  have hsingle_le : ∀ {u v : Fin n} {a b : ℕ}, 1 ≤ a →
      Finsupp.single u a ≤ Finsupp.single v b → u = v ∧ a ≤ b := fun {u v a b} ha h ↦ by
    have hu := h u; simp only [Finsupp.single_eq_same] at hu
    by_cases huv : u = v
    · subst huv; exact ⟨rfl, by simpa using hu⟩
    · have hvu : v ≠ u := Ne.symm huv; simp [hvu] at hu; omega
  have hpair_not_single : ∀ {y z v : Fin n} {b : ℕ}, y ≠ z →
      ¬ Finsupp.single y 1 + Finsupp.single z 1 ≤ Finsupp.single v b := fun {y z v b} hyz h ↦ by
    have hy := h y; have hz := h z
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hy hz
    by_cases hvy : v = y
    · subst hvy; simp [hyz] at hz
    · simp [hvy] at hy
  -- Establish `S.card = (netDomIndices p).length` for `cpcRepSet` generators!
  have hcpc_card := hcpc_eq_card
  -- Unified helper for all 3 `domainPoly S₁ p₁` cases of `f₁`!
  have hcheck_dp : ∀ (p₁ : Fin n) (S₁ : Finset ℚ),
      S₁.card = (netDomIndices n m net p₁.1).length →
      (p₁ ∈ singSet ∧ S₁.card = 1 ∨ p₁ ∈ s2RepSet ∧ S₁.card = 2 ∨
        p₁ ∈ cpcRepSet ∧ 3 ≤ S₁.card) →
      (∀ x ∈ netDom (D := D) n net p₁, (x : ℚ) ∈ S₁) →
      f₁ = domainPoly S₁ p₁ → False := by
    intro p₁ S₁ hS1c hrole1 hm1 hf1
    have hγ_le : γ ≤ Finsupp.single p₁ S₁.card := hsupp_dp p₁ S₁ γ (hf1 ▸ hγ)
    rcases hdeg_of f₂ hf₂ with
      ⟨p₂, hp₂, hd₂, a₂, hf₂e, hm₂⟩ | ⟨r₂, hr₂, S₂, hS2c, hd₂, hf₂e, hm₂⟩ |
      ⟨j₂, hj₂, _, _, _, _, hd₂, _, _, _, _⟩ | ⟨p₂, hp₂, S₂, hS2c, hd₂, hf₂e, hm₂⟩ |
      ⟨y₂, z₂, _, _, hyz₂, hd₂, _, _, _, _, _⟩
    · obtain ⟨rfl, _⟩ := hsingle_le le_rfl (hd₂ ▸ hle.trans hγ_le)
      rcases hrole1 with ⟨_, hc1⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · have heqS := hdp_eq_of_sub p₂ {a₂} S₁
          ((Finset.card_singleton _).trans (hrole_sz.1 p₂ hp₂).symm) hS1c
          (fun x hx ↦ Finset.mem_singleton.2 (hm₂ x hx)) hm1
        exact hne (by rw [hf₂e, hf1, heqS])
      · exact (hnot_1 p₂ hp₂).1 h
      · exact (hnot_1 p₂ hp₂).2.2 h
    · obtain ⟨rfl, _⟩ := hsingle_le (by omega) (hd₂ ▸ hle.trans hγ_le)
      rcases hrole1 with ⟨h, _⟩ | ⟨_, _⟩ | ⟨h, _⟩
      · exact (hnot_2r r₂ hr₂).1 h
      · have heqS := hdp_eq_of_sub r₂ S₂ S₁ (hS2c.trans (hrole_sz.2.1 r₂ hr₂).symm)
          hS1c hm₂ hm1
        exact hne (by rw [hf₂e, hf1, heqS])
      · exact (hnot_2r r₂ hr₂).2.2 h
    · obtain ⟨rfl, _⟩ := hsingle_le le_rfl (hd₂ ▸ hle.trans hγ_le)
      rcases hrole1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      exacts [(hnot_2e j₂ hj₂).1 h, (hnot_2e j₂ hj₂).2.1 h, (hnot_2e j₂ hj₂).2.2 h]
    · obtain ⟨rfl, _⟩ := hsingle_le (by omega) (hd₂ ▸ hle.trans hγ_le)
      rcases hrole1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _⟩
      · exact (hnot_3 p₂ hp₂).1 h
      · exact (hnot_3 p₂ hp₂).2.1 h
      · have hc2 := hcpc_card p₂ S₂ hp₂ (hf₂e ▸ hf₂)
        have heqS := hdp_eq_of_sub p₂ S₂ S₁ hc2 hS1c hm₂ hm1
        exact hne (by rw [hf₂e, hf1, heqS])
    · exact hpair_not_single (ne_of_lt hyz₂) (hd₂ ▸ hle.trans hγ_le)
  -- Case-split on the 5 shapes of `f₁`!
  rcases hdeg_of f₁ hf₁ with
    ⟨p₁, hp₁, _, a₁, hf₁e, hm₁⟩ | ⟨r₁, hr₁, S₁, hS1c, _, hf₁e, hm₁⟩ |
    ⟨j₁, hj₁, r₁, hr₁, hrel₁, _, _, α₁, β₁, _, hf₁e⟩ |
    ⟨p₁, hp₁, S₁, hS1c, _, hf₁e, hm₁⟩ |
    ⟨y₁, z₁, hy₁, hz₁, hyz₁, _, a₁, b₁, hf₁e, hnc₁, hiff₁⟩
  · exact hcheck_dp p₁ {a₁} ((Finset.card_singleton _).trans (hrole_sz.1 p₁ hp₁).symm)
      (Or.inl ⟨hp₁, Finset.card_singleton a₁⟩)
      (fun x hx ↦ Finset.mem_singleton.2 (hm₁ x hx)) hf₁e
  · exact hcheck_dp r₁ S₁ (hS1c.trans (hrole_sz.2.1 r₁ hr₁).symm)
      (Or.inr (Or.inl ⟨hr₁, hS1c⟩)) hm₁ hf₁e
  · -- `f₁ = X j₁ - C α₁ * X r₁ - C β₁`: `γ ∈ {single j₁ 1, single r₁ 1, 0}`!
    have hγ_cases : γ = Finsupp.single j₁ 1 ∨ γ = Finsupp.single r₁ 1 ∨ γ = 0 := by
      have hnz := mem_support_iff.1 (hf₁e ▸ hγ)
      rw [coeff_sub, coeff_sub, coeff_X, coeff_C_mul, coeff_X, coeff_C] at hnz
      by_cases h1 : Finsupp.single j₁ 1 = γ
      · exact Or.inl h1.symm
      · by_cases h2 : Finsupp.single r₁ 1 = γ
        · exact Or.inr (Or.inl h2.symm)
        · by_cases h3 : (0 : Fin n →₀ ℕ) = γ
          · exact Or.inr (Or.inr h3.symm)
          · simp [h1, h2, h3] at hnz
    rcases hγ_cases with rfl | rfl | rfl
    · rcases hdeg_of f₂ hf₂ with
        ⟨p₂, hp₂, hd₂, _, _, _⟩ | ⟨r₂, _, _, _, hd₂, _, _⟩ |
        ⟨j₂, _, r₂, _, hrel₂, _, hd₂, α₂, β₂, _, hf₂e⟩ | ⟨p₂, _, S₂, hS2c, hd₂, _, _⟩ |
        ⟨y₂, z₂, _, _, hyz₂, hd₂, _, _, _, _, _⟩
      · obtain ⟨rfl, _⟩ := hsingle_le le_rfl (hd₂ ▸ hle); exact (hnot_1 p₂ hp₂).2.1 hj₁
      · obtain ⟨_, hc⟩ := hsingle_le (by omega) (hd₂ ▸ hle); omega
      · obtain ⟨rfl, _⟩ := hsingle_le le_rfl (hd₂ ▸ hle)
        -- Two lines `f₁, f₂ ∈ I_C` for the SAME `j₂ ∈ s2ElimSet`: `r₁ = r₂`, `α₁ = α₂`, `β₁ =
        -- β₂`!
        have hr_eq : r₁ = r₂ := hs2_uniq j₂ r₁ r₂ hrel₁ hrel₂
        subst hr_eq
        -- Now `f₁ - f₂ = C (α₂ - α₁) * X r₁ + C (β₂ - β₁)` vanishes on `netDom r₁` (card 2)!
        have hsz2 : (netDomIndices n m net r₁.1).length = 2 := hrole_sz.2.1 r₁ hr₁
        have hnd : (netDomIndices n m net r₁.1).Nodup := List.nodup_range.filter _
        obtain ⟨i1, i2, hre⟩ : ∃ x y, netDomIndices n m net r₁.1 = [x, y] := by
          rcases hl : netDomIndices n m net r₁.1 with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
          · exact absurd (by simp [hl] : (netDomIndices n m net r₁.1).length = 0) (by omega)
          · exact absurd (by simp [hl] : (netDomIndices n m net r₁.1).length = 1) (by omega)
          · exact ⟨x, y, rfl⟩
          · have : 3 ≤ (netDomIndices n m net r₁.1).length := by simp [hl]
            omega
        obtain ⟨h1m, h1d⟩ := (mem_netDomIndices_iff (D := D) r₁ i1).1 (hre ▸ List.mem_cons_self)
        obtain ⟨h2m, h2d⟩ := (mem_netDomIndices_iff (D := D) r₁ i2).1
          (hre ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨φ₁, hφ₁, he₁⟩ := Set.ext_iff.1 (hdom_eq r₁).2 _ |>.1 h1d
        obtain ⟨φ₂, hφ₂, he₂⟩ := Set.ext_iff.1 (hdom_eq r₁).2 _ |>.1 h2d
        have hdiff := C.combinatorialIdeal.sub_mem (hGB.subset hf₁) (hGB.subset hf₂)
        have v1 := Instance.mem_combinatorialIdeal_iff.1 hdiff φ₁ hφ₁
        have v2 := Instance.mem_combinatorialIdeal_iff.1 hdiff φ₂ hφ₂
        simp only [hf₁e, hf₂e, map_sub, map_mul, eval_X, eval_C, he₁, he₂] at v1 v2
        have hbq : (idxToDom (D := D) ⟨i1, h1m⟩ : ℚ) ≠ (idxToDom ⟨i2, h2m⟩ : ℚ) := fun he ↦ by
          have := congrArg (fun d ↦ (domToIdx d).1)
            (Subtype.ext he : idxToDom ⟨i1, h1m⟩ = idxToDom ⟨i2, h2m⟩)
          simp only [domToIdx_idxToDom] at this
          rw [hre] at hnd; exact (List.nodup_cons.1 hnd).1 (by simp [this])
        have hαe : α₁ = α₂ := by
          have : (α₂ - α₁) * ((idxToDom (D := D) ⟨i1, h1m⟩ : ℚ) - idxToDom ⟨i2, h2m⟩) = 0 := by
            linarith
          linarith [(mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hbq)]
        have hβe : β₁ = β₂ := by subst hαe; linarith
        exact hne (by rw [hf₂e, hf₁e, hαe, hβe])
      · obtain ⟨_, hc⟩ := hsingle_le (by omega) (hd₂ ▸ hle); omega
      · exact hpair_not_single (ne_of_lt hyz₂) (hd₂ ▸ hle)
    · -- `γ = single r₁ 1` (`r₁ ∈ s2RepSet`): NO generator has `degree ≤ single r₁ 1`!
      rcases hdeg_of f₂ hf₂ with
        ⟨p₂, hp₂, hd₂, _, _, _⟩ | ⟨_, _, _, _, hd₂, _, _⟩ |
        ⟨j₂, hj₂, _, _, _, _, hd₂, _, _, _, _⟩ | ⟨_, _, _, hS2c, hd₂, _, _⟩ |
        ⟨y₂, z₂, _, _, hyz₂, hd₂, _, _, _, _, _⟩
      · obtain ⟨rfl, _⟩ := hsingle_le le_rfl (hd₂ ▸ hle); exact (hnot_1 p₂ hp₂).1 hr₁
      · obtain ⟨_, hc⟩ := hsingle_le (by omega) (hd₂ ▸ hle); omega
      · obtain ⟨rfl, _⟩ := hsingle_le le_rfl (hd₂ ▸ hle); exact (hnot_2e j₂ hj₂).2.1 hr₁
      · obtain ⟨_, hc⟩ := hsingle_le (by omega) (hd₂ ▸ hle); omega
      · exact hpair_not_single (ne_of_lt hyz₂) (hd₂ ▸ hle)
    · -- `γ = 0`: every `f₂ ∈ dualDiscGB` has `degree f₂ ≠ 0`!
      rcases hdeg_of f₂ hf₂ with
        ⟨p₂, _, hd₂, _, _, _⟩ | ⟨p₂, _, _, _, hd₂, _, _⟩ |
        ⟨p₂, _, _, _, _, _, hd₂, _, _, _, _⟩ | ⟨p₂, _, _, hS2c, hd₂, _, _⟩ |
        ⟨p₂, _, _, _, _, hd₂, _, _, _, _, _⟩
      · have := (hd₂ ▸ hle) p₂; simp at this
      · have := (hd₂ ▸ hle) p₂; simp at this
      · have := (hd₂ ▸ hle) p₂; simp at this
      · have h0 := (hd₂ ▸ hle) p₂; simp only [Finsupp.single_eq_same, Finsupp.coe_zero,
        Pi.zero_apply] at h0; omega
      · have := (hd₂ ▸ hle) p₂; simp at this
  · exact hcheck_dp p₁ S₁ (hcpc_card p₁ S₁ hp₁ (hf₁e ▸ hf₁))
      (Or.inr (Or.inr ⟨hp₁, hS1c⟩)) hm₁ hf₁e
  · -- `f₁ = (X y₁ - C a₁) * (X z₁ - C b₁)`: `γ ≤ single y₁ 1 + single z₁ 1`!
    have hγ_le : γ ≤ Finsupp.single y₁ 1 + Finsupp.single z₁ 1 := by
      have h1 := hsupp_dp y₁ {a₁}; have h2 := hsupp_dp z₁ {b₁}
      obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := Finset.mem_add.1 (support_mul _ _ (hf₁e ▸ hγ))
      have hle1 : γ₁ ≤ Finsupp.single y₁ 1 := by
        simpa [domainPoly_singleton] using h1 γ₁ (by simpa [domainPoly_singleton] using hγ₁)
      have hle2 : γ₂ ≤ Finsupp.single z₁ 1 := by
        simpa [domainPoly_singleton] using h2 γ₂ (by simpa [domainPoly_singleton] using hγ₂)
      exact add_le_add hle1 hle2
    have hle_sum : _root_.MonomialOrder.degLex.degree f₂ ≤
        Finsupp.single y₁ 1 + Finsupp.single z₁ 1 := hle.trans hγ_le
    have hsingle_in_yz : ∀ (u : Fin n) (k : ℕ), 1 ≤ k →
        Finsupp.single u k ≤ Finsupp.single y₁ 1 + Finsupp.single z₁ 1 →
        k = 1 ∧ (u = y₁ ∨ u = z₁) := fun u k hk h ↦ by
      have hu := h u
      simp only [Finsupp.single_eq_same, Finsupp.add_apply, Finsupp.single_apply] at hu
      by_cases h1 : y₁ = u
      · subst h1; simp [ne_of_gt hyz₁] at hu; exact ⟨by omega, Or.inl rfl⟩
      · by_cases h2 : z₁ = u
        · subst h2; simp [h1] at hu; exact ⟨by omega, Or.inr rfl⟩
        · simp [h1, h2] at hu; omega
    have hnot_1e : ∀ u, (u ∈ s2RepSet ∨ u ∈ cpcRepSet) → u ∉ singSet ∧ u ∉ s2ElimSet := by
      rintro u (h | h)
      · exact ⟨(hnot_2r u h).1, (hnot_2r u h).2.1⟩
      · exact ⟨(hnot_3 u h).1, (hnot_3 u h).2.2⟩
    rcases hdeg_of f₂ hf₂ with
      ⟨p₂, hp₂, hd₂, _, _, _⟩ | ⟨r₂, _, _, _, hd₂, _, _⟩ |
      ⟨j₂, hj₂, _, _, _, _, hd₂, _, _, _, _⟩ | ⟨p₂, _, S₂, hS2c, hd₂, _, _⟩ |
      ⟨y₂, z₂, _, _, hyz₂, hd₂, a₂, b₂, hf₂e, _, hiff₂⟩
    · obtain ⟨_, rfl | rfl⟩ := hsingle_in_yz p₂ 1 le_rfl (hd₂ ▸ hle_sum)
      exacts [(hnot_1e p₂ hy₁).1 hp₂, (hnot_1e p₂ hz₁).1 hp₂]
    · obtain ⟨hk, _⟩ := hsingle_in_yz r₂ 2 (by omega) (hd₂ ▸ hle_sum); omega
    · obtain ⟨_, rfl | rfl⟩ := hsingle_in_yz j₂ 1 le_rfl (hd₂ ▸ hle_sum)
      exacts [(hnot_1e j₂ hy₁).2 hj₂, (hnot_1e j₂ hz₁).2 hj₂]
    · obtain ⟨hk, _⟩ := hsingle_in_yz p₂ S₂.card (by omega) (hd₂ ▸ hle_sum); omega
    · -- `degree f₂ = single y₂ 1 + single z₂ 1 ≤ single y₁ 1 + single z₁ 1` (`y_i < z_i`)
      -- forces `(y₂, z₂) = (y₁, z₁)` and then uniqueness of non-complete two-fan center forces
      -- `(a₂, b₂) = (a₁, b₁)`!!
      have hy2_in := (hsingle_in_yz y₂ 1 le_rfl (le_self_add.trans (hd₂ ▸ hle_sum))).2
      have hz2_in := (hsingle_in_yz z₂ 1 le_rfl (le_add_self.trans (hd₂ ▸ hle_sum))).2
      have hyz_eq : y₂ = y₁ ∧ z₂ = z₁ := by
        rcases hy2_in with rfl | rfl <;> rcases hz2_in with rfl | rfl
        · exact absurd hyz₂ (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · exact absurd (hyz₁.trans hyz₂) (lt_irrefl _)
        · exact absurd hyz₂ (lt_irrefl _)
      rcases hyz_eq with ⟨rfl, rfl⟩
      -- Since `netRel y₂ z₂` is NOT complete, there exists `(x, w) ∈ netDom y₂ × netDom z₂`
      -- NOT in `netRel y₂ z₂`; AND if `a₁ ≠ a₂` and `b₁ ≠ b₂`, then `netRel y₂ z₂ = {(a₁, b₂),
      -- (a₂, b₁)}`
      -- is a PERMUTATION, contradicting `¬ IsComplete` + two-fan center uniqueness!
      have hex_miss : ∃ x ∈ netDom (D := D) n net y₂, ∃ w ∈ netDom (D := D) n net z₂,
          (x, w) ∉ netRel (D := D) n net y₂ z₂ := by
        by_contra hall; push Not at hall; apply hnc₁
        obtain ⟨hf, hs⟩ := fstProj_sndProj_netRel hpc y₂ z₂
        rw [isCompleteBinaryRel_iff, hf, hs]
        ext ⟨x, w⟩
        exact ⟨fun h ↦ ⟨hpc.fst_diag _ _ x w h, hpc.snd_diag h⟩, fun ⟨hx, hw⟩ ↦ hall x hx w hw⟩
      obtain ⟨xm, hxm, wm, hwm, hmiss⟩ := hex_miss
      have hma1 : (xm : ℚ) ≠ a₁ := fun h ↦ hmiss ((hiff₁ xm hxm wm hwm).2 (Or.inl h))
      have hmb1 : (wm : ℚ) ≠ b₁ := fun h ↦ hmiss ((hiff₁ xm hxm wm hwm).2 (Or.inr h))
      have hma2 : (xm : ℚ) ≠ a₂ := fun h ↦ hmiss ((hiff₂ xm hxm wm hwm).2 (Or.inl h))
      have hmb2 : (wm : ℚ) ≠ b₂ := fun h ↦ hmiss ((hiff₂ xm hxm wm hwm).2 (Or.inr h))
      -- `(xm, b₁) ∈ R` (`xm ≠ a₂`) forces `b₁ = b₂`, and `(a₁, wm) ∈ R` (`wm ≠ b₂`) forces `a₁ =
      -- a₂`!!
      -- Wait: we only need `a₁ ∈ (↑) '' netDom y₂` and `b₁ ∈ (↑) '' netDom z₂`!
      have hb_eq : b₁ = b₂ := by
        by_cases hb1_in : ∃ w ∈ netDom (D := D) n net z₂, (w : ℚ) = b₁
        · obtain ⟨w, hw, hwb⟩ := hb1_in
          have hmem : (xm, w) ∈ netRel (D := D) n net y₂ z₂ := (hiff₁ xm hxm w hw).2 (Or.inr hwb)
          exact hwb.symm.trans (((hiff₂ xm hxm w hw).1 hmem).resolve_left hma2)
        · -- If no `w ∈ netDom z₂` equals `b₁`, then for EVERY `w ∈ netDom z₂`, `(xm, w) ∉ R`,
          -- contradicting `pc_exists_right hpc y₂ z₂ hxm`!!
          obtain ⟨w, hw, hxw⟩ := pc_exists_right hpc y₂ z₂ hxm
          exact absurd (((hiff₁ xm hxm w hw).1 hxw).resolve_left hma1) fun h ↦ hb1_in ⟨w, hw, h⟩
      have ha_eq : a₁ = a₂ := by
        obtain ⟨x, hx, hxw⟩ := pc_exists_left hpc y₂ z₂ hwm
        have hxa1 : (x : ℚ) = a₁ := ((hiff₁ x hx wm hwm).1 hxw).resolve_right hmb1
        have hxa2 : (x : ℚ) = a₂ := ((hiff₂ x hx wm hwm).1 hxw).resolve_right hmb2
        exact hxa1.symm.trans hxa2
      exact hne (by rw [hf₂e, hf₁e, ha_eq, hb_eq])


/-- **Lemma 4.5** (`lem:red GB of D union F`, `main.tex:998–1027`):
Let `Γ : Language D` be a binary constraint language of complete and two-fan constraints over a
finite domain `D : Finset ℚ`. For every instance `C : Instance Γ`, Algorithm 3 computes in
polynomial time the **reduced** monic `degLex` Gröbner basis `dualDiscGB Γ C` of the combinatorial
ideal `I_{CF} = C.combinatorialIdeal`, and `dualDiscGB Γ C ⊆ 𝒟 ∪ ℱ ∪ ℒ`
(`setD D C.numVars ∪ setF D C.numVars ∪ setL D C.numVars`). -/
theorem lem_red_GB_of_D_union_F {D : Finset ℚ} (Γ : Language D) (hΓ : Γ.IsCompleteOrTwoFan) :
    ComputableInPolyTime (fun C ↦ dualDiscRawGB D (langProjTable Γ) (instanceToRaw Γ C))
      (encInstance Γ) (encList encRawPoly) ∧
    ∀ C : Instance Γ,
      _root_.MonomialOrder.degLex.IsReducedGroebnerBasis
        (dualDiscGB Γ C : Set (MvPolynomial (Fin C.numVars) ℚ)) C.combinatorialIdeal ∧
      (dualDiscGB Γ C : Set (MvPolynomial (Fin C.numVars) ℚ)) ⊆
        setD D C.numVars ∪ setF D C.numVars ∪ setL D C.numVars := by
  have hdd := hΓ.isDualDiscriminatorClosed
  refine ⟨(polytime_dualDiscRawGB Γ).2, fun C ↦ ?_⟩
  classical
  change _root_.MonomialOrder.degLex.IsReducedGroebnerBasis (dualDiscGB Γ C : Set _)
      C.combinatorialIdeal ∧
    (dualDiscGB Γ C : Set _) ⊆ setD D C.numVars ∪ setF D C.numVars ∪ setL D C.numVars
  set n := C.numVars; set m := D.card; set dl := domList D
  set tbl := langProjTable Γ; set ri := instanceToRaw Γ C
  obtain ⟨hGB, hprops⟩ := dualDiscGB_isGroebnerBasis hdd C
  -- Handle `n = 0` and unsatisfiable cases in 6 lines!
  have h1_case : 0 < n → dualDiscRawGB D tbl ri = [[([], (1 : ℚ))]] →
      _root_.MonomialOrder.degLex.IsReducedGroebnerBasis (dualDiscGB Γ C : Set _)
        C.combinatorialIdeal ∧
      (dualDiscGB Γ C : Set _) ⊆ setD D n ∪ setF D n ∪ setL D n := fun hnpos hraw_eq ↦ by
    have hG1f : dualDiscGB Γ C = {1} := by
      simp [dualDiscGB_eq_toFinset, tbl, ri, hraw_eq, rawToMvPoly_const_one]
    have hG1 : (dualDiscGB Γ C : Set (MvPolynomial (Fin n) ℚ)) = {1} := by
      rw [hG1f, Finset.coe_singleton]
    rw [hG1] at hGB ⊢
    refine ⟨⟨hGB, by simp, fun _ hg ↦ Set.mem_singleton_iff.1 hg ▸
        _root_.MonomialOrder.degLex.monic_one,
        fun p₁ hp₁ _ _ p₂ hp₂ hne _ ↦ absurd (hp₂.trans hp₁.symm) hne⟩,
      fun g hg ↦ Or.inl (Or.inl ?_)⟩
    rw [Set.mem_singleton_iff.1 hg]
    exact ⟨⟨0, hnpos⟩, ∅, Finset.empty_subset D, by simp [domainPoly_empty]⟩
  by_cases hn0 : n = 0
  · have hno_emp0 : rawHasEmptyRel tbl ri = false :=
      Bool.eq_false_iff.2 fun h ↦ by
        obtain ⟨c, _, _⟩ := (rawHasEmptyRel_iff C).1 h
        obtain ⟨har, _⟩ := hΓ c.rel c.rel_mem
        exact absurd (c.scope (Fin.cast har.symm 0)).2 (by omega)
    have hG0f : dualDiscGB Γ C = ∅ := by
      simp [dualDiscGB_eq_toFinset, tbl, ri, dualDiscRawGB_eq_ite, hno_emp0,
        show ri.1 = n from rfl, hn0]
    have hG0 : (dualDiscGB Γ C : Set (MvPolynomial (Fin n) ℚ)) = ∅ := by
      rw [hG0f, Finset.coe_empty]
    rw [hG0] at hGB ⊢
    exact ⟨⟨hGB, by simp, by simp, by simp⟩, Set.empty_subset _⟩
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  by_cases hemp0 : rawHasEmptyRel tbl ri = true
  · exact h1_case hnpos (by simp [dualDiscRawGB_eq_ite, hemp0])
  have hno_emp : rawHasEmptyRel tbl ri = false := Bool.eq_false_iff.2 hemp0
  by_cases hm0 : m = 0
  · exact h1_case hnpos
      (by simp [dualDiscRawGB_eq_ite, hno_emp, show ri.1 = n from rfl, hn0, m, hm0])
  have hlkp_of : ∀ (net : RawNet), stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C) = net →
      netHasEmptyDom n m net = false →
      (∀ p : ℕ, [p] ∈ cpcRawClasses n m net → cpcColumnSplit n m net [p] = ([], [p]) →
        cpcFGLMLookup D (1, cpcIdxPts n m net [p] [p]) =
          (fglmRun 1 ((cpcIdxPts n m net [p] [p]).map fun row ↦ row.map fun a ↦ dl.getD a 0)).1) ∧
      (∀ xi ∈ cpcRawClasses n m net, (∀ u ∈ (cpcColumnSplit n m net xi).2, u < n) ∧
        ∀ g ∈ cpcClassRawGB D n net xi, RawPoly.WF n g) := by
    rintro _ rfl hne; refine ⟨fun p hp hsp ↦ ?_, fun xi hxi ↦ ?_⟩
    · have hl := (cpcClassRawGB_spec hdd C hne hp).2.2.2.2.2.2.1
      have hl_eq : cpcClassPts D C [p] =
          (cpcIdxPts n m (stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C)) [p] [p]).map
            (fun row ↦ row.map fun a ↦ dl.getD a 0) := by
        change (cpcIdxPts C.numVars D.card
            (stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C)) [p]
            (cpcColumnSplit C.numVars D.card
              (stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C)) [p]).2).map
            (fun row ↦ row.map fun a ↦ (domList D).getD a 0) = _
        rw [show cpcColumnSplit C.numVars D.card
          (stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C)) [p] = ([], [p]) from hsp]
      rw [show pcNet D C = stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C) from rfl,
        show cpcColumnSplit C.numVars D.card
          (stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C)) [p] = ([], [p]) from hsp,
        hl_eq] at hl
      exact hl
    · have hs := cpcClassRawGB_spec hdd C hne hxi
      exact ⟨fun u hu ↦ (hs.2.2.1 u hu).2, fun g hg ↦ (hs.2.2.2.2.2.2.2.1 g hg).1⟩
  have hpc_ex := stabilizePC_exact hdd C (Or.inr hno_emp)
  rw [show pcNet D C = stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C) from rfl] at hpc_ex
  generalize hnet_def : stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C) = net at hpc_ex
  cases hne_b : netHasEmptyDom n m net with
  | true =>
    exact h1_case hnpos
      (by simp [dualDiscRawGB_eq_ite, hno_emp, show ri.1 = n from rfl, hn0, m, tbl, ri, hm0,
        hnet_def, hne_b])
  | false =>
    obtain ⟨hlkp, hcpc_aux⟩ := hlkp_of net hnet_def hne_b; clear hlkp_of
    obtain ⟨_, hpc, hdom_eq, hrel_eq, hsol⟩ := hpc_ex.2.2 hne_b; clear hpc_ex
    have hdom_ne : ∀ p : Fin n, (netDom (D := D) n net p).Nonempty := fun p ↦ (hdom_eq p).1
    obtain ⟨hs2_wf, _, hs2_disj, hs2_iff⟩ := buildPermClasses_spec 2 2 hpc hdom_ne
    obtain ⟨hcpc_wf, _, hcpc_disj, hcpc_iff⟩ := buildPermClasses_spec 3 0 hpc hdom_ne
    -- KEY FACT: Every `xi ∈ cpcRawClasses n m net` is a SINGLETON `[p]` with `|S_p| ≥ 3`,
    -- and its unique FGLM generator is `domainPoly S_p p ∈ setD D n`!!
    have hcpc_sing : ∀ xi ∈ cpcRawClasses n m net, ∃ (p : ℕ) (hpn : p < n) (S : Finset ℚ),
        xi = [p] ∧ S ⊆ D ∧ S.card = (netDomIndices n m net p).length ∧
        (cpcColumnSplit n m net xi) = ([], [p]) ∧
        ((cpcClassRawGB D n net xi).map (rawToMvPoly n)).toFinset = {domainPoly S ⟨p, hpn⟩} := by
      intro xi hxi
      obtain ⟨hxne, _, hxin⟩ := hcpc_wf xi hxi
      cases hx : xi with
      | nil => exact absurd hx hxne
      | cons p rest =>
        have hpn : p < n := (hxin p (hx ▸ List.mem_cons_self)).1
        have hsz3 : 3 ≤ (netDomIndices n m net p).length :=
          (hxin p (hx ▸ List.mem_cons_self)).2.1
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons q qs =>
            exfalso
            have hqn : q < n := (hxin q (hx ▸ List.mem_cons_of_mem _ List.mem_cons_self)).1
            have hpq : (⟨p, hpn⟩ : Fin n) ≠ ⟨q, hqn⟩ := fun he ↦ by
              have hlt := (List.pairwise_cons.1 (hx ▸ (hcpc_wf xi hxi).2.1)).1 q List.mem_cons_self
              exact ne_of_lt hlt (congrArg Fin.val he)
            have hperm := (netIsPerm_iff hpc hdom_ne ⟨p, hpn⟩ ⟨q, hqn⟩).1
              ((hcpc_iff xi hxi p (hx ▸ List.mem_cons_self) ⟨q, hqn⟩).1
                (hx ▸ List.mem_cons_of_mem _ List.mem_cons_self))
            have hnd : (netDomIndices n m net p).Nodup := List.nodup_range.filter _
            obtain ⟨a₁, a₂, a₃, as, hsp_eq⟩ :
                ∃ a₁ a₂ a₃ as, netDomIndices n m net p = a₁ :: a₂ :: a₃ :: as := by
              rcases h : netDomIndices n m net p with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, as⟩⟩⟩
              · simp [h] at hsz3
              · simp [h] at hsz3
              · simp [h] at hsz3
              · exact ⟨a₁, a₂, a₃, as, rfl⟩
            rw [hsp_eq] at hnd
            obtain ⟨hn1, hn23⟩ := List.nodup_cons.1 hnd
            obtain ⟨hn2, _⟩ := List.nodup_cons.1 hn23
            obtain ⟨h1m, h1d⟩ := (mem_netDomIndices_iff ⟨p, hpn⟩ a₁).1 (by rw [hsp_eq]; simp)
            obtain ⟨h2m, h2d⟩ := (mem_netDomIndices_iff ⟨p, hpn⟩ a₂).1 (by rw [hsp_eq]; simp)
            obtain ⟨h3m, h3d⟩ := (mem_netDomIndices_iff ⟨p, hpn⟩ a₃).1 (by rw [hsp_eq]; simp)
            obtain ⟨φ₁, hφ₁, he₁⟩ := Set.ext_iff.1 (hdom_eq ⟨p, hpn⟩).2 _ |>.1 h1d
            obtain ⟨φ₂, hφ₂, he₂⟩ := Set.ext_iff.1 (hdom_eq ⟨p, hpn⟩).2 _ |>.1 h2d
            obtain ⟨φ₃, hφ₃, he₃⟩ := Set.ext_iff.1 (hdom_eq ⟨p, hpn⟩).2 _ |>.1 h3d
            have hne_of : ∀ {i j} (hi : i < m) (hj : j < m), i ≠ j →
                idxToDom (D := D) ⟨i, hi⟩ ≠ idxToDom ⟨j, hj⟩ := fun hi hj hne he ↦ hne (by
              have := congrArg (fun d ↦ (domToIdx d).1) he
              simpa [domToIdx_idxToDom] using this)
            have hp12 : φ₁ ⟨p, hpn⟩ ≠ φ₂ ⟨p, hpn⟩ := by
              rw [he₁, he₂]; exact hne_of h1m h2m fun h ↦ hn1 (by simp [h])
            have hp13 : φ₁ ⟨p, hpn⟩ ≠ φ₃ ⟨p, hpn⟩ := by
              rw [he₁, he₃]; exact hne_of h1m h3m fun h ↦ hn1 (by simp [h])
            have hp23 : φ₂ ⟨p, hpn⟩ ≠ φ₃ ⟨p, hpn⟩ := by
              rw [he₂, he₃]; exact hne_of h2m h3m fun h ↦ hn2 (by simp [h])
            have hq12 : φ₁ ⟨q, hqn⟩ ≠ φ₂ ⟨q, hqn⟩ := fun he ↦ hp12
              (hperm.2 _ _ (φ₁ ⟨q, hqn⟩) ((hsol φ₁).1 hφ₁ _ _) (he ▸ (hsol φ₂).1 hφ₂ _ _))
            exact not_three_perm_of_completeOrTwoFan hΓ C hpq φ₁ φ₂ φ₃ hφ₁ hφ₂ hφ₃
              hp12 hp13 hp23 hq12 ((hrel_eq ⟨p, hpn⟩ ⟨q, hqn⟩).2 ▸ hperm)
        subst hrest_nil
        -- Compute `cpcColumnSplit n m net [p] = ([], [p])`!
        have hid_pp : netIsIdentity n m net p p = true := by
          simp only [netIsIdentity_eq_all, List.all_eq_true, List.mem_range, beq_iff_eq]
          intro a ha b hb; split_ifs with he
          · subst he; rfl
          · cases h : netEntry n m net p p a b
            · rfl
            · have hm : (idxToDom ⟨a, ha⟩, idxToDom ⟨b, hb⟩) ∈ netRel (D :=
              D) n net ⟨p, hpn⟩ ⟨p, hpn⟩ := by
                simpa [mem_netRel_iff, domToIdx_idxToDom] using h
              have := congrArg (fun d ↦ (domToIdx d).1) (hpc.diag _ _ _ hm)
              simp only [domToIdx_idxToDom] at this; exact absurd this he
        have hsplit_p : cpcColumnSplit n m net [p] = ([], [p]) := by
          have hflt_range : ((List.range n).filter fun r ↦ decide (p = r)) = [p] := by
            have hmem : ∀ r, r ∈ (List.range n).filter (fun r ↦ decide (p = r)) ↔ r = p := by
              intro r; simp; omega
            have hnd : ((List.range n).filter fun r ↦ decide (p = r)).Nodup :=
              List.nodup_range.filter _
            cases hl : (List.range n).filter fun r ↦ decide (p = r) with
            | nil => have := (hmem p).2 rfl; rw [hl] at this; cases this
            | cons x xs =>
              have hxp : x = p := (hmem x).1 (hl ▸ List.mem_cons_self)
              subst hxp
              cases xs with
              | nil => rfl
              | cons y _ =>
                have hyp : y = x := (hmem y).1 (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                subst hyp; rw [hl] at hnd; exact absurd (by simp) (List.nodup_cons.1 hnd).1
          have hcg : [p].foldl (fun gs x ↦ if gs.any (fun g ↦ x ∈ g) then gs
              else gs ++ [[p].filter fun q ↦ netIsIdentity n m net x q]) [] = [[p]] := by
            simp [hid_pp]
          rw [cpcColumnSplit_eq_pair, hcg]
          refine Prod.ext (by simp) (by simp only [List.any_cons, List.any_nil, Bool.or_false,
            List.getLastD_cons, List.getLastD_nil]; convert hflt_range)
        -- Build `S = { (x : ℚ) | x ∈ netDom p }` (`S ⊆ D`, `3 ≤ S.card`)!
        let S : Finset ℚ := ((netDomIndices n m net p).map fun a ↦ dl.getD a 0).toFinset
        have hS_sub : S ⊆ D := fun v hv ↦ by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
          obtain ⟨ham, _⟩ := (mem_netDomIndices_iff ⟨p, hpn⟩ a).1 ha
          rw [domList_getD_eq ham]; exact (idxToDom ⟨a, ham⟩).2
        have hS_nd : ((netDomIndices n m net p).map fun a ↦ dl.getD a 0).Nodup := by
          refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
          intro a₁ ha₁ a₂ ha₂ heq
          obtain ⟨h1m, _⟩ := (mem_netDomIndices_iff ⟨p, hpn⟩ a₁).1 ha₁
          obtain ⟨h2m, _⟩ := (mem_netDomIndices_iff ⟨p, hpn⟩ a₂).1 ha₂
          rw [domList_getD_eq h1m, domList_getD_eq h2m] at heq
          have := congrArg (fun d ↦ (domToIdx d).1) (Subtype.ext heq : idxToDom ⟨a₁, h1m⟩ =
            idxToDom ⟨a₂, h2m⟩)
          simpa [domToIdx_idxToDom] using this
        have hS_card : S.card = (netDomIndices n m net p).length := by
          dsimp only [S]; rw [List.toFinset_card_of_nodup hS_nd, List.length_map]
        -- Both `fglmRun 1 pts` and `{domainPoly S 0}` are reduced monic `degLex` GBs of the SAME
        -- ideal `vanishingIdeal ℚ {i ↦ s | s ∈ S}` in `ℚ[Fin 1]`, hence EQUAL by uniqueness!!
        set idxPts := cpcIdxPts n m net [p] [p]
        set pts := idxPts.map fun row ↦ row.map fun a ↦ dl.getD a 0
        have hlookup : cpcFGLMLookup D (1, idxPts) = (fglmRun 1 pts).1 :=
          hlkp p (hx ▸ hxi) hsplit_p
        have hpts_ne : pts ≠ [] := by
          intro h0
          have h0' : (netDomIndices n m net p).length = 0 := by
            simpa [pts, idxPts, cpcIdxPts_eq_map] using congrArg List.length h0
          omega
        have hS1_eq : {listToPoint 1 pt | pt ∈ pts} = {v : Fin 1 → ℚ | v 0 ∈ S} := by
          have hpart_self : ∀ a ∈ netDomIndices n m net p, netPermPartner n m net p p a = a := by
            intro a ha
            obtain ⟨ham, hda⟩ := (mem_netDomIndices_iff ⟨p, hpn⟩ a).1 ha
            obtain ⟨_, _, hrel⟩ := netPermPartner_spec hpc ⟨p, hpn⟩ ⟨p, hpn⟩ ham hda
            have := congrArg (fun d ↦ (domToIdx d).1) (hpc.diag _ _ _ hrel)
            simpa [domToIdx_idxToDom] using this.symm
          ext v; constructor
          · rintro ⟨pt, hpt, rfl⟩
            simp only [pts, idxPts, cpcIdxPts_eq_map, List.headD_cons, List.mem_map] at hpt
            obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hpt
            simp only [List.map_singleton, hpart_self a ha]
            change dl.getD a 0 ∈ S
            exact List.mem_toFinset.2 (List.mem_map_of_mem ha)
          · intro hv
            obtain ⟨a, ha, he⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
            refine ⟨[dl.getD a 0], ?_, funext fun ⟨i, hi⟩ ↦ by
              obtain rfl : i = 0 := by omega
              exact he⟩
            simp only [pts, idxPts, cpcIdxPts_eq_map, List.headD_cons, List.mem_map]
            exact ⟨[a], ⟨a, ha, by simp [hpart_self a ha]⟩, by simp⟩
        have hred1 := (fglmRun_spec 1 hpts_ne).1
        rw [hS1_eq] at hred1
        -- `{domainPoly S 0}` is ALSO a reduced monic `degLex` GB of `vanishingIdeal ℚ {v | v 0 ∈
        -- S}`!
        have hvan_eq : vanishingIdeal ℚ {v : Fin 1 → ℚ | v 0 ∈ S} =
            Ideal.span ({domainPoly S (0 : Fin 1)} : Set (MvPolynomial (Fin 1) ℚ)) := by
          have hsub : Ideal.span ({domainPoly S (0 : Fin 1)} : Set (MvPolynomial (Fin 1) ℚ)) ≤
              vanishingIdeal ℚ {v : Fin 1 → ℚ | v 0 ∈ S} := by
            rw [Ideal.span_le, Set.singleton_subset_iff]
            exact fun v hv ↦ (aeval_domainPoly_eq_zero_iff (K := ℚ) S (0 : Fin 1) v).2 hv
          have hloc : zeroLocus ℚ
              (Ideal.span ({domainPoly S (0 : Fin 1)} : Set (MvPolynomial (Fin 1) ℚ))) =
              {v : Fin 1 → ℚ | v 0 ∈ S} := by
            ext v; refine ⟨fun hv ↦ (aeval_domainPoly_eq_zero_iff (K := ℚ) S (0 : Fin 1) v).1
              (hv _ (Ideal.subset_span (Set.mem_singleton _))), fun hv _ hf ↦ hsub hf v hv⟩
          rw [← hloc]
          exact vanishingIdeal_zeroLocus_eq_of_domainPoly_mem (K := ℚ) (fun _ : Fin 1 ↦ S) _
            fun i ↦ by rw [Subsingleton.elim i 0]; exact Ideal.subset_span (Set.mem_singleton _)
        have hred2 : _root_.MonomialOrder.degLex.IsReducedGroebnerBasis
            ({domainPoly S (0 : Fin 1)} : Set (MvPolynomial (Fin 1) ℚ))
            (vanishingIdeal ℚ {v : Fin 1 → ℚ | v 0 ∈ S}) := by
          have hdp_mon : _root_.MonomialOrder.degLex.Monic
              (domainPoly (R := ℚ) S (0 : Fin 1)) :=
            (degree_domainPoly _root_.MonomialOrder.degLex S (0 : Fin 1)).2
          have hdp_nz : (domainPoly (R := ℚ) S (0 : Fin 1)) ≠ 0 := fun h0 ↦
            zero_ne_one (by rw [MonomialOrder.Monic, h0, MonomialOrder.leadingCoeff_zero] at hdp_mon
                            exact hdp_mon)
          refine ⟨?_, by simpa using hdp_nz, by simpa using hdp_mon,
            fun _ h1 _ _ _ h2 hne _ ↦ absurd (h2.trans h1.symm) hne⟩
          rw [hvan_eq]
          refine (_root_.MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
            (fun _ _ hg0 ↦ isUnit_iff_ne_zero.2
              (_root_.MonomialOrder.leadingCoeff_ne_zero_iff.2 hg0))).2
              ⟨Ideal.subset_span, fun f hf hf0 ↦ ?_⟩
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hf
          have hq0 : q ≠ 0 := fun h0 ↦ hf0 (by simp [h0])
          refine ⟨domainPoly S 0, rfl, hdp_nz, ?_⟩
          rw [_root_.MonomialOrder.degLex.degree_mul hq0 hdp_nz]; exact le_add_self
        have hloc_eq : (((fglmRun 1 pts).1.map (rawToMvPoly 1)).toFinset :
            Set (MvPolynomial (Fin 1) ℚ)) = {domainPoly S 0} := hred1.eq hred2
        let emb1 : Fin 1 → Fin n := fun _ ↦ ⟨p, hpn⟩
        have hren_dp : rename emb1 (domainPoly (R := ℚ) S (0 : Fin 1)) =
            domainPoly S ⟨p, hpn⟩ :=
          rename_domainPoly emb1 S (0 : Fin 1)
        refine ⟨p, hpn, S, rfl, hS_sub, hS_card, hsplit_p, ?_⟩
        have hgb_eq : cpcClassRawGB D n net [p] =
            (fglmRun 1 pts).1.map (embedRawPoly [p]) := by
          rw [cpcClassRawGB_eq_append]
          dsimp only
          rw [show cpcColumnSplit n D.card net [p] = ([], [p]) from hsplit_p]
          dsimp only [List.length_singleton]; rw [hlookup]; simp
        ext f; rw [hgb_eq]
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_singleton]
        have hmv_1 : ∀ gl : RawPoly, RawPoly.WF 1 gl →
            rawToMvPoly n (embedRawPoly [p] gl) = rename emb1 (rawToMvPoly 1 gl) := fun gl hgw ↦ by
          have hmv := (embedRawPoly_spec (n := n) (Y := [p]) (List.pairwise_singleton _ p)
            (fun y hy ↦ (List.mem_singleton.1 hy) ▸ hpn)).2.2 gl hgw |>.2
          dsimp only [List.length_singleton] at hmv
          exact hmv.trans (by
            congr 2; funext ⟨i, hi⟩; obtain rfl : i = 0 := by omega
            exact Fin.ext rfl)
        constructor
        · rintro ⟨_, ⟨gl, hgl, rfl⟩, rfl⟩
          have hgl_dp : rawToMvPoly 1 gl = domainPoly S 0 :=
            Set.mem_singleton_iff.1 (hloc_eq ▸ List.mem_toFinset.2 (List.mem_map_of_mem hgl))
          rw [hmv_1 gl ((fglmRun_spec 1 hpts_ne).2.1 gl hgl).1, hgl_dp, hren_dp]
        · rintro rfl
          have hm : domainPoly (R := ℚ) S (0 : Fin 1) ∈
              (((fglmRun 1 pts).1.map (rawToMvPoly 1)).toFinset : Set _) :=
            hloc_eq.symm ▸ Set.mem_singleton _
          obtain ⟨gl, hgl, hgle⟩ := List.mem_map.1 (List.mem_toFinset.1 hm)
          exact ⟨embedRawPoly [p] gl, ⟨gl, hgl, rfl⟩,
            by rw [hmv_1 gl ((fglmRun_spec 1 hpts_ne).2.1 gl hgl).1, hgle, hren_dp]⟩
    -- Now EVERY generator `f ∈ dualDiscGB Γ C` has an explicit closed form in `setD ∪ setF ∪ setL`,
    -- pairwise distinct leading monomials, and ZERO cross-divisibility of any support monomial!
    set s2Cls := size2RawClasses n m net
    set cpcCls := cpcRawClasses n m net
    set singSet : Set (Fin n) := {p | (netDomIndices n m net p.1).length = 1}
    set s2RepSet : Set (Fin n) := {r | ∃ e ∈ s2Cls, e.getLastD 0 = r.1}
    set s2ElimSet : Set (Fin n) := {j | ∃ e ∈ s2Cls, j.1 ∈ e ∧ j.1 ≠ e.getLastD 0}
    set cpcRepSet : Set (Fin n) := {p | [p.1] ∈ cpcCls}
    -- Pairwise disjointness of `{singSet, s2RepSet, s2ElimSet, cpcRepSet}`!
    have hrole_sz : (∀ p ∈ singSet, (netDomIndices n m net p.1).length = 1) ∧
        (∀ r ∈ s2RepSet, (netDomIndices n m net r.1).length = 2) ∧
        (∀ j ∈ s2ElimSet, (netDomIndices n m net j.1).length = 2) ∧
        (∀ p ∈ cpcRepSet, 3 ≤ (netDomIndices n m net p.1).length) ∧
        (∀ p : Fin n, ¬ (p ∈ s2RepSet ∧ p ∈ s2ElimSet)) := by
      refine ⟨fun _ h ↦ h, fun r ⟨e, he, hr⟩ ↦ ?_, fun j ⟨e, he, hj, _⟩ ↦ ?_,
        fun p hp ↦ ((hcpc_wf [p.1] hp).2.2 p.1 List.mem_cons_self).2.1,
        fun p ⟨⟨e₁, he₁, hr₁⟩, ⟨e₂, he₂, hj₂, hne₂⟩⟩ ↦ ?_⟩
      · obtain ⟨hene, _, hein⟩ := hs2_wf e he
        have hrm : r.1 ∈ e := hr ▸ (getLastD_eq_getLast_of_ne_nil hene ▸ List.getLast_mem hene)
        have h2 := (hein r.1 hrm).2; exact le_antisymm (h2.2.resolve_left (by decide)) h2.1
      · have h2 := ((hs2_wf e he).2.2 j.1 hj).2
        exact le_antisymm (h2.2.resolve_left (by decide)) h2.1
      · obtain ⟨hene₁, _, _⟩ := hs2_wf e₁ he₁
        have hp1 : p.1 ∈ e₁ := hr₁ ▸ (getLastD_eq_getLast_of_ne_nil hene₁ ▸ List.getLast_mem hene₁)
        by_cases he12 : e₁ = e₂
        · subst he12; exact hne₂ hr₁.symm
        · obtain ⟨i₁, hi₁, he₁'⟩ := List.getElem_of_mem he₁
          obtain ⟨i₂, hi₂, he₂'⟩ := List.getElem_of_mem he₂
          subst he₁' he₂'
          rcases lt_or_gt_of_ne (fun h : i₁ = i₂ ↦ he12 (by subst h; rfl)) with hlt | hgt
          · exact List.pairwise_iff_getElem.1 hs2_disj i₁ i₂ hi₁ hi₂ hlt p.1 hp1 hj₂
          · exact List.pairwise_iff_getElem.1 hs2_disj i₂ i₁ hi₂ hi₁ hgt p.1 hj₂ hp1
    -- Characterize every `f ∈ dualDiscGB Γ C` into one of 5 exact normal forms!
    let IsGoodGen : MvPolynomial (Fin n) ℚ → Prop := fun f ↦
      (∃ (p : Fin n) (a : ℚ), p ∈ singSet ∧ a ∈ D ∧ f = domainPoly {a} p) ∨
      (∃ (r : Fin n) (S : Finset ℚ), r ∈ s2RepSet ∧ S ⊆ D ∧ S.card = 2 ∧ f = domainPoly S r) ∨
      (∃ (j r : Fin n) (α β : ℚ), j ∈ s2ElimSet ∧ r ∈ s2RepSet ∧
        (∃ e ∈ s2Cls, j.1 ∈ e ∧ e.getLastD 0 = r.1) ∧ j < r ∧ α ≠ 0 ∧
        f ∈ setL D n ∧ f = X j - MvPolynomial.C α * X r - MvPolynomial.C β) ∨
      (∃ (p : Fin n) (S : Finset ℚ), p ∈ cpcRepSet ∧ S ⊆ D ∧ 3 ≤ S.card ∧
        S.card = (netDomIndices n m net p.1).length ∧ f = domainPoly S p) ∨
      (∃ (y z : Fin n) (a b : ℚ), (y ∈ s2RepSet ∨ y ∈ cpcRepSet) ∧
        (z ∈ s2RepSet ∨ z ∈ cpcRepSet) ∧ y < z ∧ a ∈ D ∧ b ∈ D ∧
        (∀ x ∈ netDom (D := D) n net y, ∀ w ∈ netDom (D := D) n net z,
          (x, w) ∈ netRel (D := D) n net y z ↔ (x : ℚ) = a ∨ (w : ℚ) = b) ∧
        f = (X y - MvPolynomial.C a) * (X z - MvPolynomial.C b))
    have hall_good : ∀ f ∈ dualDiscGB Γ C, IsGoodGen f := by
      intro f hf
      set singG : List RawPoly := (singletonRawVars n m net).map fun pa ↦
        rawDomainPoly pa.1 [dl.getD pa.2 0]
      set s2G : List RawPoly := s2Cls.flatMap (size2ClassRawGB dl n m net)
      set s2Reps : List (List ℕ) := s2Cls.map fun e ↦ [e.getLastD 0]
      set cpcG : List RawPoly := cpcCls.flatMap (cpcClassRawGB D n net)
      set cpcReps : List (List ℕ) := cpcCls.map fun xi ↦ (cpcColumnSplit n m net xi).2
      set allReps : List (List ℕ) := s2Reps ++ cpcReps
      set fanG : List RawPoly :=
        (List.range allReps.length).flatMap fun i ↦
          ((List.range allReps.length).filter fun j ↦ decide (i < j)).flatMap fun j ↦
            crossTwoFanRawGB dl n m net (allReps.getD i []) (allReps.getD j [])
      have hmem_raw : f ∈ ((singG ++ s2G ++ cpcG ++ fanG).map (rawToMvPoly n)).toFinset := by
        have hwf_u : ∀ g ∈ singG ++ s2G ++ cpcG ++ fanG, RawPoly.WF n g := by
          intro g hg
          rcases List.mem_append.1 hg with h123 | h4
          · rcases List.mem_append.1 h123 with h12 | h3
            · rcases List.mem_append.1 h12 with h1 | h2
              · obtain ⟨pa, hpa, rfl⟩ := List.mem_map.1 h1
                simp only [singletonRawVars_eq_map_filter, List.mem_map, List.mem_filter,
                  List.mem_range] at hpa
                obtain ⟨p, ⟨hpn, _⟩, rfl⟩ := hpa
                exact (rawDomainPoly_spec hpn _).1
              · obtain ⟨e, he, hge⟩ := List.mem_flatMap.1 h2
                obtain ⟨hene, hes, hein⟩ := hs2_wf e he
                set r := e.getLastD 0
                have hr_e : r ∈ e := by rw [show r = e.getLast hene from
                  getLastD_eq_getLast_of_ne_nil hene]; exact List.getLast_mem hene
                have hr_n : r < n := (hein r hr_e).1
                rcases List.mem_cons.1 hge with rfl | hgl
                · exact (rawDomainPoly_spec hr_n _).1
                · obtain ⟨j, hjf, rfl⟩ := List.mem_map.1 hgl
                  obtain ⟨hje, hjne⟩ := List.mem_filter.1 hjf
                  have hjn : j < n := (hein j hje).1
                  have hjr : j < r := by
                    obtain ⟨idx, hidx, heidx⟩ := List.getElem_of_mem hje
                    have hrl : r = e[e.length - 1]'(Nat.sub_lt
                      (List.length_pos_iff.2 hene) (by omega)) :=
                      (getLastD_eq_getLast_of_ne_nil hene).trans (List.getLast_eq_getElem hene)
                    have hne' : e[idx] ≠ e[e.length - 1]'(Nat.sub_lt
                      (List.length_pos_iff.2 hene) (by omega)) := by
                      rw [heidx, ← hrl]; exact of_decide_eq_true hjne
                    rw [← heidx, hrl]
                    exact List.pairwise_iff_getElem.1 hes idx (e.length - 1) hidx _
                      (lt_of_le_of_ne (Nat.le_sub_one_of_lt hidx) fun h ↦ hne' (by subst h; rfl))
                  have hsr_len : (netDomIndices n m net r).length = 2 :=
                    le_antisymm ((hein r hr_e).2.2.resolve_left (by decide)) (hein r hr_e).2.1
                  have hsr_nd : (netDomIndices n m net r).Nodup := List.nodup_range.filter _
                  obtain ⟨b1i, b2i, hsre⟩ : ∃ x y, netDomIndices n m net r = [x, y] := by
                    rcases hl : netDomIndices n m net r with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
                    · simp [hl] at hsr_len
                    · simp [hl] at hsr_len
                    · exact ⟨x, y, rfl⟩
                    · simp [hl] at hsr_len
                  obtain ⟨hb1m, hb1d⟩ :=
                    (mem_netDomIndices_iff (D := D) ⟨r, hr_n⟩ b1i).1 (by rw [hsre]; simp)
                  obtain ⟨hb2m, hb2d⟩ :=
                    (mem_netDomIndices_iff (D := D) ⟨r, hr_n⟩ b2i).1 (by rw [hsre]; simp)
                  have hbq : dl.getD b1i 0 ≠ dl.getD b2i 0 := by
                    rw [domList_getD_eq hb1m, domList_getD_eq hb2m]; intro he
                    have := congrArg (fun d ↦ (domToIdx d).1) (Subtype.ext he :
                      idxToDom (D := D) ⟨b1i, hb1m⟩ = idxToDom ⟨b2i, hb2m⟩)
                    simp only [domToIdx_idxToDom] at this
                    rw [hsre] at hsr_nd; exact (List.nodup_cons.1 hsr_nd).1 (by simp [this])
                  obtain ⟨ha1m, _, hr1⟩ := netPermPartner_spec hpc ⟨r, hr_n⟩ ⟨j, hjn⟩ hb1m hb1d
                  obtain ⟨ha2m, _, hr2⟩ := netPermPartner_spec hpc ⟨r, hr_n⟩ ⟨j, hjn⟩ hb2m hb2d
                  have hperm := (netIsPerm_iff hpc hdom_ne ⟨r, hr_n⟩ ⟨j, hjn⟩).1
                    ((hs2_iff e he r hr_e ⟨j, hjn⟩).1 hje)
                  have haq : dl.getD (netPermPartner n m net r j b1i) 0 ≠
                      dl.getD (netPermPartner n m net r j b2i) 0 := by
                    rw [domList_getD_eq ha1m, domList_getD_eq ha2m]; intro he
                    have hbe := hperm.2 _ _ _ hr1 ((Subtype.ext he :
                      idxToDom (D := D) ⟨_, ha1m⟩ = idxToDom ⟨_, ha2m⟩) ▸ hr2)
                    exact hbq (by rw [domList_getD_eq hb1m, domList_getD_eq hb2m, hbe])
                  have hwf_l := (rawLinePoly_spec hjr hr_n haq hbq).1
                  change RawPoly.WF n (rawLinePoly j r
                    (dl.getD (netPermPartner n m net r j ((netDomIndices n m net r).getD 0 0)) 0)
                    (dl.getD ((netDomIndices n m net r).getD 0 0) 0)
                    (dl.getD (netPermPartner n m net r j ((netDomIndices n m net r).getD 1 0)) 0)
                    (dl.getD ((netDomIndices n m net r).getD 1 0) 0))
                  rw [hsre]; exact hwf_l
            · obtain ⟨xi, hxi, hgx⟩ := List.mem_flatMap.1 h3
              exact (hcpc_aux xi hxi).2 g hgx
          · simp only [fanG, List.mem_flatMap, List.mem_range, List.mem_filter,
              decide_eq_true_eq, crossTwoFanRawGB_eq_flatMap, List.mem_filterMap] at h4
            obtain ⟨i, hi, j, ⟨hj, _⟩, y, hy, z, hz, hopt⟩ := h4
            have hrep_n : ∀ k < allReps.length, ∀ u ∈ allReps.getD k [], u < n := by
              intro k hk u hu
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
                Option.getD_some] at hu
              have hmem_k : allReps[k] ∈ allReps := List.getElem_mem hk
              rcases List.mem_append.1 hmem_k with hs | hc
              · obtain ⟨e, he, heq⟩ := List.mem_map.1 hs; rw [← heq] at hu
                rw [List.mem_singleton.1 hu]
                obtain ⟨hene, _, hein⟩ := hs2_wf e he
                exact (hein _ (getLastD_eq_getLast_of_ne_nil hene ▸ List.getLast_mem hene)).1
              · obtain ⟨xi, hxi, heq⟩ := List.mem_map.1 hc; rw [← heq] at hu
                exact (hcpc_aux xi hxi).1 u hu
            have hyn := hrep_n i hi y hy; have hzn := hrep_n j hj z hz
            cases hcb : netIsComplete n m net y z
            · rw [hcb, ite_eq_right Bool.false_ne_true] at hopt
              cases hf : netFindTwoFan n m net y z with
              | none => rw [hf] at hopt; cases hopt
              | some ab =>
                rw [hf] at hopt; dsimp only at hopt
                split_ifs at hopt with h1 h2
                · cases hopt; exact (rawTwoFanPoly_spec h1 hzn _ _).1
                · cases hopt; exact (rawTwoFanPoly_spec h2 hyn _ _).1
            · rw [hcb] at hopt; cases hopt
        have hge : dualDiscGB Γ C =
            ((singG ++ s2G ++ cpcG ++ fanG).map (rawToMvPoly n)).toFinset := by
          rw [dualDiscGB_eq_toFinset]
          simp only [dualDiscRawGB_eq_ite, hno_emp, show ri.1 = n from rfl, hn0, m, tbl, ri, hm0,
            hnet_def, hne_b, ↓reduceIte, Bool.false_eq_true]
          exact canonRawBasis_toFinset_eq hwf_u
        rwa [← hge]
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem_raw)
      rcases List.mem_append.1 hg with h123 | h4
      · rcases List.mem_append.1 h123 with h12 | h3
        · rcases List.mem_append.1 h12 with h1 | h2
          · obtain ⟨pa, hpa, rfl⟩ := List.mem_map.1 h1
            simp only [singletonRawVars_eq_map_filter, List.mem_map, List.mem_filter,
              List.mem_range, decide_eq_true_eq] at hpa
            obtain ⟨p, ⟨hpn, hlen1⟩, rfl⟩ := hpa
            obtain ⟨ai, hspe⟩ : ∃ ai, netDomIndices n m net p = [ai] := by
              rcases hl : netDomIndices n m net p with _ | ⟨a, _ | _⟩
              · simp [hl] at hlen1
              · exact ⟨a, rfl⟩
              · simp [hl] at hlen1
            obtain ⟨ham, _⟩ := (mem_netDomIndices_iff (D := D) ⟨p, hpn⟩ ai).1 (by rw [hspe]; simp)
            refine Or.inl ⟨⟨p, hpn⟩, idxToDom ⟨ai, ham⟩, hlen1, (idxToDom ⟨ai, ham⟩).2, ?_⟩
            change rawToMvPoly n (rawDomainPoly p [dl.getD ((netDomIndices n m net p).headD 0) 0]) =
              domainPoly {(idxToDom (D := D) ⟨ai, ham⟩ : ℚ)} ⟨p, hpn⟩
            rw [hspe, List.headD_cons, domList_getD_eq ham]
            simpa using (rawDomainPoly_spec hpn [(idxToDom (D := D) ⟨ai, ham⟩ : ℚ)]).2.2.2
              (List.nodup_singleton _)
          · obtain ⟨e, he, hge⟩ := List.mem_flatMap.1 h2
            obtain ⟨hene, hes, hein⟩ := hs2_wf e he
            set r := e.getLastD 0
            have hrm : r ∈ e := by rw [show r = e.getLast hene from
              getLastD_eq_getLast_of_ne_nil hene]; exact List.getLast_mem hene
            have hrn : r < n := (hein r hrm).1
            have hsr_len : (netDomIndices n m net r).length = 2 :=
              le_antisymm ((hein r hrm).2.2.resolve_left (by decide)) (hein r hrm).2.1
            have hsr_nd : (netDomIndices n m net r).Nodup := List.nodup_range.filter _
            obtain ⟨b1i, b2i, hsre⟩ : ∃ x y, netDomIndices n m net r = [x, y] := by
              rcases hl : netDomIndices n m net r with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
              · simp [hl] at hsr_len
              · simp [hl] at hsr_len
              · exact ⟨x, y, rfl⟩
              · simp [hl] at hsr_len
            obtain ⟨hb1m, hb1d⟩ :=
              (mem_netDomIndices_iff (D := D) ⟨r, hrn⟩ b1i).1 (by rw [hsre]; simp)
            obtain ⟨hb2m, hb2d⟩ :=
              (mem_netDomIndices_iff (D := D) ⟨r, hrn⟩ b2i).1 (by rw [hsre]; simp)
            let b1 : D := idxToDom ⟨b1i, hb1m⟩; let b2 : D := idxToDom ⟨b2i, hb2m⟩
            have hbq : (b1 : ℚ) ≠ (b2 : ℚ) := fun he ↦ by
              have := congrArg (fun d ↦ (domToIdx d).1) (Subtype.ext he : b1 = b2)
              simp only [b1, b2, domToIdx_idxToDom] at this
              rw [hsre] at hsr_nd; exact (List.nodup_cons.1 hsr_nd).1 (by simp [this])
            rcases List.mem_cons.1 hge with rfl | hgl
            · refine Or.inr (Or.inl ⟨⟨r, hrn⟩, {(b1 : ℚ), (b2 : ℚ)}, ⟨e, he, rfl⟩,
                fun x hx ↦ (Finset.mem_insert.1 hx).elim (· ▸ b1.2)
                  (fun h ↦ Finset.mem_singleton.1 h ▸ b2.2), Finset.card_pair hbq, ?_⟩)
              change rawToMvPoly n (rawDomainPoly r
                [dl.getD ((netDomIndices n m net r).getD 0 0) 0,
                 dl.getD ((netDomIndices n m net r).getD 1 0) 0]) = _
              rw [hsre, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
                domList_getD_eq hb1m, domList_getD_eq hb2m]
              simpa using (rawDomainPoly_spec hrn [(b1 : ℚ), (b2 : ℚ)]).2.2.2 (by simp [hbq])
            · obtain ⟨j, hjf, rfl⟩ := List.mem_map.1 hgl
              obtain ⟨hje, hjne_b⟩ := List.mem_filter.1 hjf
              have hjne : j ≠ r := of_decide_eq_true hjne_b
              have hjr : j < r := by
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hje
                have hrl : r = e[e.length - 1]'(Nat.sub_lt
                  (List.length_pos_iff.2 hene) (by omega)) :=
                  (getLastD_eq_getLast_of_ne_nil hene).trans (List.getLast_eq_getElem hene)
                rw [hrl] at hjne ⊢
                exact List.pairwise_iff_getElem.1 hes idx (e.length - 1) hidx _
                  (lt_of_le_of_ne (Nat.le_sub_one_of_lt hidx) fun h ↦ hjne (by simp [h]))
              have hjn : j < n := hjr.trans hrn
              obtain ⟨ha1m, _, hr1⟩ := netPermPartner_spec hpc ⟨r, hrn⟩ ⟨j, hjn⟩ hb1m hb1d
              obtain ⟨ha2m, _, hr2⟩ := netPermPartner_spec hpc ⟨r, hrn⟩ ⟨j, hjn⟩ hb2m hb2d
              let a1 : D := idxToDom ⟨_, ha1m⟩; let a2 : D := idxToDom ⟨_, ha2m⟩
              have hperm := (netIsPerm_iff hpc hdom_ne ⟨r, hrn⟩ ⟨j, hjn⟩).1
                ((hs2_iff e he r hrm ⟨j, hjn⟩).1 hje)
              have haq : (a1 : ℚ) ≠ (a2 : ℚ) := fun he ↦ hbq
                (congrArg Subtype.val (hperm.2 b1 b2 a1 hr1 (Subtype.ext he ▸ hr2)))
              have hsp := rawLinePoly_spec hjr hrn haq hbq
              have hlp_eq : rawLinePoly j r
                  (dl.getD (netPermPartner n m net r j ((netDomIndices n m net r).getD 0 0)) 0)
                  (dl.getD ((netDomIndices n m net r).getD 0 0) 0)
                  (dl.getD (netPermPartner n m net r j ((netDomIndices n m net r).getD 1 0)) 0)
                  (dl.getD ((netDomIndices n m net r).getD 1 0) 0) =
                  rawLinePoly j r (a1 : ℚ) (b1 : ℚ) (a2 : ℚ) (b2 : ℚ) := by
                rw [hsre, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
                  domList_getD_eq hb1m, domList_getD_eq hb2m, domList_getD_eq ha1m,
                  domList_getD_eq ha2m]
              refine Or.inr (Or.inr (Or.inl ⟨⟨j, hjn⟩, ⟨r, hrn⟩,
                ((a2 : ℚ) - a1) / ((b2 : ℚ) - b1),
                (a1 : ℚ) - ((a2 : ℚ) - a1) / ((b2 : ℚ) - b1) * b1,
                ⟨e, he, hje, hjne⟩, ⟨e, he, rfl⟩, ⟨e, he, hje, rfl⟩, hjr,
                div_ne_zero (sub_ne_zero.2 haq.symm) (sub_ne_zero.2 hbq.symm), ?_, ?_⟩))
              · change rawToMvPoly n (rawLinePoly j r _ _ _ _) ∈ setL D n
                rw [hlp_eq]; exact hsp.2.2.2.2.2 D a1.2 a2.2 b1.2 b2.2
              · change rawToMvPoly n (rawLinePoly j r _ _ _ _) = _
                rw [hlp_eq, hsp.2.1]
        · obtain ⟨xi, hxi, hgx⟩ := List.mem_flatMap.1 h3
          obtain ⟨p, hpn, S, hxe, hSsub, hSc, _, hset⟩ := hcpc_sing xi hxi
          have hfm : rawToMvPoly n g = domainPoly S ⟨p, hpn⟩ :=
            Finset.mem_singleton.1 (hset ▸ List.mem_toFinset.2 (List.mem_map_of_mem hgx))
          have hp_cpc : (⟨p, hpn⟩ : Fin n) ∈ cpcRepSet := by change [p] ∈ cpcCls; rwa [← hxe]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨p, hpn⟩, S, hp_cpc, hSsub,
            hSc.symm ▸ hrole_sz.2.2.2.1 ⟨p, hpn⟩ hp_cpc, hSc, hfm⟩)))
      · simp only [fanG, List.mem_flatMap, List.mem_range, List.mem_filter,
          decide_eq_true_eq, crossTwoFanRawGB_eq_flatMap, List.mem_filterMap] at h4
        obtain ⟨i, hi, j, ⟨hj, _⟩, y, hy, z, hz, hopt⟩ := h4
        have hrep_role : ∀ k < allReps.length, ∀ u ∈ allReps.getD k [],
            ∃ hun : u < n, (⟨u, hun⟩ : Fin n) ∈ s2RepSet ∨ (⟨u, hun⟩ : Fin n) ∈ cpcRepSet := by
          intro k hk u hu
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
            Option.getD_some] at hu
          rcases List.mem_append.1 (List.getElem_mem hk) with hs | hc
          · obtain ⟨e, he, heq⟩ := List.mem_map.1 hs; rw [← heq, List.mem_singleton] at hu
            subst hu; obtain ⟨hene, _, hein⟩ := hs2_wf e he
            exact ⟨(hein _ (getLastD_eq_getLast_of_ne_nil hene ▸ List.getLast_mem hene)).1,
              Or.inl ⟨e, he, rfl⟩⟩
          · obtain ⟨xi, hxi, heq⟩ := List.mem_map.1 hc
            obtain ⟨p, hpn, _, hxe, _, _, hsp, _⟩ := hcpc_sing xi hxi
            rw [← heq, hsp, List.mem_singleton] at hu; subst hu
            exact ⟨hpn, Or.inr (by change [u] ∈ cpcCls; rwa [← hxe])⟩
        obtain ⟨hyn, hyrole⟩ := hrep_role i hi y hy
        obtain ⟨hzn, hzrole⟩ := hrep_role j hj z hz
        cases hcb : netIsComplete n m net y z
        · rw [hcb, ite_eq_right Bool.false_ne_true] at hopt
          cases hf : netFindTwoFan n m net y z with
          | none => rw [hf] at hopt; cases hopt
          | some ab =>
            rw [hf] at hopt; dsimp only at hopt
            obtain ⟨ham, hbm, _, _, hfan_eq⟩ :=
              (netFindTwoFan_spec hpc ⟨y, hyn⟩ ⟨z, hzn⟩).1 ab hf
            let a : D := idxToDom ⟨ab.1, ham⟩; let b : D := idxToDom ⟨ab.2, hbm⟩
            have hiff_yz : ∀ x ∈ netDom (D := D) n net ⟨y, hyn⟩, ∀ w ∈ netDom (D :=
              D) n net ⟨z, hzn⟩,
                (x, w) ∈ netRel (D := D) n net ⟨y, hyn⟩ ⟨z, hzn⟩ ↔ (x : ℚ) = a ∨ (w : ℚ) = b := by
              intro x hx w hw; rw [hfan_eq]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact Or.inl (congrArg Subtype.val (Set.mem_singleton_iff.1 h1))
                · exact Or.inr (congrArg Subtype.val (Set.mem_singleton_iff.1 h2))
              · rcases h with h1 | h2
                · exact Or.inl ⟨Set.mem_singleton_iff.2 (Subtype.ext h1), hw⟩
                · exact Or.inr ⟨hx, Set.mem_singleton_iff.2 (Subtype.ext h2)⟩
            split_ifs at hopt with h1 h2
            · cases hopt
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨y, hyn⟩, ⟨z, hzn⟩, a, b,
                hyrole, hzrole, h1, a.2, b.2, hiff_yz, ?_⟩)))
              rw [domList_getD_eq ham, domList_getD_eq hbm]
              exact (rawTwoFanPoly_spec h1 hzn _ _).2.1
            · cases hopt
              refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨z, hzn⟩, ⟨y, hyn⟩, b, a,
                hzrole, hyrole, h2, b.2, a.2, fun w hw x hx ↦ ?_, ?_⟩)))
              · exact ⟨fun h ↦ ((hiff_yz x hx w hw).1 (hpc.symm _ _ w x h)).symm,
                  fun h ↦ hpc.symm _ _ x w ((hiff_yz x hx w hw).2 h.symm)⟩
              · rw [domList_getD_eq ham, domList_getD_eq hbm]
                exact (rawTwoFanPoly_spec h2 hyn _ _).2.1
        · rw [hcb] at hopt; cases hopt
    generalize hG_def : dualDiscGB Γ C = G at hGB hprops hall_good ⊢
    clear hnet_def h1_case
    have hcpc_eq_card : ∀ (p : Fin n) (S : Finset ℚ), p ∈ cpcRepSet →
        domainPoly S p ∈ G → S.card = (netDomIndices n m net p.1).length := by
      intro p S hp hmem
      rcases hall_good (domainPoly S p) hmem with
        ⟨p', a, hp', _, he⟩ | ⟨r, Sr, hr, _, hSr, he⟩ |
        ⟨j, r, α, β, hj, _, _, hjr, hα, _, he⟩ | ⟨p', Sp, _, _, hSp, hSpc, he⟩ |
        ⟨y, z, a, b, _, _, hyz, _, _, _, he⟩
      · have hd := congrArg _root_.MonomialOrder.degLex.degree he
        rw [(degree_domainPoly _ S p).1, (degree_domainPoly _ {a} p').1,
          Finset.card_singleton] at hd
        have hsc : S.card = 1 := by simpa using congrArg Finsupp.degree hd
        have hpe : p = p' := Finsupp.single_left_injective one_ne_zero (hsc ▸ hd)
        subst hpe; have := hrole_sz.1 p hp'; have := hrole_sz.2.2.2.1 p hp; omega
      · have hd := congrArg _root_.MonomialOrder.degLex.degree he
        rw [(degree_domainPoly _ S p).1, (degree_domainPoly _ Sr r).1, hSr] at hd
        have hsc : S.card = 2 := by simpa using congrArg Finsupp.degree hd
        have hpe : p = r := Finsupp.single_left_injective (by decide) (hsc ▸ hd)
        subst hpe; have := hrole_sz.2.1 p hr; have := hrole_sz.2.2.2.1 p hp; omega
      · have hd := congrArg _root_.MonomialOrder.degLex.degree he
        rw [(degree_domainPoly _ S p).1, degLex_degree_line hjr hα β] at hd
        have hsc : S.card = 1 := by simpa using congrArg Finsupp.degree hd
        have hpe : p = j := Finsupp.single_left_injective one_ne_zero (hsc ▸ hd)
        subst hpe; have := hrole_sz.2.2.1 p hj; have := hrole_sz.2.2.2.1 p hp; omega
      · have hd := congrArg _root_.MonomialOrder.degLex.degree he
        rw [(degree_domainPoly _ S p).1, (degree_domainPoly _ Sp p').1] at hd
        have hsc : S.card = Sp.card := by simpa using congrArg Finsupp.degree hd
        have hpe : p = p' := Finsupp.single_left_injective (by omega) (hsc ▸ hd)
        subst hpe; exact hsc.trans hSpc
      · obtain ⟨hwf, hmv, ⟨tl, hcons⟩, _⟩ := rawTwoFanPoly_spec hyz z.2 a b
        have hd := congrArg _root_.MonomialOrder.degLex.degree he
        rw [(degree_domainPoly _ S p).1, ← hmv, hcons,
          (rawToMvPoly_cons_leading (hcons ▸ hwf)).2.1] at hd
        have hyv : y.1 ≠ z.1 := Nat.ne_of_lt hyz
        have hy1 : (rawToMonom n [y.1, z.1]) y = 1 := by simp [rawToMonom_apply, hyv]
        have hz1 : (rawToMonom n [y.1, z.1]) z = 1 := by simp [rawToMonom_apply, hyv]
        rw [← hd] at hy1 hz1
        by_cases hpy : p = y
        · subst hpy; simp [ne_of_lt hyz] at hz1
        · simp [hpy] at hy1
    refine isReduced_of_goodGen C net hpc hdom_eq singSet s2RepSet s2ElimSet cpcRepSet
      (fun j r ↦ ∃ e ∈ s2Cls, j.1 ∈ e ∧ e.getLastD 0 = r.1) (fun j r₁ r₂ ⟨e₁, h1, hj1, hr1⟩
        ⟨e₂, h2, hj2, hr2⟩ ↦ Fin.ext ?_) hrole_sz G hGB hprops
      (fun f hf ↦ (hall_good f hf).imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦
        h.imp_left fun ⟨p, S, h1, h2, h3, _, h5⟩ ↦ ⟨p, S, h1, h2, h3, h5⟩) hcpc_eq_card
    by_cases h12 : e₁ = e₂
    · exact hr1.symm.trans (h12 ▸ hr2)
    · obtain ⟨i₁, hi₁, he₁⟩ := List.getElem_of_mem h1
      obtain ⟨i₂, hi₂, he₂⟩ := List.getElem_of_mem h2; subst he₁ he₂
      rcases lt_or_gt_of_ne (fun h : i₁ = i₂ ↦ h12 (by subst h; rfl)) with hlt | hgt
      · exact absurd hj2 (List.pairwise_iff_getElem.1 hs2_disj i₁ i₂ hi₁ hi₂ hlt j.1 hj1)
      · exact absurd hj1 (List.pairwise_iff_getElem.1 hs2_disj i₂ i₁ hi₂ hi₁ hgt j.1 hj2)

end DualDiscCompleteOrTwoFan

end Papers.arxiv_2410_22102
