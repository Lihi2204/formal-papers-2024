module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.RegionSeparator
public import Papers.arxiv_2403_04905.UniqueShortestPaths

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Edge Subdivision and Region Intersection Representation for Geodesic Disks

Subdivides the plane graph `W.graph` of a `WellBehavedShortestPathSystem M P` at the finite set of
intermediate-value split points `m_{ij} ∈ D_i ∩ D_j` along each intersecting disk pair's shortest
path, proves that edge subdivision preserves topological planarity, represents
`diskIntersectionGraph D` as a region intersection graph over the subdivided planar host graph, and
applies Lee's $O(\sqrt{m})$ separator theorem (`RegionSeparator.lean`).

## Main results

- `exists_planar_region_representation`: every finite collection of geodesic disks in a
  well-behaved shortest-path metric has an intersection graph that is a region intersection graph
  over a finite topologically planar host graph.
- `exists_balanced_separator_diskIntersectionGraph`: Lee's $O(\sqrt{m})$ balanced vertex separator
  for `diskIntersectionGraph D`.

## References

- B. Aronov, M. de Berg, L. Theocharous, *A Clique-Based Separator for Intersection Graphs of
  Geodesic Disks in $\mathbb{R}^2$*, SoCG 2024, arXiv:2403.04905.
- J. R. Lee, *Separators in region intersection graphs*, ITCS 2017, arXiv:1602.07642.
-/

public section

namespace Papers.arxiv_2403_04905

open SimpleGraph Finset Set
open scoped BigOperators unitInterval

section PlanarSubdivision

variable {F : Set Plane} {M : ShortestPathMetric F} {P : Finset F}

/-- Canonically oriented edges of `W.graph` using a fixed linear ordering `Fintype.equivFin W.V`. -/
private noncomputable abbrev CanonEdge (W : WellBehavedShortestPathSystem M P) :=
  {e : W.V × W.V //
    (Fintype.equivFin W.V e.1).1 < (Fintype.equivFin W.V e.2).1 ∧ W.graph.Adj e.1 e.2}

/-- Affine interpolation in `I` between `a, b : I`. -/
private def interpI (a b s : I) : I :=
  ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), by
    have ha0 := a.2.1; have ha1 := a.2.2
    have hb0 := b.2.1; have hb1 := b.2.2
    have hs0 := s.2.1; have hs1 := s.2.2
    constructor <;> nlinarith⟩

private lemma continuous_interpI (a b : I) : Continuous (interpI a b) :=
  Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _

private lemma interpI_zero (a b : I) : interpI a b 0 = a := by
  apply Subtype.ext; simp [interpI]

private lemma interpI_one (a b : I) : interpI a b 1 = b := by
  apply Subtype.ext; simp [interpI]

private lemma interpI_symm (a b s : I) : interpI b a s = interpI a b (unitInterval.symm s) := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * (b : ℝ) + (s : ℝ) * (a : ℝ) =
    (1 - (1 - (s : ℝ))) * (a : ℝ) + (1 - (s : ℝ)) * (b : ℝ)
  ring

private lemma interpI_injective {a b : I} (hab : a ≠ b) : Function.Injective (interpI a b) := by
  intro s₁ s₂ h
  have hval : (1 - (s₁ : ℝ)) * (a : ℝ) + (s₁ : ℝ) * (b : ℝ) =
      (1 - (s₂ : ℝ)) * (a : ℝ) + (s₂ : ℝ) * (b : ℝ) := congrArg Subtype.val h
  have hne : (b : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hab (Subtype.ext heq.symm))
  have hmul : ((s₁ : ℝ) - (s₂ : ℝ)) * ((b : ℝ) - (a : ℝ)) = 0 := by linarith
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne))

private lemma interpI_image_Ioo {a b : I} (hab : a < b) :
    interpI a b '' Ioo (0 : I) 1 = Ioo a b := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hs0' : (0 : ℝ) < s := hs0
    have hs1' : (s : ℝ) < 1 := hs1
    have hab' : (a : ℝ) < b := hab
    exact ⟨by change (a : ℝ) < _; dsimp [interpI]; nlinarith,
      by change _ < (b : ℝ); dsimp [interpI]; nlinarith⟩
  · rintro ⟨hat, htb⟩
    have hab' : (a : ℝ) < b := hab
    have hat' : (a : ℝ) < t := hat
    have htb' : (t : ℝ) < b := htb
    have hpos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab'
    let sR : ℝ := ((t : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
    have hs0 : 0 < sR := div_pos (sub_pos.mpr hat') hpos
    have hs1 : sR < 1 := (div_lt_one hpos).mpr (by linarith)
    refine ⟨⟨sR, hs0.le, hs1.le⟩, ⟨hs0, hs1⟩, ?_⟩
    apply Subtype.ext
    change (1 - sR) * (a : ℝ) + sR * (b : ℝ) = (t : ℝ)
    dsimp only [sR]
    field_simp [hpos.ne']
    ring

/-- Subdividing each edge of `W.graph` at a finite set of interior parameters `T e ⊆ (0, 1)` yields
a finite topologically planar graph `G_sub` whose vertices map into `F`, with every edge of
`W.graph` replaced by the corresponding monotone chain of subdivided edges. -/
private lemma exists_planar_subdivision (W : WellBehavedShortestPathSystem M P)
    (T : CanonEdge W → Finset I) (hT : ∀ e t, t ∈ T e → (0 : I) < t ∧ t < 1) :
    ∃ (Vsub : Type) (_ : Fintype Vsub) (_ : DecidableEq Vsub) (Gsub : SimpleGraph Vsub)
      (ptOf : Vsub → F) (origV : W.V → Vsub)
      (subV : ∀ e : CanonEdge W, T e → Vsub),
      Gsub.IsTopologicallyPlanar ∧
      (∀ v, ptOf (origV v) = v.1) ∧
      (∀ e t, ptOf (subV e t) = (W.edgePath e.2.2) t.1) ∧
      (∀ (e : CanonEdge W) (a b : I)
        (_ha : a ∈ T e ∪ ({0, 1} : Finset I)) (_hb : b ∈ T e ∪ ({0, 1} : Finset I))
        (S : Set F),
        (∀ t : I, min a b ≤ t → t ≤ max a b → (W.edgePath e.2.2 t) ∈ S) →
        ∃ (xa xb : Vsub) (hxas : ptOf xa ∈ S) (hxbs : ptOf xb ∈ S),
          (a = 0 → xa = origV e.1.1) ∧
          (a = 1 → xa = origV e.1.2) ∧
          (∀ h : a ∈ T e, xa = subV e ⟨a, h⟩) ∧
          (b = 0 → xb = origV e.1.1) ∧
          (b = 1 → xb = origV e.1.2) ∧
          (∀ h : b ∈ T e, xb = subV e ⟨b, h⟩) ∧
          (Gsub.induce {x : Vsub | ptOf x ∈ S}).Reachable ⟨xa, hxas⟩ ⟨xb, hxbs⟩) := by
  classical
  let Vsub : Type := W.V ⊕ (Σ e : CanonEdge W, T e)
  let ptOf : Vsub → F := fun x ↦ match x with
    | Sum.inl v => v.1
    | Sum.inr ⟨e, t⟩ => (W.edgePath e.2.2) t.1
  let pts : CanonEdge W → List I := fun e ↦ (T e ∪ ({0, 1} : Finset I)).sort (· ≤ ·)
  have hpts_sort : ∀ e, (pts e).Pairwise (· < ·) := fun e ↦
    (((T e ∪ ({0, 1} : Finset I)).pairwise_sort (· ≤ ·)).and
      ((T e ∪ ({0, 1} : Finset I)).sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hpts_mem : ∀ e t, t ∈ pts e ↔ t ∈ T e ∪ ({0, 1} : Finset I) := fun e t ↦
    Finset.mem_sort (· ≤ ·)
  let vOf : ∀ (e : CanonEdge W) (t : I), t ∈ T e ∪ ({0, 1} : Finset I) → Vsub := fun e t ht ↦
    if h0 : t = 0 then Sum.inl e.1.1
    else if h1 : t = 1 then Sum.inl e.1.2
    else Sum.inr ⟨e, ⟨t, by
      rcases Finset.mem_union.mp ht with hT' | h01
      · exact hT'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h01
        exact h01.elim (fun h ↦ (h0 h).elim) (fun h ↦ (h1 h).elim)⟩⟩
  have hvOf_pt : ∀ {e t ht}, ptOf (vOf e t ht) = (W.edgePath e.2.2) t := fun {e t ht} ↦ by
    dsimp only [vOf]
    by_cases h0 : t = 0
    · subst h0; simp [ptOf]
    · by_cases h1 : t = 1
      · subst h1; simp [ptOf, h0]
      · simp [ptOf, h0, h1]
  have hvOf_inj : ∀ {e t₁ ht₁ t₂ ht₂}, vOf e t₁ ht₁ = vOf e t₂ ht₂ → t₁ = t₂ := by
    intro e t₁ ht₁ t₂ ht₂ heq
    have hne_end : e.1.1 ≠ e.1.2 := fun h ↦
      Nat.ne_of_lt e.2.1 (congrArg (fun x ↦ (Fintype.equivFin W.V x).1) h)
    have h10_ne : (1 : I) ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
    dsimp only [vOf] at heq
    by_cases h10 : t₁ = 0 <;> by_cases h20 : t₂ = 0
    · exact h10.trans h20.symm
    · by_cases h21 : t₂ = 1
      · simp only [h10, h21, h10_ne, ↓reduceDIte] at heq
        exact (hne_end (Sum.inl.inj heq)).elim
      · simp only [h10, h20, h21, ↓reduceDIte] at heq
        cases heq
    · by_cases h11 : t₁ = 1
      · simp only [h11, h20, h10_ne, ↓reduceDIte] at heq
        exact (hne_end (Sum.inl.inj heq).symm).elim
      · simp only [h10, h11, h20, ↓reduceDIte] at heq
        cases heq
    · by_cases h11 : t₁ = 1 <;> by_cases h21 : t₂ = 1
      · exact h11.trans h21.symm
      · simp only [h11, h20, h21, h10_ne, ↓reduceDIte] at heq
        cases heq
      · simp only [h10, h11, h21, h10_ne, ↓reduceDIte] at heq
        cases heq
      · simp only [h10, h11, h20, h21, ↓reduceDIte] at heq
        have hpair := Sum.inr.inj heq
        have hsub : (⟨t₁, _⟩ : T e) = ⟨t₂, _⟩ := eq_of_heq (Sigma.ext_iff.mp hpair).2
        exact congrArg Subtype.val hsub
  have hstep_mem : ∀ e (k : ℕ) (hk : k < (pts e).length),
      (pts e)[k]'hk ∈ T e ∪ ({0, 1} : Finset I) := fun e k hk ↦
    (hpts_mem e _).mp (List.getElem_mem hk)
  let IsSeg (e : CanonEdge W) (k : ℕ) (hk : k + 1 < (pts e).length) (x y : Vsub) : Prop :=
    x = vOf e ((pts e)[k]'(Nat.lt_of_succ_lt hk)) (hstep_mem e k (Nat.lt_of_succ_lt hk)) ∧
    y = vOf e ((pts e)[k + 1]'hk) (hstep_mem e (k + 1) hk)
  let Gsub : SimpleGraph Vsub :=
    { Adj := fun x y ↦ ∃ (e : CanonEdge W) (k : ℕ) (hk : k + 1 < (pts e).length),
        IsSeg e k hk x y ∨ IsSeg e k hk y x
      symm := ⟨fun _ _ ⟨e, k, hk, h⟩ ↦ ⟨e, k, hk, h.symm⟩⟩
      loopless := ⟨fun x ⟨e, k, hk, h⟩ ↦ by
        have hlt : (pts e)[k]'(Nat.lt_of_succ_lt hk) < (pts e)[k + 1]'hk :=
          List.pairwise_iff_getElem.mp (hpts_sort e) k (k + 1) (Nat.lt_of_succ_lt hk) hk
            (Nat.lt_succ_self k)
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hlt.ne (hvOf_inj (ht₁ := hstep_mem e k (Nat.lt_of_succ_lt hk))
            (ht₂ := hstep_mem e (k + 1) hk) (h1.symm.trans h2))
        · exact hlt.ne (hvOf_inj (ht₁ := hstep_mem e k (Nat.lt_of_succ_lt hk))
            (ht₂ := hstep_mem e (k + 1) hk) (h1.symm.trans h2))⟩ }
  -- Uniqueness of `(e, k)` witnessing `Gsub.Adj x y`:
  have hseg_unique : ∀ {x y : Vsub} {e₁ e₂ : CanonEdge W} {k₁ k₂ : ℕ}
      {hk₁ : k₁ + 1 < (pts e₁).length} {hk₂ : k₂ + 1 < (pts e₂).length},
      (IsSeg e₁ k₁ hk₁ x y ∨ IsSeg e₁ k₁ hk₁ y x) →
      (IsSeg e₂ k₂ hk₂ x y ∨ IsSeg e₂ k₂ hk₂ y x) →
      e₁ = e₂ ∧ k₁ = k₂ := by
    intro x y e₁ e₂ k₁ k₂ hk₁ hk₂ h₁ h₂
    have he_eq : e₁ = e₂ := by
      have hfrom_inr : ∀ {e : CanonEdge W} {k : ℕ} {hk : k + 1 < (pts e).length}
          {z : Vsub} {e₀ : CanonEdge W} {t₀ : T e₀},
          (IsSeg e k hk (Sum.inr ⟨e₀, t₀⟩) z ∨ IsSeg e k hk z (Sum.inr ⟨e₀, t₀⟩)) → e = e₀ := by
        intro e k hk z e₀ t₀ hs
        have hEq : ∃ (t : I) (ht : t ∈ T e ∪ ({0, 1} : Finset I)),
            vOf e t ht = Sum.inr ⟨e₀, t₀⟩ := by
          rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨(pts e)[k]'(Nat.lt_of_succ_lt hk), hstep_mem e k (Nat.lt_of_succ_lt hk), h1.symm⟩
          · exact ⟨(pts e)[k + 1]'hk, hstep_mem e (k + 1) hk, h2.symm⟩
        obtain ⟨t, ht, hvt⟩ := hEq
        dsimp only [vOf] at hvt
        have h10_ne : (1 : I) ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
        by_cases h0 : t = 0
        · simp only [h0, ↓reduceDIte] at hvt; cases hvt
        · by_cases h1 : t = 1
          · simp only [h1, h10_ne, ↓reduceDIte] at hvt; cases hvt
          · simp only [h0, h1, ↓reduceDIte] at hvt
            exact (Sigma.ext_iff.mp (Sum.inr.inj hvt)).1
      cases x with
      | inr p => rcases p with ⟨e₀, t₀⟩; exact (hfrom_inr h₁).trans (hfrom_inr h₂).symm
      | inl vx =>
        cases y with
        | inr q => rcases q with ⟨e₀, t₀⟩; exact (hfrom_inr h₁.symm).trans (hfrom_inr h₂.symm).symm
        | inl vy =>
          have hend : ∀ {e : CanonEdge W} {k : ℕ} {hk : k + 1 < (pts e).length},
              (IsSeg e k hk (Sum.inl vx) (Sum.inl vy) ∨
                IsSeg e k hk (Sum.inl vy) (Sum.inl vx)) →
              (vx = e.1.1 ∧ vy = e.1.2) ∨ (vy = e.1.1 ∧ vx = e.1.2) := by
            intro e k hk hs
            have h01 : ∀ {v : W.V} {t : I} {ht : t ∈ T e ∪ ({0, 1} : Finset I)},
                Sum.inl v = vOf e t ht → (t = 0 ∧ v = e.1.1) ∨ (t = 1 ∧ v = e.1.2) := by
              intro v t ht hv
              have h10_ne : (1 : I) ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
              dsimp only [vOf] at hv
              by_cases h0 : t = 0
              · simp only [h0, ↓reduceDIte] at hv; exact Or.inl ⟨h0, Sum.inl.inj hv⟩
              · by_cases h1 : t = 1
                · simp only [h1, h10_ne, ↓reduceDIte] at hv; exact Or.inr ⟨h1, Sum.inl.inj hv⟩
                · simp only [h0, h1, ↓reduceDIte] at hv; cases hv
            have hlt : (pts e)[k]'(Nat.lt_of_succ_lt hk) < (pts e)[k + 1]'hk :=
              List.pairwise_iff_getElem.mp (hpts_sort e) k (k + 1) (Nat.lt_of_succ_lt hk) hk
                (Nat.lt_succ_self k)
            have hk0 := hstep_mem e k (Nat.lt_of_succ_lt hk)
            have hk1 := hstep_mem e (k + 1) hk
            rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rcases h01 (ht := hk0) ha with ⟨h0, hv1⟩ | ⟨h1, _⟩
              · rcases h01 (ht := hk1) hb with ⟨h0', _⟩ | ⟨h1', hv2⟩
                · rw [h0, h0'] at hlt; exact (lt_irrefl _ hlt).elim
                · exact Or.inl ⟨hv1, hv2⟩
              · rcases h01 (ht := hk1) hb with ⟨h0', _⟩ | ⟨h1', _⟩
                · rw [h1, h0'] at hlt; exact absurd hlt (not_lt.mpr zero_le_one)
                · rw [h1, h1'] at hlt; exact (lt_irrefl _ hlt).elim
            · rcases h01 (ht := hk0) ha with ⟨h0, hv1⟩ | ⟨h1, _⟩
              · rcases h01 (ht := hk1) hb with ⟨h0', _⟩ | ⟨h1', hv2⟩
                · rw [h0, h0'] at hlt; exact (lt_irrefl _ hlt).elim
                · exact Or.inr ⟨hv1, hv2⟩
              · rcases h01 (ht := hk1) hb with ⟨h0', _⟩ | ⟨h1', _⟩
                · rw [h1, h0'] at hlt; exact absurd hlt (not_lt.mpr zero_le_one)
                · rw [h1, h1'] at hlt; exact (lt_irrefl _ hlt).elim
          have he1 := hend h₁
          have he2 := hend h₂
          have hord1 := e₁.2.1; have hord2 := e₂.2.1
          apply Subtype.ext
          rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1 h2
            · rw [h1, h2] at hord1; omega
          · rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2] at hord1; omega
            · exact Prod.ext h1 h2
    subst he_eq
    refine ⟨rfl, ?_⟩
    have hlt1 : (pts e₁)[k₁]'(by omega) < (pts e₁)[k₁ + 1]'hk₁ :=
      List.pairwise_iff_getElem.mp (hpts_sort e₁) k₁ (k₁ + 1) (by omega) hk₁ (Nat.lt_succ_self k₁)
    have hlt2 : (pts e₁)[k₂]'(by omega) < (pts e₁)[k₂ + 1]'hk₂ :=
      List.pairwise_iff_getElem.mp (hpts_sort e₁) k₂ (k₂ + 1) (by omega) hk₂ (Nat.lt_succ_self k₂)
    have hget_inj : ∀ {i j : ℕ} (hi : i < (pts e₁).length) (hj : j < (pts e₁).length),
        (pts e₁)[i]'hi = (pts e₁)[j]'hj → i = j := fun {i j} hi hj heq ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd heq (List.pairwise_iff_getElem.mp (hpts_sort e₁) i j hi hj hlt).ne
      · rfl
      · exact absurd heq.symm (List.pairwise_iff_getElem.mp (hpts_sort e₁) j i hj hi hgt).ne
    rcases h₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact hget_inj (Nat.lt_of_succ_lt hk₁) (Nat.lt_of_succ_lt hk₂)
        (hvOf_inj (ht₁ := hstep_mem e₁ k₁ (Nat.lt_of_succ_lt hk₁))
          (ht₂ := hstep_mem e₁ k₂ (Nat.lt_of_succ_lt hk₂)) (h1a.symm.trans h2a))
    · have ha := hvOf_inj (ht₁ := hstep_mem e₁ k₁ (Nat.lt_of_succ_lt hk₁))
        (ht₂ := hstep_mem e₁ (k₂ + 1) hk₂) (h1a.symm.trans h2b)
      have hb := hvOf_inj (ht₁ := hstep_mem e₁ (k₁ + 1) hk₁)
        (ht₂ := hstep_mem e₁ k₂ (Nat.lt_of_succ_lt hk₂)) (h1b.symm.trans h2a)
      exact (lt_asymm (ha ▸ hlt1) (hb ▸ hlt2)).elim
    · have ha := hvOf_inj (ht₁ := hstep_mem e₁ k₁ (Nat.lt_of_succ_lt hk₁))
        (ht₂ := hstep_mem e₁ (k₂ + 1) hk₂) (h1a.symm.trans h2b)
      have hb := hvOf_inj (ht₁ := hstep_mem e₁ (k₁ + 1) hk₁)
        (ht₂ := hstep_mem e₁ k₂ (Nat.lt_of_succ_lt hk₂)) (h1b.symm.trans h2a)
      exact (lt_asymm (hb ▸ hlt1) (ha ▸ hlt2)).elim
    · exact hget_inj (Nat.lt_of_succ_lt hk₁) (Nat.lt_of_succ_lt hk₂)
        (hvOf_inj (ht₁ := hstep_mem e₁ k₁ (Nat.lt_of_succ_lt hk₁))
          (ht₂ := hstep_mem e₁ k₂ (Nat.lt_of_succ_lt hk₂)) (h1a.symm.trans h2a))
  -- Build topological planar drawing `(νsub, γsub)` of `Gsub` in `ℂ`!
  let νsub : Vsub → ℂ := fun x ↦ planeToComplex (ptOf x).1
  have hν_inj : Function.Injective νsub := by
    intro x y hxy
    have hD := W.isPlanarDrawing
    cases x with
    | inl vx =>
      cases y with
      | inl vy => exact congrArg Sum.inl (hD.injective_vertex hxy)
      | inr p =>
        rcases p with ⟨e, t⟩
        have ht01 : t.1 ∈ Ioo (0 : I) 1 := hT e t.1 t.2
        exact (hD.vertex_notMem_image_Ioo e.2.2 vx ⟨t.1, ht01, hxy.symm⟩).elim
    | inr p₁ =>
      rcases p₁ with ⟨e₁, t₁⟩
      cases y with
      | inl vy =>
        have ht01 : t₁.1 ∈ Ioo (0 : I) 1 := hT e₁ t₁.1 t₁.2
        exact (hD.vertex_notMem_image_Ioo e₁.2.2 vy ⟨t₁.1, ht01, hxy⟩).elim
      | inr p₂ =>
        rcases p₂ with ⟨e₂, t₂⟩
        have ht₁ : t₁.1 ∈ Ioo (0 : I) 1 := hT e₁ t₁.1 t₁.2
        have ht₂ : t₂.1 ∈ Ioo (0 : I) 1 := hT e₂ t₂.1 t₂.2
        have heq_e : e₁ = e₂ := by
          by_contra hne
          have hsym_ne : s(e₁.1.1, e₁.1.2) ≠ s(e₂.1.1, e₂.1.2) := by
            intro hs
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hne (Subtype.ext (Prod.ext h1 h2))
            · have hord1 := e₁.2.1; have hord2 := e₂.2.1
              rw [h1, h2] at hord1; omega
          exact Set.disjoint_left.mp (hD.disjoint_image_Ioo e₁.2.2 e₂.2.2 hsym_ne)
            ⟨t₁.1, ht₁, rfl⟩ ⟨t₂.1, ht₂, hxy.symm⟩
        subst heq_e
        have ht_eq : t₁.1 = t₂.1 := hD.injective_arc e₁.2.2 hxy
        exact congrArg (fun t : T e₁ ↦ (Sum.inr ⟨e₁, t⟩ : Vsub)) (Subtype.ext ht_eq)
  let γsub : ∀ ⦃x y : Vsub⦄, Gsub.Adj x y → _root_.Path (νsub x) (νsub y) := fun x y h ↦
    let e := h.choose
    let k := h.choose_spec.choose
    let hk : k + 1 < (pts e).length := h.choose_spec.choose_spec.choose
    let hseg := h.choose_spec.choose_spec.choose_spec
    let a := (pts e)[k]'(Nat.lt_of_succ_lt hk)
    let b := (pts e)[k + 1]'hk
    let c := (W.edgePath e.2.2).map (planeToComplex.continuous.comp continuous_subtype_val)
    if hf : IsSeg e k hk x y then
      { toFun := fun s ↦ c (interpI a b s)
        continuous_toFun := c.continuous.comp (continuous_interpI a b)
        source' := by
          rw [interpI_zero]; dsimp only [c, νsub]
          rw [hf.1, hvOf_pt (ht := hstep_mem e k (Nat.lt_of_succ_lt hk))]; rfl
        target' := by
          rw [interpI_one]; dsimp only [c, νsub]
          rw [hf.2, hvOf_pt (ht := hstep_mem e (k + 1) hk)]; rfl }
    else
      have hr : IsSeg e k hk y x := hseg.resolve_left hf
      { toFun := fun s ↦ c (interpI b a s)
        continuous_toFun := c.continuous.comp (continuous_interpI b a)
        source' := by
          rw [interpI_zero]; dsimp only [c, νsub]
          rw [hr.2, hvOf_pt (ht := hstep_mem e (k + 1) hk)]; rfl
        target' := by
          rw [interpI_one]; dsimp only [c, νsub]
          rw [hr.1, hvOf_pt (ht := hstep_mem e k (Nat.lt_of_succ_lt hk))]; rfl }
  have hγ_Ioo : ∀ {x y : Vsub} (h : Gsub.Adj x y) (e : CanonEdge W) (k : ℕ)
      (hk : k + 1 < (pts e).length),
      (IsSeg e k hk x y ∨ IsSeg e k hk y x) →
      γsub h '' Ioo (0 : I) 1 =
        ((W.edgePath e.2.2).map (planeToComplex.continuous.comp continuous_subtype_val)) ''
          Ioo ((pts e)[k]'(Nat.lt_of_succ_lt hk)) ((pts e)[k + 1]'hk) := by
    intro x y h e k hk hseg
    have huniq := hseg_unique h.choose_spec.choose_spec.choose_spec hseg
    let e₀ := h.choose
    let k₀ := h.choose_spec.choose
    let hk₀ : k₀ + 1 < (pts e₀).length := h.choose_spec.choose_spec.choose
    have he₀ : e₀ = e := huniq.1
    have hk₀_eq : k₀ = k := huniq.2
    have hlt₀ : (pts e₀)[k₀]'(Nat.lt_of_succ_lt hk₀) < (pts e₀)[k₀ + 1]'hk₀ :=
      List.pairwise_iff_getElem.mp (hpts_sort e₀) k₀ (k₀ + 1) (Nat.lt_of_succ_lt hk₀) hk₀
        (Nat.lt_succ_self k₀)
    have himg₀ : γsub h '' Ioo (0 : I) 1 =
        ((W.edgePath e₀.2.2).map (planeToComplex.continuous.comp continuous_subtype_val)) ''
          Ioo ((pts e₀)[k₀]'(Nat.lt_of_succ_lt hk₀)) ((pts e₀)[k₀ + 1]'hk₀) := by
      dsimp only [γsub]
      split_ifs with hf
      · change (((W.edgePath e₀.2.2).map (planeToComplex.continuous.comp continuous_subtype_val)) ∘
            interpI ((pts e₀)[k₀]'(Nat.lt_of_succ_lt hk₀)) ((pts e₀)[k₀ + 1]'hk₀)) ''
              Ioo (0 : I) 1 = _
        rw [Set.image_comp, interpI_image_Ioo hlt₀]
      · have hsym_img :
            interpI ((pts e₀)[k₀ + 1]'hk₀) ((pts e₀)[k₀]'(Nat.lt_of_succ_lt hk₀)) '' Ioo (0 : I) 1 =
            Ioo ((pts e₀)[k₀]'(Nat.lt_of_succ_lt hk₀)) ((pts e₀)[k₀ + 1]'hk₀) := by
          have hfn : interpI ((pts e₀)[k₀ + 1]'hk₀) ((pts e₀)[k₀]'(Nat.lt_of_succ_lt hk₀)) =
              interpI ((pts e₀)[k₀]'(Nat.lt_of_succ_lt hk₀)) ((pts e₀)[k₀ + 1]'hk₀) ∘
                unitInterval.symm := funext fun s ↦
            interpI_symm ((pts e₀)[k₀]'(Nat.lt_of_succ_lt hk₀)) ((pts e₀)[k₀ + 1]'hk₀) s
          rw [hfn, Set.image_comp]
          have hsym_Ioo : unitInterval.symm '' Ioo (0 : I) 1 = Ioo (0 : I) 1 := by
            ext s; simp only [Set.mem_image, Set.mem_Ioo]
            constructor
            · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
              have ht0' : (0 : ℝ) < t := ht0; have ht1' : (t : ℝ) < 1 := ht1
              exact ⟨by change (0 : ℝ) < 1 - t; linarith, by change 1 - (t : ℝ) < 1; linarith⟩
            · rintro ⟨hs0, hs1⟩
              have hs0' : (0 : ℝ) < s := hs0; have hs1' : (s : ℝ) < 1 := hs1
              exact ⟨unitInterval.symm s, ⟨by change (0 : ℝ) < 1 - s; linarith,
                by change 1 - (s : ℝ) < 1; linarith⟩, unitInterval.symm_symm s⟩
          rw [hsym_Ioo, interpI_image_Ioo hlt₀]
        change (((W.edgePath e₀.2.2).map (planeToComplex.continuous.comp continuous_subtype_val)) ∘
            interpI ((pts e₀)[k₀ + 1]'hk₀) ((pts e₀)[k₀]'(Nat.lt_of_succ_lt hk₀))) ''
              Ioo (0 : I) 1 = _
        rw [Set.image_comp, hsym_img]
    rw [himg₀]
    subst he₀; subst hk₀_eq; rfl
  have hPlanar : Gsub.IsPlanarDrawing νsub γsub := by
    have hD := W.isPlanarDrawing
    rw [SimpleGraph.isPlanarDrawing_iff]
    refine ⟨hν_inj, ?_, ?_, ?_, ?_⟩
    · intro x y h
      let e := h.choose; let k := h.choose_spec.choose
      let hk : k + 1 < (pts e).length := h.choose_spec.choose_spec.choose
      have hlt : (pts e)[k]'(Nat.lt_of_succ_lt hk) < (pts e)[k + 1]'hk :=
        List.pairwise_iff_getElem.mp (hpts_sort e) k (k + 1) (Nat.lt_of_succ_lt hk) hk
          (Nat.lt_succ_self k)
      dsimp only [γsub]
      split_ifs
      · exact (hD.injective_arc e.2.2).comp (interpI_injective hlt.ne)
      · exact (hD.injective_arc e.2.2).comp (interpI_injective hlt.ne')
    · intro x y h
      obtain ⟨e, k, hk, hseg⟩ := h
      have hrange : ∀ {u v : Vsub} (huv : Gsub.Adj u v),
          (IsSeg e k hk u v ∨ IsSeg e k hk v u) →
          Set.range (γsub huv) =
            ((W.edgePath e.2.2).map (planeToComplex.continuous.comp continuous_subtype_val)) ''
              Icc ((pts e)[k]'(Nat.lt_of_succ_lt hk)) ((pts e)[k + 1]'hk) := by
        intro u v huv hseg'
        have hlt : (pts e)[k]'(Nat.lt_of_succ_lt hk) < (pts e)[k + 1]'hk :=
          List.pairwise_iff_getElem.mp (hpts_sort e) k (k + 1) (Nat.lt_of_succ_lt hk) hk
            (Nat.lt_succ_self k)
        have hIoo := hγ_Ioo huv e k hk hseg'
        have hEnd : ({νsub u, νsub v} : Set ℂ) =
            {((W.edgePath e.2.2).map (planeToComplex.continuous.comp continuous_subtype_val))
              ((pts e)[k]'(Nat.lt_of_succ_lt hk)),
             ((W.edgePath e.2.2).map (planeToComplex.continuous.comp continuous_subtype_val))
              ((pts e)[k + 1]'hk)} := by
          rcases hseg' with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · dsimp only [νsub]
            rw [hu, hv, hvOf_pt (ht := hstep_mem e k (Nat.lt_of_succ_lt hk)),
              hvOf_pt (ht := hstep_mem e (k + 1) hk)]; rfl
          · dsimp only [νsub]
            rw [hu, hv, hvOf_pt (ht := hstep_mem e k (Nat.lt_of_succ_lt hk)),
              hvOf_pt (ht := hstep_mem e (k + 1) hk)]; exact Set.pair_comm _ _
        have hfull : Set.range (γsub huv) =
            (γsub huv '' Ioo (0 : I) 1) ∪ {νsub u, νsub v} := by
          ext z
          simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_Ioo, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨s, rfl⟩
            rcases eq_or_lt_of_le s.2.1 with h0 | h0
            · right; left
              have hs0 : s = 0 := Subtype.ext h0.symm
              rw [hs0]; exact (γsub huv).source
            · rcases eq_or_lt_of_le s.2.2 with h1 | h1
              · right; right
                have hs1 : s = 1 := Subtype.ext h1
                rw [hs1]; exact (γsub huv).target
              · left; exact ⟨s, ⟨h0, h1⟩, rfl⟩
          · rintro (⟨s, _, rfl⟩ | rfl | rfl)
            · exact ⟨s, rfl⟩
            · exact ⟨0, (γsub huv).source⟩
            · exact ⟨1, (γsub huv).target⟩
        have hIcc : Icc ((pts e)[k]'(Nat.lt_of_succ_lt hk)) ((pts e)[k + 1]'hk) =
            Ioo ((pts e)[k]'(Nat.lt_of_succ_lt hk)) ((pts e)[k + 1]'hk) ∪
              {(pts e)[k]'(Nat.lt_of_succ_lt hk), (pts e)[k + 1]'hk} := by
          ext t; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioo, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with rfl | h1'
            · exact Or.inr (Or.inl rfl)
            · rcases eq_or_lt_of_le h2 with rfl | h2'
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl ⟨h1', h2'⟩
          · rintro (⟨h1, h2⟩ | rfl | rfl)
            · exact ⟨h1.le, h2.le⟩
            · exact ⟨le_rfl, hlt.le⟩
            · exact ⟨hlt.le, le_rfl⟩
        rw [hfull, hIoo, hEnd, hIcc, Set.image_union, Set.image_pair]
      have h_orig : Gsub.Adj x y := ⟨e, k, hk, hseg⟩
      rw [hrange h_orig.symm hseg.symm, hrange h_orig hseg]
    · intro x y h w hw
      obtain ⟨e, k, hk, hseg⟩ := h
      rw [hγ_Ioo ⟨e, k, hk, hseg⟩ e k hk hseg] at hw
      obtain ⟨t, ⟨ht1, ht2⟩, hteq⟩ := hw
      have ht01 : t ∈ Ioo (0 : I) 1 := ⟨lt_of_le_of_lt ((pts e)[k]'(Nat.lt_of_succ_lt hk)).2.1 ht1,
        lt_of_lt_of_le ht2 ((pts e)[k + 1]'hk).2.2⟩
      cases w with
      | inl vw =>
        exact hD.vertex_notMem_image_Ioo e.2.2 vw ⟨t, ht01, hteq⟩
      | inr p' =>
        rcases p' with ⟨e', t'⟩
        have ht'01 : t'.1 ∈ Ioo (0 : I) 1 := hT e' t'.1 t'.2
        by_cases he : e = e'
        · subst he
          have ht_eq : t = t'.1 := hD.injective_arc e.2.2 hteq
          subst ht_eq
          have hmem : t'.1 ∈ pts e := (hpts_mem e _).mpr (Finset.mem_union_left _ t'.2)
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
          have hle_or_ge : j ≤ k ∨ k + 1 ≤ j := by omega
          rcases hle_or_ge with hle | hge
          · have h1 : (pts e)[j]'hj ≤ (pts e)[k]'(Nat.lt_of_succ_lt hk) := by
              rcases eq_or_lt_of_le hle with rfl | hlt
              · exact le_rfl
              · exact (List.pairwise_iff_getElem.mp (hpts_sort e) j k hj
                  (Nat.lt_of_succ_lt hk) hlt).le
            rw [hget] at h1; exact not_lt.mpr h1 ht1
          · have h2 : (pts e)[k + 1]'hk ≤ (pts e)[j]'hj := by
              rcases eq_or_lt_of_le hge with rfl | hlt
              · exact le_rfl
              · exact (List.pairwise_iff_getElem.mp (hpts_sort e) (k + 1) j hk hj hlt).le
            rw [hget] at h2; exact not_lt.mpr h2 ht2
        · have hsym_ne : s(e.1.1, e.1.2) ≠ s(e'.1.1, e'.1.2) := by
            intro hs; rw [Sym2.eq_iff] at hs
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact he (Subtype.ext (Prod.ext h1 h2))
            · have hord1 := e.2.1; have hord2 := e'.2.1; rw [h1, h2] at hord1; omega
          exact Set.disjoint_left.mp (hD.disjoint_image_Ioo e.2.2 e'.2.2 hsym_ne)
            ⟨t, ht01, rfl⟩ ⟨t'.1, ht'01, hteq.symm⟩
    · intro x₁ y₁ x₂ y₂ h₁ h₂ hne
      obtain ⟨e₁, k₁, hk₁, hseg₁⟩ := h₁
      obtain ⟨e₂, k₂, hk₂, hseg₂⟩ := h₂
      rw [hγ_Ioo ⟨e₁, k₁, hk₁, hseg₁⟩ e₁ k₁ hk₁ hseg₁,
        hγ_Ioo ⟨e₂, k₂, hk₂, hseg₂⟩ e₂ k₂ hk₂ hseg₂]
      rw [Set.disjoint_left]
      rintro z ⟨t₁, ⟨h1a, h1b⟩, rfl⟩ ⟨t₂, ⟨h2a, h2b⟩, hteq⟩
      have ht₁ : t₁ ∈ Ioo (0 : I) 1 :=
        ⟨lt_of_le_of_lt ((pts e₁)[k₁]'(Nat.lt_of_succ_lt hk₁)).2.1 h1a,
         lt_of_lt_of_le h1b ((pts e₁)[k₁ + 1]'hk₁).2.2⟩
      have ht₂ : t₂ ∈ Ioo (0 : I) 1 :=
        ⟨lt_of_le_of_lt ((pts e₂)[k₂]'(Nat.lt_of_succ_lt hk₂)).2.1 h2a,
         lt_of_lt_of_le h2b ((pts e₂)[k₂ + 1]'hk₂).2.2⟩
      by_cases he : e₁ = e₂
      · subst he
        have ht_eq : t₁ = t₂ := hD.injective_arc e₁.2.2 hteq.symm
        subst ht_eq
        have hk_ne : k₁ ≠ k₂ := by
          intro hkeq; subst hkeq
          rcases hseg₁ with ⟨hx1, hy1⟩ | ⟨hy1, hx1⟩ <;> rcases hseg₂ with ⟨hx2, hy2⟩ | ⟨hy2, hx2⟩
          · exact hne (by rw [hx1, hy1, hx2, hy2])
          · exact hne (by rw [hx1, hy1, hx2, hy2, Sym2.eq_swap])
          · exact hne (by rw [hx1, hy1, hx2, hy2, Sym2.eq_swap])
          · exact hne (by rw [hx1, hy1, hx2, hy2])
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have hle : (pts e₁)[k₁ + 1]'hk₁ ≤ (pts e₁)[k₂]'(Nat.lt_of_succ_lt hk₂) := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt'
            · exact le_rfl
            · exact (List.pairwise_iff_getElem.mp (hpts_sort e₁) (k₁ + 1) k₂ hk₁
                (Nat.lt_of_succ_lt hk₂) hlt').le
          exact not_lt.mpr hle (h2a.trans h1b)
        · have hle : (pts e₁)[k₂ + 1]'hk₂ ≤ (pts e₁)[k₁]'(Nat.lt_of_succ_lt hk₁) := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hlt'
            · exact le_rfl
            · exact (List.pairwise_iff_getElem.mp (hpts_sort e₁) (k₂ + 1) k₁ hk₂
                (Nat.lt_of_succ_lt hk₁) hlt').le
          exact not_lt.mpr hle (h1a.trans h2b)
      · have hsym_ne : s(e₁.1.1, e₁.1.2) ≠ s(e₂.1.1, e₂.1.2) := by
          intro hs; rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact he (Subtype.ext (Prod.ext h1 h2))
          · have hord1 := e₁.2.1; have hord2 := e₂.2.1; rw [h1, h2] at hord1; omega
        exact Set.disjoint_left.mp (hD.disjoint_image_Ioo e₁.2.2 e₂.2.2 hsym_ne)
          ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hteq⟩
  refine ⟨Vsub, inferInstance, inferInstance, Gsub, ptOf, Sum.inl,
    fun e t ↦ Sum.inr ⟨e, t⟩, hPlanar.isTopologicallyPlanar, fun _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  intro e a b ha hb S hS
  let xa := vOf e a ha
  let xb := vOf e b hb
  have hxas : ptOf xa ∈ S := by
    dsimp only [xa]; rw [hvOf_pt (ht := ha)]; exact hS a (min_le_left a b) (le_max_left a b)
  have hxbs : ptOf xb ∈ S := by
    dsimp only [xb]; rw [hvOf_pt (ht := hb)]; exact hS b (min_le_right a b) (le_max_right a b)
  refine ⟨xa, xb, hxas, hxbs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; dsimp only [xa, vOf]; simp only [h0, ↓reduceDIte]
  · intro h1; dsimp only [xa, vOf]
    have h10 : (1 : I) ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
    simp only [h1, h10, ↓reduceDIte]
  · intro hTa; dsimp only [xa, vOf]
    have hne0 : a ≠ 0 := (hT e a hTa).1.ne'
    have hne1 : a ≠ 1 := (hT e a hTa).2.ne
    simp only [hne0, hne1, ↓reduceDIte]
  · intro h0; dsimp only [xb, vOf]; simp only [h0, ↓reduceDIte]
  · intro h1; dsimp only [xb, vOf]
    have h10 : (1 : I) ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
    simp only [h1, h10, ↓reduceDIte]
  · intro hTb; dsimp only [xb, vOf]
    have hne0 : b ≠ 0 := (hT e b hTb).1.ne'
    have hne1 : b ≠ 1 := (hT e b hTb).2.ne
    simp only [hne0, hne1, ↓reduceDIte]
  · obtain ⟨ia, hia, hget_a⟩ := List.mem_iff_getElem.mp ((hpts_mem e a).mpr ha)
    obtain ⟨ib, hib, hget_b⟩ := List.mem_iff_getElem.mp ((hpts_mem e b).mpr hb)
    have hchain : ∀ (i j : ℕ) (hi : i < (pts e).length) (hj : j < (pts e).length),
        i ≤ j →
        (∀ m : ℕ, (hm : m < (pts e).length) → i ≤ m → m ≤ j →
          ptOf (vOf e ((pts e)[m]'hm) (hstep_mem e m hm)) ∈ S) →
        ∀ (hsi : ptOf (vOf e ((pts e)[i]'hi) (hstep_mem e i hi)) ∈ S)
          (hsj : ptOf (vOf e ((pts e)[j]'hj) (hstep_mem e j hj)) ∈ S),
        (Gsub.induce {x : Vsub | ptOf x ∈ S}).Reachable
          ⟨vOf e ((pts e)[i]'hi) (hstep_mem e i hi), hsi⟩
          ⟨vOf e ((pts e)[j]'hj) (hstep_mem e j hj), hsj⟩ := by
      intro i j hi hj hij hall hsi hsj
      induction d : j - i generalizing j with
      | zero =>
        have heq : i = j := by omega
        subst heq; exact SimpleGraph.Reachable.refl _
      | succ d ih =>
        have hj' : j - 1 < (pts e).length := by omega
        have hij' : i ≤ j - 1 := by omega
        have hsj' : ptOf (vOf e ((pts e)[j - 1]'hj') (hstep_mem e (j - 1) hj')) ∈ S :=
          hall (j - 1) hj' hij' (by omega)
        have hprev := ih (j - 1) hj' hij' (fun m hm hm1 hm2 ↦ hall m hm hm1 (by omega))
          hsj' (by omega)
        have hstep_eq : ∀ {i₁ i₂ : ℕ} (hi₁ : i₁ < (pts e).length) (hi₂ : i₂ < (pts e).length),
            i₁ = i₂ →
            vOf e ((pts e)[i₁]'hi₁) (hstep_mem e i₁ hi₁) =
              vOf e ((pts e)[i₂]'hi₂) (hstep_mem e i₂ hi₂) := by
          rintro i₁ _ hi₁ hi₂ rfl; rfl
        have hadj : Gsub.Adj (vOf e ((pts e)[j - 1]'hj') (hstep_mem e (j - 1) hj'))
            (vOf e ((pts e)[j]'hj) (hstep_mem e j hj)) :=
          ⟨e, j - 1, by omega, Or.inl ⟨rfl, hstep_eq hj (by omega) (by omega)⟩⟩
        exact hprev.trans (SimpleGraph.Adj.reachable hadj)
    have hget_le : ∀ {p q : ℕ} (hp : p < (pts e).length) (hq : q < (pts e).length),
        p ≤ q → (pts e)[p]'hp ≤ (pts e)[q]'hq := fun {p q} hp hq hpq ↦ by
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp (hpts_sort e) p q hp hq hlt).le
    have hxa_eq : xa = vOf e ((pts e)[ia]'hia) (hstep_mem e ia hia) := by
      have hv_eq : ∀ (t₁ t₂ : I) (ht₁ : t₁ ∈ T e ∪ ({0, 1} : Finset I))
          (ht₂ : t₂ ∈ T e ∪ ({0, 1} : Finset I)), t₁ = t₂ → vOf e t₁ ht₁ = vOf e t₂ ht₂ := by
        rintro t₁ _ ht₁ ht₂ rfl; rfl
      exact hv_eq a _ ha (hstep_mem e ia hia) hget_a.symm
    have hxb_eq : xb = vOf e ((pts e)[ib]'hib) (hstep_mem e ib hib) := by
      have hv_eq : ∀ (t₁ t₂ : I) (ht₁ : t₁ ∈ T e ∪ ({0, 1} : Finset I))
          (ht₂ : t₂ ∈ T e ∪ ({0, 1} : Finset I)), t₁ = t₂ → vOf e t₁ ht₁ = vOf e t₂ ht₂ := by
        rintro t₁ _ ht₁ ht₂ rfl; rfl
      exact hv_eq b _ hb (hstep_mem e ib hib) hget_b.symm
    have hsub_a : (⟨xa, hxas⟩ : {x : Vsub | ptOf x ∈ S}) =
        ⟨vOf e ((pts e)[ia]'hia) (hstep_mem e ia hia), hxa_eq ▸ hxas⟩ := Subtype.ext hxa_eq
    have hsub_b : (⟨xb, hxbs⟩ : {x : Vsub | ptOf x ∈ S}) =
        ⟨vOf e ((pts e)[ib]'hib) (hstep_mem e ib hib), hxb_eq ▸ hxbs⟩ := Subtype.ext hxb_eq
    rw [hsub_a, hsub_b]
    rcases le_total ia ib with hle | hge
    · have hall : ∀ m (hm : m < (pts e).length), ia ≤ m → m ≤ ib →
          ptOf (vOf e ((pts e)[m]'hm) (hstep_mem e m hm)) ∈ S := fun m hm hm1 hm2 ↦ by
        rw [hvOf_pt (ht := hstep_mem e m hm)]
        have h1 : a ≤ (pts e)[m]'hm := hget_a ▸ hget_le hia hm hm1
        have h2 : (pts e)[m]'hm ≤ b := hget_b ▸ hget_le hm hib hm2
        exact hS _ ((min_le_left a b).trans h1) (h2.trans (le_max_right a b))
      exact hchain ia ib hia hib hle hall (hxa_eq ▸ hxas) (hxb_eq ▸ hxbs)
    · have hall : ∀ m (hm : m < (pts e).length), ib ≤ m → m ≤ ia →
          ptOf (vOf e ((pts e)[m]'hm) (hstep_mem e m hm)) ∈ S := fun m hm hm1 hm2 ↦ by
        rw [hvOf_pt (ht := hstep_mem e m hm)]
        have h1 : b ≤ (pts e)[m]'hm := hget_b ▸ hget_le hib hm hm1
        have h2 : (pts e)[m]'hm ≤ a := hget_a ▸ hget_le hm hia hm2
        exact hS _ ((min_le_right a b).trans h1) (h2.trans (le_max_left a b))
      exact (hchain ib ia hib hia hge hall (hxb_eq ▸ hxbs) (hxa_eq ▸ hxas)).symm

/-- Compact data structure describing the split point of a shortest walk between the centers of two
intersecting geodesic disks `D₁, D₂` in `W.graph`. -/
private inductive DiskWalkSplit (W : WellBehavedShortestPathSystem M P)
    (D₁ D₂ : GeodesicDisk M) (c₁ c₂ : W.V) (p : W.graph.Walk c₁ c₂)
  | atVertex (v : W.V) (hv : v ∈ p.support)
      (hvi : v.1 ∈ D₁.carrier) (hvj : v.1 ∈ D₂.carrier)
      (htake : ∀ w ∈ (p.takeUntil v hv).support, w.1 ∈ D₁.carrier)
      (hdrop : ∀ w ∈ (p.dropUntil v hv).support, w.1 ∈ D₂.carrier)
  | onEdge (e : CanonEdge W) (t : I) (ht0 : (0 : I) < t) (ht1 : t < 1)
      (hti : W.edgePath e.2.2 t ∈ D₁.carrier) (htj : W.edgePath e.2.2 t ∈ D₂.carrier)
      (u v : W.V) (hu : u ∈ p.support) (hv : v ∈ p.support)
      (hdir : (e.1.1 = u ∧ e.1.2 = v ∧
          (∀ s : I, s ≤ t → W.edgePath e.2.2 s ∈ D₁.carrier) ∧
          (∀ s : I, t ≤ s → W.edgePath e.2.2 s ∈ D₂.carrier)) ∨
        (e.1.1 = v ∧ e.1.2 = u ∧
          (∀ s : I, t ≤ s → W.edgePath e.2.2 s ∈ D₁.carrier) ∧
          (∀ s : I, s ≤ t → W.edgePath e.2.2 s ∈ D₂.carrier)))
      (htake : ∀ w ∈ (p.takeUntil u hu).support, w.1 ∈ D₁.carrier)
      (hdrop : ∀ w ∈ (p.dropUntil v hv).support, w.1 ∈ D₂.carrier)

/-- Helper: extract a `DiskWalkSplit` along `optPath W c₁ c₂` for any pair of intersecting disks. -/
private lemma exists_diskWalkSplit (W : WellBehavedShortestPathSystem M P)
    {D₁ D₂ : GeodesicDisk M} (hinter : (D₁.carrier ∩ D₂.carrier).Nonempty)
    (hc₁ : D₁.center ∈ P) (hc₂ : D₂.center ∈ P) :
    Nonempty (DiskWalkSplit W D₁ D₂ ⟨D₁.center, W.subset_V hc₁⟩ ⟨D₂.center, W.subset_V hc₂⟩
      (optPath W ⟨D₁.center, hc₁⟩ ⟨D₂.center, hc₂⟩).1) := by
  classical
  let cV₁ : W.V := ⟨D₁.center, W.subset_V hc₁⟩
  let cV₂ : W.V := ⟨D₂.center, W.subset_V hc₂⟩
  let p : W.graph.Walk cV₁ cV₂ := (optPath W ⟨D₁.center, hc₁⟩ ⟨D₂.center, hc₂⟩).1
  have hp_opt := optPath_isOptimal W ⟨D₁.center, hc₁⟩ ⟨D₂.center, hc₂⟩
  have hp_len : M.walkMetricLength p = M.dist D₁.center D₂.center := hp_opt.1
  have hp_path : p.IsPath := (optPath W ⟨D₁.center, hc₁⟩ ⟨D₂.center, hc₂⟩).2
  have hdist_le : M.dist D₁.center D₂.center ≤ D₁.radius + D₂.radius :=
    GeodesicDisk.dist_centers_le_of_inter_nonempty hinter
  have hcanon : ∀ {u v : W.V} (h : W.graph.Adj u v),
      ∃ e : CanonEdge W, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u) := fun {u v} h ↦ by
    have hne : (Fintype.equivFin W.V u).1 ≠ (Fintype.equivFin W.V v).1 :=
      fun heq ↦ h.ne ((Fintype.equivFin W.V).injective (Fin.ext heq))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨⟨(u, v), hlt, h⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(v, u), hgt, h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hpref_add : ∀ {x : W.V} (hx : x ∈ p.support),
      M.dist D₁.center x.1 + M.dist x.1 D₂.center = M.dist D₁.center D₂.center := fun {x} hx ↦ by
    have hspec := SimpleGraph.Walk.take_spec p hx
    have h1 := M.walkMetricLength_eq_of_append_eq (p.takeUntil x hx) (p.dropUntil x hx)
      (hspec.symm ▸ hp_len)
    have h2 := congrArg M.walkMetricLength hspec
    rw [M.walkMetricLength_append, h1.1, h1.2, hp_len] at h2
    exact h2
  by_cases hall_in : M.dist D₁.center D₂.center ≤ D₁.radius
  · refine ⟨DiskWalkSplit.atVertex cV₂ p.end_mem_support ?_ D₂.center_mem_carrier ?_ ?_⟩
    · rw [GeodesicDisk.mem_carrier_iff, M.dist_comm]; exact hall_in
    · intro w hw
      have hwp : w ∈ p.support := p.support_takeUntil_subset_support _ hw
      rw [GeodesicDisk.mem_carrier_iff, M.dist_comm]
      linarith [hpref_add hwp, M.dist_nonneg w.1 D₂.center]
    · intro w hw
      have hdrop : p.dropUntil cV₂ p.end_mem_support = SimpleGraph.Walk.nil := by
        have hsub : (p.dropUntil cV₂ p.end_mem_support).IsPath :=
          hp_path.dropUntil p.end_mem_support
        cases hd : p.dropUntil cV₂ p.end_mem_support with
        | nil => rfl
        | @cons a b c h q =>
          rw [hd] at hsub
          have h1 := hsub.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at h1
          exact (h1.1 q.end_mem_support).elim
      rw [hdrop, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw; exact D₂.center_mem_carrier
  · push Not at hall_in
    -- Find the first edge `(u, v)` along `p` that leaves `D₁.carrier`.
    have hfirst : ∀ {a b : W.V} (q : W.graph.Walk a b), b = cV₂ →
        M.walkMetricLength q = M.dist a.1 b.1 →
        M.dist D₁.center a.1 + M.dist a.1 b.1 = M.dist D₁.center D₂.center →
        a.1 ∈ D₁.carrier →
        ∃ (u v : W.V) (huv : W.graph.Adj u v) (q₁ : W.graph.Walk a u) (q₂ : W.graph.Walk v b),
          q = q₁.append (SimpleGraph.Walk.cons huv q₂) ∧
          (∀ w ∈ q₁.support, w.1 ∈ D₁.carrier) ∧
          v.1 ∉ D₁.carrier := by
      intro a b q
      induction q with
      | nil =>
        intro hb _ _ ha; subst hb
        rw [GeodesicDisk.mem_carrier_iff, M.dist_comm] at ha; linarith
      | @cons a b c hadj q ih =>
        intro hc hqlen hadd ha
        by_cases hb : b.1 ∈ D₁.carrier
        · have hsplit := M.walkMetricLength_eq_of_append_eq
            (SimpleGraph.Walk.cons hadj .nil) q (by simpa using hqlen)
          have hqlen' : M.walkMetricLength q = M.dist b.1 c.1 := hsplit.2
          have hab_add : M.dist a.1 b.1 + M.dist b.1 c.1 = M.dist a.1 c.1 := by
            rw [M.walkMetricLength_cons, hqlen'] at hqlen; exact hqlen
          have hadd_b : M.dist D₁.center b.1 + M.dist b.1 c.1 = M.dist D₁.center D₂.center := by
            have h1 := M.dist_triangle D₁.center a.1 b.1
            have h2 := M.dist_triangle D₁.center b.1 c.1
            subst hc; linarith
          obtain ⟨u, v, huv, q₁, q₂, hqeq, hq1_in, hv_out⟩ := ih hc hqlen' hadd_b hb
          refine ⟨u, v, huv, SimpleGraph.Walk.cons hadj q₁, q₂, by simp [hqeq], ?_, hv_out⟩
          intro w hw
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          exact hw.elim (fun h ↦ h ▸ ha) (hq1_in w)
        · exact ⟨a, b, hadj, SimpleGraph.Walk.nil, q, rfl,
            fun w hw ↦ by
              rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ ha,
            hb⟩
    obtain ⟨u, v, huv, q₁, q₂, hp_eq, hq1_in, hv_out⟩ :=
      hfirst p rfl hp_len (by simp [cV₁, cV₂, M.dist_self]) D₁.center_mem_carrier
    have hu_p : u ∈ p.support := by
      rw [hp_eq, mem_support_append_iff]; exact Or.inl q₁.end_mem_support
    have hv_p : v ∈ p.support := by
      rw [hp_eq, mem_support_append_iff]
      exact Or.inr (List.mem_cons_of_mem _ q₂.start_mem_support)
    have hlen_split1 := M.walkMetricLength_eq_of_append_eq q₁ (SimpleGraph.Walk.cons huv q₂)
      (hp_eq ▸ hp_len)
    have hlen_split2 := M.walkMetricLength_eq_of_append_eq (SimpleGraph.Walk.cons huv .nil) q₂
      (by simpa using hlen_split1.2)
    have huv_add : M.dist D₁.center u.1 + M.dist u.1 v.1 + M.dist v.1 D₂.center =
        M.dist D₁.center D₂.center := by
      have h1 := congrArg M.walkMetricLength hp_eq
      rw [hp_len, M.walkMetricLength_append, M.walkMetricLength_cons,
        hlen_split1.1, hlen_split2.2] at h1
      linarith
    have htake_u : p.takeUntil u hu_p = q₁ := by
      have hopt1 := isOptimalShortestPath_takeUntil hp_opt hu_p
      have hspec1 : SimpleGraph.Walk.nil.append (q₁.append (SimpleGraph.Walk.cons huv q₂)) = p :=
        hp_eq.symm
      have hpath1 :
          (SimpleGraph.Walk.nil.append (q₁.append (SimpleGraph.Walk.cons huv q₂))).IsPath :=
        hspec1.symm ▸ hp_path
      have hopt_q1 := isOptimalShortestPath_subpath hpath1 (by
        convert hp_opt using 1; exact Subtype.ext hspec1)
      exact congrArg Subtype.val (hopt1.unique hopt_q1)
    have hdrop_v : p.dropUntil v hv_p = q₂ := by
      have hopt2 := isOptimalShortestPath_dropUntil hp_opt hv_p
      have hspec2 : (q₁.append (SimpleGraph.Walk.cons huv .nil)).append
          (q₂.append SimpleGraph.Walk.nil) = p := by
        rw [SimpleGraph.Walk.append_nil, ← SimpleGraph.Walk.append_assoc]
        simpa using hp_eq.symm
      have hpath2 : ((q₁.append (SimpleGraph.Walk.cons huv .nil)).append
          (q₂.append SimpleGraph.Walk.nil)).IsPath := hspec2.symm ▸ hp_path
      have hopt_q2 := isOptimalShortestPath_subpath hpath2 (by
        convert hp_opt using 1; exact Subtype.ext hspec2)
      exact congrArg Subtype.val (hopt2.unique hopt_q2)
    have hq2_in : ∀ w ∈ q₂.support, w.1 ∈ D₂.carrier := fun w hw ↦ by
      have hv_gt : D₁.radius < M.dist D₁.center v.1 := by
        by_contra hle; push Not at hle
        exact hv_out (GeodesicDisk.mem_carrier_iff.mpr (by rwa [M.dist_comm]))
      have hspec2 := SimpleGraph.Walk.take_spec q₂ hw
      have hlen2 := M.walkMetricLength_eq_of_append_eq (q₂.takeUntil w hw) (q₂.dropUntil w hw)
        (hspec2.symm ▸ hlen_split2.2)
      have hadd2 := congrArg M.walkMetricLength hspec2
      rw [M.walkMetricLength_append, hlen2.1, hlen2.2, hlen_split2.2] at hadd2
      have hvj_lt : M.dist v.1 D₂.center < D₂.radius := by
        have htri := M.dist_triangle D₁.center u.1 v.1; linarith
      rw [GeodesicDisk.mem_carrier_iff]
      linarith [M.dist_nonneg v.1 w.1]
    obtain ⟨e, he_dir⟩ := hcanon huv
    have hv_gt : D₁.radius < M.dist D₁.center v.1 := by
      by_contra hle; push Not at hle
      exact hv_out (GeodesicDisk.mem_carrier_iff.mpr (by rwa [M.dist_comm]))
    by_cases hu_in_j : u.1 ∈ D₂.carrier
    · refine ⟨DiskWalkSplit.atVertex u hu_p (hq1_in u q₁.end_mem_support) hu_in_j ?_ ?_⟩
      · rw [htake_u]; exact hq1_in
      · intro w hw
        have hdrop_u : p.dropUntil u hu_p = SimpleGraph.Walk.cons huv q₂ := by
          have h1 := SimpleGraph.Walk.take_spec p hu_p
          rw [htake_u] at h1
          have hcancel : ∀ {a b c : W.V} (r : W.graph.Walk a b) (w₁ w₂ : W.graph.Walk b c),
              r.append w₁ = r.append w₂ → w₁ = w₂ := by
            intro a b c r
            induction r with
            | nil => intro _ _ h; exact h
            | cons _ _ ih =>
              intro w₁ w₂ h
              simp only [SimpleGraph.Walk.cons_append] at h
              exact ih _ _ (by injection h)
          exact hcancel q₁ _ _ (h1.trans hp_eq)
        rw [hdrop_u, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        exact hw.elim (fun h ↦ h ▸ hu_in_j) (hq2_in w)
    · have hu_lt : M.dist D₁.center u.1 < D₁.radius := by
        have huj_gt : D₂.radius < M.dist u.1 D₂.center := by
          by_contra hle; push Not at hle
          exact hu_in_j (GeodesicDisk.mem_carrier_iff.mpr hle)
        have htri := M.dist_triangle u.1 v.1 D₂.center
        linarith
      let γ : _root_.Path e.1.1.1 e.1.2.1 := W.edgePath e.2.2
      have hγ_short : M.IsShortestPath γ := W.edgePath_isShortest e.2.2
      let f : I → ℝ := fun s ↦ M.dist D₁.center (γ s)
      have hf_cont : Continuous f :=
        M.continuous_dist.comp (continuous_const.prodMk γ.continuous)
      rcases he_dir with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · have hf0 : f 0 = M.dist D₁.center u.1 := by simp [f, γ, he1]
        have hf1 : f 1 = M.dist D₁.center v.1 := by simp [f, γ, he2]
        have hsub : Icc (f 0) (f 1) ⊆ f '' Set.univ :=
          isPreconnected_univ.intermediate_value (Set.mem_univ 0) (Set.mem_univ 1)
            hf_cont.continuousOn
        have hr_mem : D₁.radius ∈ f '' Set.univ :=
          hsub ⟨by rw [hf0]; exact hu_lt.le, by rw [hf1]; exact hv_gt.le⟩
        obtain ⟨t, -, ht⟩ := hr_mem
        have ht0 : (0 : I) < t := lt_of_le_of_ne t.2.1 fun h0 ↦ by
          have := congrArg f h0.symm; rw [ht, hf0] at this; linarith
        have ht1 : t < (1 : I) := lt_of_le_of_ne t.2.2 fun h1 ↦ by
          have := congrArg f h1; rw [ht, hf1] at this; linarith
        have hadd_e : ∀ s : I,
            M.dist u.1 (γ s) + M.dist (γ s) v.1 = M.dist u.1 v.1 := fun s ↦ by
          have h1 := hγ_short.dist_add_dist_eq M s
          have h1a : M.dist e.1.1.1 (γ s) = M.dist u.1 (γ s) :=
            congrArg (fun x : W.V ↦ M.dist x.1 (γ s)) he1
          have h1b : M.dist (γ s) e.1.2.1 = M.dist (γ s) v.1 :=
            congrArg (fun x : W.V ↦ M.dist (γ s) x.1) he2
          have h1c : M.dist e.1.1.1 e.1.2.1 = M.dist u.1 v.1 := by rw [he1, he2]
          linarith
        have hadd_γ : ∀ s : I,
            M.dist D₁.center (γ s) = M.dist D₁.center u.1 + M.dist u.1 (γ s) ∧
            M.dist (γ s) D₂.center = M.dist (γ s) v.1 + M.dist v.1 D₂.center := fun s ↦ by
          have h1 := hadd_e s
          have h2 := M.dist_triangle D₁.center u.1 (γ s)
          have h3 := M.dist_triangle (γ s) v.1 D₂.center
          have h4 := M.dist_triangle D₁.center (γ s) D₂.center
          exact ⟨by linarith, by linarith⟩
        have ht_in_i : γ t ∈ D₁.carrier := by
          rw [GeodesicDisk.mem_carrier_iff, M.dist_comm]; exact ht.le
        have ht_in_j : γ t ∈ D₂.carrier := by
          rw [GeodesicDisk.mem_carrier_iff]
          have h1 := hadd_γ t; have h2 := hadd_e t
          have ht' : M.dist D₁.center (γ t) = D₁.radius := ht
          linarith
        refine ⟨DiskWalkSplit.onEdge e t ht0 ht1 ht_in_i ht_in_j u v hu_p hv_p
          (Or.inl ⟨he1, he2, ?_, ?_⟩) (htake_u ▸ hq1_in) (hdrop_v ▸ hq2_in)⟩
        · intro s hst
          rw [GeodesicDisk.mem_carrier_iff, M.dist_comm]
          have h1 := hadd_γ s; have h2 := hadd_γ t
          have hmono := hγ_short.2 0 s t s.2.1 hst
          have h0s : M.dist (γ 0) (γ s) = M.dist u.1 (γ s) :=
            (congrArg (fun x ↦ M.dist x (γ s)) γ.source).trans
              (congrArg (fun x : W.V ↦ M.dist x.1 (γ s)) he1)
          have h0t : M.dist (γ 0) (γ t) = M.dist u.1 (γ t) :=
            (congrArg (fun x ↦ M.dist x (γ t)) γ.source).trans
              (congrArg (fun x : W.V ↦ M.dist x.1 (γ t)) he1)
          have ht' : M.dist D₁.center (γ t) = D₁.radius := ht
          linarith [M.dist_nonneg (γ s) (γ t)]
        · intro s hts
          rw [GeodesicDisk.mem_carrier_iff]
          have h1 := hadd_γ s; have h2 := hadd_γ t
          have hmono := hγ_short.2 t s 1 hts s.2.2
          have hs1 : M.dist (γ s) (γ 1) = M.dist (γ s) v.1 :=
            (congrArg (fun x ↦ M.dist (γ s) x) γ.target).trans
              (congrArg (fun x : W.V ↦ M.dist (γ s) x.1) he2)
          have ht1' : M.dist (γ t) (γ 1) = M.dist (γ t) v.1 :=
            (congrArg (fun x ↦ M.dist (γ t) x) γ.target).trans
              (congrArg (fun x : W.V ↦ M.dist (γ t) x.1) he2)
          have htj : M.dist (γ t) D₂.center ≤ D₂.radius := GeodesicDisk.mem_carrier_iff.mp ht_in_j
          linarith [M.dist_nonneg (γ t) (γ s)]
      · have hf0 : f 0 = M.dist D₁.center v.1 := by simp [f, γ, he1]
        have hf1 : f 1 = M.dist D₁.center u.1 := by simp [f, γ, he2]
        have hsub : Icc (f 1) (f 0) ⊆ f '' Set.univ :=
          isPreconnected_univ.intermediate_value (Set.mem_univ 1) (Set.mem_univ 0)
            hf_cont.continuousOn
        have hr_mem : D₁.radius ∈ f '' Set.univ :=
          hsub ⟨by rw [hf1]; exact hu_lt.le, by rw [hf0]; exact hv_gt.le⟩
        obtain ⟨t, -, ht⟩ := hr_mem
        have ht0 : (0 : I) < t := lt_of_le_of_ne t.2.1 fun h0 ↦ by
          have := congrArg f h0.symm; rw [ht, hf0] at this; linarith
        have ht1 : t < (1 : I) := lt_of_le_of_ne t.2.2 fun h1 ↦ by
          have := congrArg f h1; rw [ht, hf1] at this; linarith
        have hadd_e : ∀ s : I,
            M.dist v.1 (γ s) + M.dist (γ s) u.1 = M.dist u.1 v.1 := fun s ↦ by
          have h1 := hγ_short.dist_add_dist_eq M s
          have h1a : M.dist e.1.1.1 (γ s) = M.dist v.1 (γ s) :=
            congrArg (fun x : W.V ↦ M.dist x.1 (γ s)) he1
          have h1b : M.dist (γ s) e.1.2.1 = M.dist (γ s) u.1 :=
            congrArg (fun x : W.V ↦ M.dist (γ s) x.1) he2
          have h1c : M.dist e.1.1.1 e.1.2.1 = M.dist u.1 v.1 := by
            rw [he1, he2, M.dist_comm]
          linarith
        have hadd_γ : ∀ s : I,
            M.dist D₁.center (γ s) = M.dist D₁.center u.1 + M.dist (γ s) u.1 ∧
            M.dist (γ s) D₂.center = M.dist v.1 (γ s) + M.dist v.1 D₂.center := fun s ↦ by
          have h1 := hadd_e s
          have h2 := M.dist_triangle D₁.center u.1 (γ s)
          rw [M.dist_comm u.1 (γ s)] at h2
          have h3 := M.dist_triangle (γ s) v.1 D₂.center
          rw [M.dist_comm (γ s) v.1] at h3
          have h4 := M.dist_triangle D₁.center (γ s) D₂.center
          exact ⟨by linarith, by linarith⟩
        have ht_in_i : γ t ∈ D₁.carrier := by
          rw [GeodesicDisk.mem_carrier_iff, M.dist_comm]; exact ht.le
        have ht_in_j : γ t ∈ D₂.carrier := by
          rw [GeodesicDisk.mem_carrier_iff]
          have h1 := hadd_γ t; have h2 := hadd_e t
          have ht' : M.dist D₁.center (γ t) = D₁.radius := ht
          linarith
        refine ⟨DiskWalkSplit.onEdge e t ht0 ht1 ht_in_i ht_in_j u v hu_p hv_p
          (Or.inr ⟨he1, he2, ?_, ?_⟩) (htake_u ▸ hq1_in) (hdrop_v ▸ hq2_in)⟩
        · intro s hts
          rw [GeodesicDisk.mem_carrier_iff, M.dist_comm]
          have h1 := hadd_γ s; have h2 := hadd_γ t
          have hmono := hγ_short.2 t s 1 hts s.2.2
          have hs1 : M.dist (γ s) (γ 1) = M.dist (γ s) u.1 :=
            (congrArg (fun x ↦ M.dist (γ s) x) γ.target).trans
              (congrArg (fun x : W.V ↦ M.dist (γ s) x.1) he2)
          have ht1' : M.dist (γ t) (γ 1) = M.dist (γ t) u.1 :=
            (congrArg (fun x ↦ M.dist (γ t) x) γ.target).trans
              (congrArg (fun x : W.V ↦ M.dist (γ t) x.1) he2)
          have ht' : M.dist D₁.center (γ t) = D₁.radius := ht
          linarith [M.dist_nonneg (γ t) (γ s)]
        · intro s hst
          rw [GeodesicDisk.mem_carrier_iff]
          have h1 := hadd_γ s; have h2 := hadd_γ t
          have hmono := hγ_short.2 0 s t s.2.1 hst
          have h0s : M.dist (γ 0) (γ s) = M.dist v.1 (γ s) :=
            (congrArg (fun x ↦ M.dist x (γ s)) γ.source).trans
              (congrArg (fun x : W.V ↦ M.dist x.1 (γ s)) he1)
          have h0t : M.dist (γ 0) (γ t) = M.dist v.1 (γ t) :=
            (congrArg (fun x ↦ M.dist x (γ t)) γ.source).trans
              (congrArg (fun x : W.V ↦ M.dist x.1 (γ t)) he1)
          have htj : M.dist (γ t) D₂.center ≤ D₂.radius := GeodesicDisk.mem_carrier_iff.mp ht_in_j
          linarith [M.dist_nonneg (γ s) (γ t)]

/-- **Planar region intersection representation for geodesic disks**: for any finite family of
geodesic disks `D : ι → GeodesicDisk M` in a well-behaved shortest-path metric `M`, the
intersection graph `diskIntersectionGraph D` admits a region intersection representation over a
finite topologically planar host graph `G₀`. -/
theorem exists_planar_region_representation {ι : Type*} [Finite ι]
    {F : Set Plane} {M : ShortestPathMetric F} (hM : IsWellBehavedMetric M)
    (D : ι → GeodesicDisk M) :
    ∃ (V₀ : Type) (_ : Fintype V₀) (_ : DecidableEq V₀) (G₀ : SimpleGraph V₀)
      (R : ι → Finset V₀),
      G₀.IsTopologicallyPlanar ∧ IsRegionIntersectionGraph (diskIntersectionGraph D) G₀ R := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let P : Finset F := Finset.univ.image fun i : ι ↦ (D i).center
  obtain ⟨W⟩ := hM P
  let cV : ι → W.V := fun i ↦
    ⟨(D i).center, W.subset_V (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  let cP : ι → P := fun i ↦ ⟨(D i).center, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hcanon : ∀ {u v : W.V} (h : W.graph.Adj u v),
      ∃ e : CanonEdge W, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u) := fun {u v} h ↦ by
    have hne : (Fintype.equivFin W.V u).1 ≠ (Fintype.equivFin W.V v).1 :=
      fun heq ↦ h.ne ((Fintype.equivFin W.V).injective (Fin.ext heq))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨⟨(u, v), hlt, h⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(v, u), hgt, h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  let splitData : ∀ (i j : ι), (diskIntersectionGraph D).Adj i j →
      DiskWalkSplit W (D i) (D j) (cV i) (cV j) (optPath W (cP i) (cP j)).1 := fun i j h ↦
    Classical.choice (exists_diskWalkSplit W (diskIntersectionGraph_adj.mp h).2 (cP i).2 (cP j).2)
  let splitParam : ι → ι → Option (CanonEdge W × I) := fun i j ↦
    if h : (diskIntersectionGraph D).Adj i j then
      match splitData i j h with
      | .atVertex .. => none
      | .onEdge e t .. => some (e, t)
    else none
  let T : CanonEdge W → Finset I := fun e ↦
    (Finset.univ.product Finset.univ).biUnion fun p : ι × ι ↦
      match splitParam p.1 p.2 with
      | some (e', t) => if e' = e then {t} else ∅
      | none => ∅
  have hT : ∀ e t, t ∈ T e → (0 : I) < t ∧ t < 1 := by
    intro e t ht
    obtain ⟨⟨i, j⟩, -, hmem⟩ := Finset.mem_biUnion.mp ht
    dsimp only [splitParam] at hmem
    by_cases hadj : (diskIntersectionGraph D).Adj i j
    · simp only [hadj, ↓reduceDIte] at hmem
      cases hsd : splitData i j hadj with
      | atVertex => rw [hsd] at hmem; simp at hmem
      | onEdge e' t' ht0 ht1 =>
        rw [hsd] at hmem
        by_cases heq : e' = e
        · simp only [heq, ↓reduceIte, Finset.mem_singleton] at hmem
          subst hmem; exact ⟨ht0, ht1⟩
        · simp only [heq, ↓reduceIte, Finset.notMem_empty] at hmem
    · simp only [hadj, ↓reduceDIte, Finset.notMem_empty] at hmem
  obtain ⟨Vsub, hFin, hDec, Gsub, ptOf, origV, subV, hPlan, hpt_orig, hpt_sub, hwalk_edge⟩ :=
    exists_planar_subdivision W T hT
  have hlift_walk : ∀ (k : ι) {a b : W.V} (q : W.graph.Walk a b),
      (∀ w ∈ q.support, w.1 ∈ (D k).carrier) →
      (∀ (u v : W.V) (huv : W.graph.Adj u v), s(u, v) ∈ q.edges →
        M.dist (D k).center u.1 + M.dist u.1 v.1 = M.dist (D k).center v.1 ∨
        M.dist (D k).center v.1 + M.dist v.1 u.1 = M.dist (D k).center u.1) →
      ∀ (ha : ptOf (origV a) ∈ (D k).carrier) (hb : ptOf (origV b) ∈ (D k).carrier),
      (Gsub.induce {x : Vsub | ptOf x ∈ (D k).carrier}).Reachable ⟨origV a, ha⟩ ⟨origV b, hb⟩ := by
    intro k a b q
    induction q with
    | nil => intro _ _ ha hb; exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj q ih =>
      intro hsupp hmono ha hc
      have haD : a.1 ∈ (D k).carrier := hsupp a (List.mem_cons_self ..)
      have hbD : b.1 ∈ (D k).carrier := hsupp b (List.mem_cons_of_mem _ q.start_mem_support)
      have hb' : ptOf (origV b) ∈ (D k).carrier := by rwa [hpt_orig]
      have hrest := ih (fun w hw ↦ hsupp w (List.mem_cons_of_mem _ hw))
        (fun u v huv he ↦ hmono u v huv (List.mem_cons_of_mem _ he)) hb' hc
      obtain ⟨e, he_dir⟩ := hcanon hadj
      have hedge_in : ∀ t : I, (W.edgePath e.2.2 t) ∈ (D k).carrier := fun t ↦ by
        have hshort := (W.edgePath_isShortest e.2.2).dist_add_dist_eq M t
        have hstep := hmono a b hadj (by simp)
        rw [GeodesicDisk.mem_carrier_iff, M.dist_comm] at haD hbD ⊢
        rcases he_dir with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · have h1a : M.dist e.1.1.1 (W.edgePath e.2.2 t) = M.dist a.1 (W.edgePath e.2.2 t) :=
            congrArg (fun x : W.V ↦ M.dist x.1 (W.edgePath e.2.2 t)) he1
          have h1b : M.dist (W.edgePath e.2.2 t) e.1.2.1 = M.dist (W.edgePath e.2.2 t) b.1 :=
            congrArg (fun x : W.V ↦ M.dist (W.edgePath e.2.2 t) x.1) he2
          have h1c : M.dist e.1.1.1 e.1.2.1 = M.dist a.1 b.1 := by rw [he1, he2]
          rcases hstep with h1 | h2
          · have := M.dist_triangle (D k).center a.1 (W.edgePath e.2.2 t)
            linarith [M.dist_nonneg (W.edgePath e.2.2 t) b.1]
          · have := M.dist_triangle (D k).center b.1 (W.edgePath e.2.2 t)
            rw [M.dist_comm b.1 a.1] at h2
            rw [M.dist_comm b.1 (W.edgePath e.2.2 t)] at this
            linarith [M.dist_nonneg a.1 (W.edgePath e.2.2 t)]
        · have h1a : M.dist e.1.1.1 (W.edgePath e.2.2 t) = M.dist b.1 (W.edgePath e.2.2 t) :=
            congrArg (fun x : W.V ↦ M.dist x.1 (W.edgePath e.2.2 t)) he1
          have h1b : M.dist (W.edgePath e.2.2 t) e.1.2.1 = M.dist (W.edgePath e.2.2 t) a.1 :=
            congrArg (fun x : W.V ↦ M.dist (W.edgePath e.2.2 t) x.1) he2
          have h1c : M.dist e.1.1.1 e.1.2.1 = M.dist a.1 b.1 := by
            rw [he1, he2, M.dist_comm]
          rcases hstep with h1 | h2
          · have := M.dist_triangle (D k).center a.1 (W.edgePath e.2.2 t)
            rw [M.dist_comm a.1 (W.edgePath e.2.2 t)] at this
            linarith [M.dist_nonneg b.1 (W.edgePath e.2.2 t)]
          · have := M.dist_triangle (D k).center b.1 (W.edgePath e.2.2 t)
            rw [M.dist_comm b.1 a.1] at h2
            linarith [M.dist_nonneg (W.edgePath e.2.2 t) a.1]
      obtain ⟨x0, x1, hx0s, hx1s, h0a, _, _, _, h1b, _, hr⟩ :=
        hwalk_edge e 0 1 (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))
          (D k).carrier (fun t _ _ ↦ hedge_in t)
      have hx0 : x0 = origV e.1.1 := h0a rfl
      have hx1 : x1 = origV e.1.2 := h1b rfl
      have hstep_ab : (Gsub.induce {x : Vsub | ptOf x ∈ (D k).carrier}).Reachable
          ⟨origV a, ha⟩ ⟨origV b, hb'⟩ := by
        rcases he_dir with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · have hx0' : (⟨x0, hx0s⟩ : {x : Vsub | ptOf x ∈ (D k).carrier}) = ⟨origV a, ha⟩ :=
            Subtype.ext (hx0.trans (congrArg origV he1))
          have hx1' : (⟨x1, hx1s⟩ : {x : Vsub | ptOf x ∈ (D k).carrier}) = ⟨origV b, hb'⟩ :=
            Subtype.ext (hx1.trans (congrArg origV he2))
          rw [← hx0', ← hx1']; exact hr
        · have hx0' : (⟨x0, hx0s⟩ : {x : Vsub | ptOf x ∈ (D k).carrier}) = ⟨origV b, hb'⟩ :=
            Subtype.ext (hx0.trans (congrArg origV he1))
          have hx1' : (⟨x1, hx1s⟩ : {x : Vsub | ptOf x ∈ (D k).carrier}) = ⟨origV a, ha⟩ :=
            Subtype.ext (hx1.trans (congrArg origV he2))
          rw [← hx0', ← hx1']; exact hr.symm
      exact hstep_ab.trans hrest
  let S : ι → Finset Vsub := fun i ↦ Finset.univ.filter fun x ↦ ptOf x ∈ (D i).carrier
  let R : ι → Finset Vsub := fun i ↦ compIn Gsub (S i) (origV (cV i))
  have hc_mem_S : ∀ i : ι, origV (cV i) ∈ S i := fun i ↦ by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hpt_orig]; exact (D i).center_mem_carrier⟩
  refine ⟨Vsub, hFin, hDec, Gsub, R, hPlan, ?_, ?_, ?_⟩
  · exact fun i ↦ ⟨origV (cV i), self_mem_compIn (hc_mem_S i)⟩
  · exact fun i ↦ connected_induce_compIn (hc_mem_S i)
  · intro i j
    rw [diskIntersectionGraph_adj]
    constructor
    · intro hadj
      have hadj' : (diskIntersectionGraph D).Adj i j := diskIntersectionGraph_adj.mpr hadj
      refine ⟨hadj.1, ?_⟩
      have hmono_of_short : ∀ {a b : W.V} (q : W.graph.Walk a b) (k : ι),
          M.walkMetricLength q = M.dist a.1 b.1 →
          (a = cV k ∨ b = cV k) →
          ∀ (u v : W.V) (_ : W.graph.Adj u v), s(u, v) ∈ q.edges →
            M.dist (D k).center u.1 + M.dist u.1 v.1 = M.dist (D k).center v.1 ∨
            M.dist (D k).center v.1 + M.dist v.1 u.1 = M.dist (D k).center u.1 := by
        intro a b q k hqlen hend u v _ he
        have hgen : ∀ {x y : W.V} (w : W.graph.Walk x y),
            M.walkMetricLength w = M.dist x.1 y.1 →
            M.dist (D k).center x.1 + M.dist x.1 y.1 = M.dist (D k).center y.1 →
            s(u, v) ∈ w.edges →
            M.dist (D k).center u.1 + M.dist u.1 v.1 = M.dist (D k).center v.1 ∨
            M.dist (D k).center v.1 + M.dist v.1 u.1 = M.dist (D k).center u.1 := by
          intro x y w
          induction w with
          | nil => intro _ _ h; simp at h
          | @cons x y z hxy w ih =>
            intro hwlen hadd hmem
            have hsp := M.walkMetricLength_eq_of_append_eq (SimpleGraph.Walk.cons hxy .nil) w
              (by simpa using hwlen)
            have hxy_add : M.dist (D k).center x.1 + M.dist x.1 y.1 = M.dist (D k).center y.1 := by
              rw [M.walkMetricLength_cons, hsp.2] at hwlen
              have h1 := M.dist_triangle (D k).center x.1 y.1
              have h2 := M.dist_triangle (D k).center y.1 z.1
              linarith
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with heq | hmem'
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl hxy_add
              · exact Or.inr hxy_add
            · exact ih hsp.2 (by rw [M.walkMetricLength_cons, hsp.2] at hwlen; linarith) hmem'
        rcases hend with rfl | rfl
        · exact hgen q hqlen (by simp [cV, M.dist_self]) he
        · have hrev_mem : s(u, v) ∈ q.reverse.edges := by
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact he
          exact hgen q.reverse (by rw [M.walkMetricLength_reverse, hqlen, M.dist_comm])
            (by simp [cV, M.dist_self]) hrev_mem
      have hreach_mem_R : ∀ (k : ι) (x : Vsub) (hx : ptOf x ∈ (D k).carrier),
          (Gsub.induce {z : Vsub | ptOf z ∈ (D k).carrier}).Reachable
            ⟨origV (cV k), by rw [Set.mem_ofPred_eq, hpt_orig]; exact (D k).center_mem_carrier⟩
            ⟨x, hx⟩ →
          x ∈ R k := by
        intro k x hx ⟨w⟩
        have hxS : x ∈ S k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        refine mem_compIn_iff.mpr ⟨hc_mem_S k, hxS, ?_⟩
        let f : Gsub.induce {z : Vsub | ptOf z ∈ (D k).carrier} →g Gsub.induce (S k : Set Vsub) :=
          { toFun := fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
            map_rel' := fun h ↦ h }
        exact ⟨w.map f⟩
      let p := (optPath W (cP i) (cP j)).1
      have hp_len : M.walkMetricLength p = M.dist (D i).center (D j).center :=
        optPath_length W (cP i) (cP j)
      cases hsd : splitData i j hadj' with
      | atVertex v hv hv_i hv_j htake_i hdrop_j =>
        have hlen_u := (M.walkMetricLength_eq_of_append_eq (p.takeUntil v hv) (p.dropUntil v hv)
          ((SimpleGraph.Walk.take_spec p hv).symm ▸ hp_len)).1
        have hlen_v := (M.walkMetricLength_eq_of_append_eq (p.takeUntil v hv) (p.dropUntil v hv)
          ((SimpleGraph.Walk.take_spec p hv).symm ▸ hp_len)).2
        have hr_vi : (Gsub.induce {z | ptOf z ∈ (D i).carrier}).Reachable
            ⟨origV (cV i), by rw [Set.mem_ofPred_eq, hpt_orig]; exact (D i).center_mem_carrier⟩
            ⟨origV v, by rw [Set.mem_ofPred_eq, hpt_orig]; exact hv_i⟩ :=
          hlift_walk i (p.takeUntil v hv) htake_i (hmono_of_short _ i hlen_u (Or.inl rfl)) _ _
        have hr_vj : (Gsub.induce {z | ptOf z ∈ (D j).carrier}).Reachable
            ⟨origV (cV j), by rw [Set.mem_ofPred_eq, hpt_orig]; exact (D j).center_mem_carrier⟩
            ⟨origV v, by rw [Set.mem_ofPred_eq, hpt_orig]; exact hv_j⟩ :=
          (hlift_walk j (p.dropUntil v hv) hdrop_j
            (hmono_of_short _ j hlen_v (Or.inr rfl)) _ _).symm
        exact ⟨origV v, Finset.mem_inter.mpr ⟨hreach_mem_R i (origV v) _ hr_vi,
          hreach_mem_R j (origV v) _ hr_vj⟩⟩
      | onEdge e t ht0 ht1 ht_i ht_j u v hu hv hdir htake_i hdrop_j =>
        have htT : t ∈ T e := by
          refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
          dsimp only [splitParam]
          simp only [hadj', ↓reduceDIte, hsd, ↓reduceIte]
          exact Finset.mem_singleton_self _
        let xstar : Vsub := subV e ⟨t, htT⟩
        have hlen_u := (M.walkMetricLength_eq_of_append_eq (p.takeUntil u hu) (p.dropUntil u hu)
          ((SimpleGraph.Walk.take_spec p hu).symm ▸ hp_len)).1
        have hlen_v := (M.walkMetricLength_eq_of_append_eq (p.takeUntil v hv) (p.dropUntil v hv)
          ((SimpleGraph.Walk.take_spec p hv).symm ▸ hp_len)).2
        have hu_mem : ptOf (origV u) ∈ (D i).carrier := by
          rw [hpt_orig]; exact htake_i u (p.takeUntil u hu).end_mem_support
        have hv_mem : ptOf (origV v) ∈ (D j).carrier := by
          rw [hpt_orig]; exact hdrop_j v (p.dropUntil v hv).start_mem_support
        have hxi_mem : ptOf xstar ∈ (D i).carrier := by rw [hpt_sub]; exact ht_i
        have hxj_mem : ptOf xstar ∈ (D j).carrier := by rw [hpt_sub]; exact ht_j
        have hr_u : (Gsub.induce {z | ptOf z ∈ (D i).carrier}).Reachable
            ⟨origV (cV i), by rw [Set.mem_ofPred_eq, hpt_orig]; exact (D i).center_mem_carrier⟩
            ⟨origV u, hu_mem⟩ :=
          hlift_walk i (p.takeUntil u hu) htake_i (hmono_of_short _ i hlen_u (Or.inl rfl)) _ _
        have hr_v : (Gsub.induce {z | ptOf z ∈ (D j).carrier}).Reachable
            ⟨origV (cV j), by rw [Set.mem_ofPred_eq, hpt_orig]; exact (D j).center_mem_carrier⟩
            ⟨origV v, hv_mem⟩ :=
          (hlift_walk j (p.dropUntil v hv) hdrop_j
            (hmono_of_short _ j hlen_v (Or.inr rfl)) _ _).symm
        have ht0_le : (0 : I) ≤ t := t.2.1
        have ht1_le : t ≤ (1 : I) := t.2.2
        rcases hdir with ⟨he1, he2, hle_i, hge_j⟩ | ⟨he1, he2, hge_i, hle_j⟩
        · obtain ⟨xa, xb, hxas, hxbs, h0a, _, _, _, _, htb, hr_ei⟩ :=
            hwalk_edge e 0 t (Finset.mem_union_right _ (by simp)) (Finset.mem_union_left _ htT)
              (D i).carrier (fun s _ hs ↦ hle_i s (by simpa [max_eq_right ht0_le] using hs))
          obtain ⟨yc, yd, hycs, hyds, _, _, htc, _, h1d, _, hr_ej⟩ :=
            hwalk_edge e t 1 (Finset.mem_union_left _ htT) (Finset.mem_union_right _ (by simp))
              (D j).carrier (fun s hs _ ↦ hge_j s (by simpa [min_eq_left ht1_le] using hs))
          have hxa : (⟨xa, hxas⟩ : {z | ptOf z ∈ (D i).carrier}) = ⟨origV u, hu_mem⟩ :=
            Subtype.ext ((h0a rfl).trans (congrArg origV he1))
          have hxb : (⟨xb, hxbs⟩ : {z | ptOf z ∈ (D i).carrier}) = ⟨xstar, hxi_mem⟩ :=
            Subtype.ext (htb htT)
          have hyc : (⟨yc, hycs⟩ : {z | ptOf z ∈ (D j).carrier}) = ⟨xstar, hxj_mem⟩ :=
            Subtype.ext (htc htT)
          have hyd : (⟨yd, hyds⟩ : {z | ptOf z ∈ (D j).carrier}) = ⟨origV v, hv_mem⟩ :=
            Subtype.ext ((h1d rfl).trans (congrArg origV he2))
          rw [hxa, hxb] at hr_ei
          rw [hyc, hyd] at hr_ej
          exact ⟨xstar, Finset.mem_inter.mpr ⟨hreach_mem_R i xstar hxi_mem (hr_u.trans hr_ei),
            hreach_mem_R j xstar hxj_mem (hr_v.trans hr_ej.symm)⟩⟩
        · obtain ⟨xa, xb, hxas, hxbs, _, h1a, _, _, _, htb, hr_ei⟩ :=
            hwalk_edge e 1 t (Finset.mem_union_right _ (by simp)) (Finset.mem_union_left _ htT)
              (D i).carrier (fun s hs _ ↦ hge_i s (by simpa [min_eq_right ht1_le] using hs))
          obtain ⟨yc, yd, hycs, hyds, _, _, htc, h0d, _, _, hr_ej⟩ :=
            hwalk_edge e t 0 (Finset.mem_union_left _ htT) (Finset.mem_union_right _ (by simp))
              (D j).carrier (fun s _ hs ↦ hle_j s (by simpa [max_eq_left ht0_le] using hs))
          have hxa : (⟨xa, hxas⟩ : {z | ptOf z ∈ (D i).carrier}) = ⟨origV u, hu_mem⟩ :=
            Subtype.ext ((h1a rfl).trans (congrArg origV he2))
          have hxb : (⟨xb, hxbs⟩ : {z | ptOf z ∈ (D i).carrier}) = ⟨xstar, hxi_mem⟩ :=
            Subtype.ext (htb htT)
          have hyc : (⟨yc, hycs⟩ : {z | ptOf z ∈ (D j).carrier}) = ⟨xstar, hxj_mem⟩ :=
            Subtype.ext (htc htT)
          have hyd : (⟨yd, hyds⟩ : {z | ptOf z ∈ (D j).carrier}) = ⟨origV v, hv_mem⟩ :=
            Subtype.ext ((h0d rfl).trans (congrArg origV he1))
          rw [hxa, hxb] at hr_ei
          rw [hyc, hyd] at hr_ej
          exact ⟨xstar, Finset.mem_inter.mpr ⟨hreach_mem_R i xstar hxi_mem (hr_u.trans hr_ei),
            hreach_mem_R j xstar hxj_mem (hr_v.trans hr_ej.symm)⟩⟩
    · rintro ⟨hne, x, hx⟩
      have hxi : x ∈ S i := compIn_subset Gsub (S i) _ (Finset.mem_inter.mp hx).1
      have hxj : x ∈ S j := compIn_subset Gsub (S j) _ (Finset.mem_inter.mp hx).2
      exact ⟨hne, ptOf x, (Finset.mem_filter.mp hxi).2, (Finset.mem_filter.mp hxj).2⟩

/-- **Lee's $O(\sqrt{m})$ balanced separator for geodesic disk intersection graphs** (Step 3 of
Section 2.1, arXiv:2403.04905): for any finite collection `D` of geodesic disks in a well-behaved
shortest-path metric `M`, `diskIntersectionGraph D` admits a $2/3$-balanced vertex separator of
size at most `leeSeparatorConst * Real.sqrt m + 1`, where `m` is its number of edges. -/
theorem exists_balanced_separator_diskIntersectionGraph {ι : Type*} [Finite ι]
    {F : Set Plane} {M : ShortestPathMetric F} (hM : IsWellBehavedMetric M)
    (D : ι → GeodesicDisk M) :
    ∃ S : Finset ι, IsBalancedSeparator (diskIntersectionGraph D) (S : Set ι) ∧
      (S.card : ℝ) ≤
        leeSeparatorConst * Real.sqrt ((diskIntersectionGraph D).edgeSet.ncard : ℝ) + 1 := by
  obtain ⟨V₀, _, _, G₀, R, hPlan, hR⟩ := exists_planar_region_representation hM D
  exact exists_balanced_separator_planar_regionIntersectionGraph hR hPlan

end PlanarSubdivision

end Papers.arxiv_2403_04905

end
