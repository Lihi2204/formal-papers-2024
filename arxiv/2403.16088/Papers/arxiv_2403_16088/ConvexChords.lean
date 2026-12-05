module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debra Boutin, Alice Dean, "Geochromatic
   Number when Crossings are Independent", arXiv:2403.16088, https://arxiv.org/abs/2403.16088.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TwistedTopologicalGraph.OrderedPairs
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import Mathlib.Analysis.Convex.Independent
public import Papers.arxiv_2403_16088.Defs

import Mathlib.Analysis.Convex.Segment

/-!
# Convex Clique Realizations and Crossing Lemmas (`lem:nonconvex`, `lem:convex`)

Defines the canonical convex clique geometric graph `convexClique` and establishes Boutin and
Dean's two convex-position crossing tools: non-convex four-vertex sets admit no crossing edges
(`lem:nonconvex`), and chords in a strictly convex polygon cross iff their endpoints alternate in
cyclic order (`lem:convex`).

## Main declarations

- `convexClique`: canonical strictly convex realization $\overline{K}_n$ on `Fin n`.
- `convexClique_isStrictlyPosConvex`: strict positive convexity of `convexClique n` (`3 ≤ n`).
- `no_crossing_of_nonconvex_four`: Lemma `lem:nonconvex` (`GeochromIndep.tex:233`).
- `convex_openSegment_inter_iff`, `convex_edgesCross_iff`, `convexClique_edgesCross_iff`:
  Lemma `lem:convex` (`GeochromIndep.tex:237`) and its specialization to `convexClique`.

## Source correspondence

- `GeochromIndep.tex` lines 233–239 (Lemmas `lem:nonconvex`, `lem:convex`)
- Source version: `arXiv:2403.16088` (2024-03-24).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_16088

open EuclideanGeometry Function Set PaperLib

namespace GeometricGraph

variable {V : Type*}

/-- Canonical convex $n$-clique $\overline{K}_n$ realized along the planar moment curve
`t ↦ (t, t^2)` at `0, 1, ..., n - 1`. -/
noncomputable def convexClique (n : ℕ) : GeometricGraph (Fin n) where
  graph := ⊤
  pos := fun i ↦ EuclideanSpace.momentCurve 2 (i.val : ℝ)
  generalPosition :=
    EuclideanSpace.inGeneralPosition_momentCurve (fun _ _ h ↦ Fin.ext (Nat.cast_injective h))

@[simp]
theorem convexClique_graph (n : ℕ) : (convexClique n).graph = ⊤ := by rfl

@[simp]
theorem convexClique_pos (n : ℕ) (i : Fin n) :
    (convexClique n).pos i = EuclideanSpace.momentCurve 2 (i.val : ℝ) := by rfl

/-- For `3 ≤ n`, the vertices of `convexClique n` form a strictly positively convex `n`-gon. -/
theorem convexClique_isStrictlyPosConvex {n : ℕ} (hn : 3 ≤ n) :
    (Polygon.mk (convexClique n).pos).IsStrictlyPosConvex stdPlaneOrientation := by
  refine Polygon.isStrictlyPosConvex_iff.mpr ⟨hn, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
  dsimp only [convexClique_pos, vsub_eq_sub]
  rw [stdPlaneOrientation_areaForm_apply]
  have hrot_val : (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 :=
    Fin.coe_finRotate_eq_ite i
  have hrot_ne : k.val ≠ (finRotate n i).val := fun h ↦ hkr (Fin.ext h)
  have hi_ne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
  change 0 <
    (((finRotate n i).val : ℝ) ^ (0 + 1) - (i.val : ℝ) ^ (0 + 1)) *
        ((k.val : ℝ) ^ (1 + 1) - (i.val : ℝ) ^ (1 + 1)) -
      (((finRotate n i).val : ℝ) ^ (1 + 1) - (i.val : ℝ) ^ (1 + 1)) *
        ((k.val : ℝ) ^ (0 + 1) - (i.val : ℝ) ^ (0 + 1))
  simp only [Nat.reduceAdd, pow_one]
  have hfact : ∀ x y z : ℝ,
      (y - x) * (z ^ 2 - x ^ 2) - (y ^ 2 - x ^ 2) * (z - x) =
        (y - x) * (z - y) * (z - x) := fun x y z ↦ by ring
  rw [hfact, hrot_val]
  split_ifs with hlast
  · have hk_lt : k.val < i.val := by have := k.isLt; omega
    have hk0 : 0 < k.val := by simp only [hlast, ↓reduceIte] at hrot_val; omega
    push_cast
    have h1 : (0 : ℝ) - (i.val : ℝ) < 0 := by
      have : (0 : ℝ) < i.val := Nat.cast_pos.mpr (by omega); linarith
    have h2 : (k.val : ℝ) - (0 : ℝ) > 0 := by
      have : (0 : ℝ) < k.val := Nat.cast_pos.mpr hk0; linarith
    have h3 : (k.val : ℝ) - (i.val : ℝ) < 0 := by
      have : (k.val : ℝ) < i.val := Nat.cast_lt.mpr hk_lt; linarith
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 h2) h3
  · have hk_or : k.val < i.val ∨ i.val + 1 < k.val := by
      simp only [hlast, ↓reduceIte] at hrot_val; omega
    rcases hk_or with hk_lt | hk_gt
    · have h1 : ((i.val + 1 : ℕ) : ℝ) - (i.val : ℝ) = 1 := by push_cast; ring
      have h2 : (k.val : ℝ) - ((i.val + 1 : ℕ) : ℝ) < 0 := by
        have : (k.val : ℝ) < ((i.val + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      have h3 : (k.val : ℝ) - (i.val : ℝ) < 0 := by
        have : (k.val : ℝ) < i.val := Nat.cast_lt.mpr hk_lt; linarith
      rw [h1, one_mul]; nlinarith
    · have h1 : ((i.val + 1 : ℕ) : ℝ) - (i.val : ℝ) = 1 := by push_cast; ring
      have h2 : (k.val : ℝ) - ((i.val + 1 : ℕ) : ℝ) > 0 := by
        have : ((i.val + 1 : ℕ) : ℝ) < k.val := Nat.cast_lt.mpr hk_gt; linarith
      have h3 : (k.val : ℝ) - (i.val : ℝ) > 0 := by
        have : (i.val : ℝ) < k.val := Nat.cast_lt.mpr (by omega); linarith
      rw [h1, one_mul]; nlinarith

/-- If a set of four vertices in general position in the plane is non-convex (not convexly
independent), then no pair of edges with endpoints among those four vertices cross. -/
theorem no_crossing_of_nonconvex_four {Gbar : GeometricGraph V} {p : Fin 4 → V}
    (hp : Injective p)
    (hnonconv : ¬ ConvexIndependent ℝ (fun i : Fin 4 ↦ Gbar.pos (p i)))
    {i j k l : Fin 4} :
    ¬ Gbar.EdgesCross s(p i, p j) s(p k, p l) := by
  classical
  rw [convexIndependent_iff_notMem_convexHull_sdiff] at hnonconv
  push Not at hnonconv
  rcases hnonconv with ⟨d, s, hdmem⟩
  have hsub : (fun x ↦ Gbar.pos (p x)) '' (s \ {d}) ⊆
      (fun x ↦ Gbar.pos (p x)) '' {x : Fin 4 | x ≠ d} :=
    Set.image_mono (fun x hx ↦ hx.2)
  have hd_hull : Gbar.pos (p d) ∈
      convexHull ℝ ((fun x ↦ Gbar.pos (p x)) '' {x : Fin 4 | x ≠ d}) :=
    convexHull_mono hsub hdmem
  intro hcross
  have hdisj := edgesCross_disjoint hcross
  have hij : i ≠ j := by
    have hadj := (edgesCross_mk_iff.mp hcross).1
    exact fun h ↦ Gbar.graph.ne_of_adj hadj (congrArg p h)
  have hkl : k ≠ l := by
    have hadj := (edgesCross_mk_iff.mp hcross).2.1
    exact fun h ↦ Gbar.graph.ne_of_adj hadj (congrArg p h)
  have hik : i ≠ k := fun h ↦
    hdisj (p i) ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have hil : i ≠ l := fun h ↦
    hdisj (p i) ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩
  have hjk : j ≠ k := fun h ↦
    hdisj (p j) ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have hjl : j ≠ l := fun h ↦
    hdisj (p j) ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
  have hcov : ∀ d' : Fin 4, d' = i ∨ d' = j ∨ d' = k ∨ d' = l := by
    intro d'
    have hcard : ({i, j, k, l} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
        Finset.card_insert_of_notMem (by simp [hjk, hjl]),
        Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton]
    have huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hd_mem : d' ∈ ({i, j, k, l} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ d'
    simpa [Finset.mem_insert, Finset.mem_singleton] using hd_mem
  have haux : ∀ {a b c d₀ : Fin 4}, a ≠ b → a ≠ c → b ≠ c → d₀ ≠ a → d₀ ≠ b → d₀ ≠ c →
      Gbar.pos (p d₀) ∈ convexHull ℝ ((fun x ↦ Gbar.pos (p x)) '' {x : Fin 4 | x ≠ d₀}) →
      ¬ Gbar.EdgesCross s(p d₀, p a) s(p b, p c) := by
    intro a b c d₀ hab hac hbc hda hdb hdc hd0 hcr
    have himg : (fun x ↦ Gbar.pos (p x)) '' {x : Fin 4 | x ≠ d₀} ⊆
        {Gbar.pos (p a), Gbar.pos (p b), Gbar.pos (p c)} := by
      rintro _ ⟨x, hx, rfl⟩
      have hx_eq : x = a ∨ x = b ∨ x = c := by
        have : ({a, b, c, d₀} : Finset (Fin 4)) = Finset.univ := by
          refine Finset.eq_univ_of_card _ ?_
          rw [Finset.card_insert_of_notMem (by simp [hab, hac, hda.symm]),
            Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]),
            Finset.card_insert_of_notMem (by simp [hdc.symm]), Finset.card_singleton]
          simp
        have hx' : x ∈ ({a, b, c, d₀} : Finset (Fin 4)) := this ▸ Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl | rfl <;> tauto
      rcases hx_eq with rfl | rfl | rfl <;> simp
    have hd_tri : Gbar.pos (p d₀) ∈
        convexHull ℝ ({Gbar.pos (p a), Gbar.pos (p b), Gbar.pos (p c)} :
          Set (EuclideanSpace ℝ (Fin 2))) :=
      convexHull_mono himg hd0
    have hside_ne : orientedSide (Gbar.pos (p b)) (Gbar.pos (p c)) (Gbar.pos (p a)) ≠ 0 :=
      Gbar.orientedSide_affineIndependent_of_three (hp.ne hbc) (hp.ne hac.symm) (hp.ne hab.symm)
    have hlin_comb : ∀ x y : EuclideanSpace ℝ (Fin 2), ∀ u v : ℝ, u + v = 1 →
        orientedSide (Gbar.pos (p b)) (Gbar.pos (p c)) (u • x + v • y) =
          u * orientedSide (Gbar.pos (p b)) (Gbar.pos (p c)) x +
            v * orientedSide (Gbar.pos (p b)) (Gbar.pos (p c)) y := by
      intro x y u v huv
      have hsub' : u = 1 - v := by linarith
      rw [hsub']
      exact orientedSide_lineMap _ _ x y v
    have hconvex_ge : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) |
        0 ≤ orientedSide (Gbar.pos (p b)) (Gbar.pos (p c)) y} := by
      intro x hx y hy u v hu hv huv
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [hlin_comb x y u v huv]
      positivity
    have hconvex_le : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) |
        orientedSide (Gbar.pos (p b)) (Gbar.pos (p c)) y ≤ 0} := by
      intro x hx y hy u v hu hv huv
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [hlin_comb x y u v huv]
      nlinarith
    have hcr' : orientedSide (Gbar.pos (p b)) (Gbar.pos (p c)) (Gbar.pos (p d₀)) *
        orientedSide (Gbar.pos (p b)) (Gbar.pos (p c)) (Gbar.pos (p a)) < 0 :=
      orientedSide_mul_neg_of_edgesCross (edgesCross_symm hcr)
    rcases hside_ne.lt_or_gt with hlt | hgt
    · have hd_le : orientedSide (Gbar.pos (p b)) (Gbar.pos (p c)) (Gbar.pos (p d₀)) ≤ 0 := by
        refine convexHull_min ?_ hconvex_le hd_tri
        intro z hz
        rcases hz with rfl | rfl | rfl <;> simp [hlt.le]
      nlinarith
    · have hd_ge : 0 ≤ orientedSide (Gbar.pos (p b)) (Gbar.pos (p c)) (Gbar.pos (p d₀)) := by
        refine convexHull_min ?_ hconvex_ge hd_tri
        intro z hz
        rcases hz with rfl | rfl | rfl <;> simp [hgt.le]
      nlinarith
  rcases hcov d with rfl | rfl | rfl | rfl
  · exact haux hjk hjl hkl hij hik hil hd_hull hcross
  · rw [Sym2.eq_swap] at hcross
    exact haux hik hil hkl hij.symm hjk hjl hd_hull hcross
  · exact haux hil.symm hjl.symm hij hkl hik.symm hjk.symm
      hd_hull (edgesCross_symm hcross)
  · rw [Sym2.eq_swap (a := p k)] at hcross
    exact haux hik.symm hjk.symm hij hkl.symm hil.symm hjl.symm
      hd_hull (edgesCross_symm hcross)

private lemma rotate_iterate_apply {P : Type*} {n : ℕ} (poly : Polygon P n) (k : ℕ)
    (i : Fin n) :
    (Polygon.rotate^[k] poly) i = poly ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩ := by
  have hperm : ∀ r : ℕ, (Polygon.rotate^[r] poly) i = poly ((finRotate n ^ r) i) := by
    intro r
    induction r generalizing i with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', Polygon.rotate_apply, ih, pow_succ, Equiv.Perm.mul_apply]
  rw [hperm k]
  congr 1
  ext
  exact Fin.coe_finRotate_pow k i

/-- For any strictly positively convex polygon `poly` of `m + 3` vertices and `k < i < j`,
the triangle `(poly k, poly i, poly j)` is positively oriented with respect to `o`. -/
theorem isStrictlyPosConvex_areaForm_vsub_pos_of_lt
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)} {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (m + 3)} (h : poly.IsStrictlyPosConvex o)
    {k i j : Fin (m + 3)} (hki : k < i) (hij : i < j) :
    0 < o.areaForm (poly i -ᵥ poly k) (poly j -ᵥ poly k) := by
  let poly' := Polygon.rotate^[k.val] poly
  have h' : poly'.IsStrictlyPosConvex o := by
    have hr : ∀ r : ℕ, (Polygon.rotate^[r] poly).IsStrictlyPosConvex o := by
      intro r
      induction r with
      | zero => exact h
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        exact (Polygon.isStrictlyPosConvex_rotate_iff o _).mpr ih
    exact hr k.val
  let i' : Fin (m + 3) := ⟨i.val - k.val, by omega⟩
  let j' : Fin (m + 3) := ⟨j.val - k.val, by omega⟩
  have hi'0 : 0 < i'.val := by dsimp [i']; omega
  have hi'j' : i' < j' := by dsimp [i', j']; exact Nat.sub_lt_sub_right hki.le hij
  have hres := h'.areaForm_vsub_zero_pos hi'0 hi'j'
  have hp0 : poly' 0 = poly k := by
    dsimp [poly']; rw [rotate_iterate_apply]; congr 1; ext; simp [Nat.mod_eq_of_lt k.isLt]
  have hpi : poly' i' = poly i := by
    dsimp [poly', i']; rw [rotate_iterate_apply]; congr 1; ext
    rw [Nat.sub_add_cancel hki.le]; exact Nat.mod_eq_of_lt i.isLt
  have hpj : poly' j' = poly j := by
    dsimp [poly', j']; rw [rotate_iterate_apply]; congr 1; ext
    rw [Nat.sub_add_cancel (hki.trans hij).le]; exact Nat.mod_eq_of_lt j.isLt
  rwa [hp0, hpi, hpj] at hres

private lemma areaForm_twoDim_basis_expand
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    {u v w : EuclideanSpace ℝ (Fin 2)} (huv : o.areaForm u v ≠ 0) :
    w = (o.areaForm w v / o.areaForm u v) • u + (o.areaForm u w / o.areaForm u v) • v := by
  have hlin : LinearIndependent ℝ ![u, v] :=
    (o.areaForm_ne_zero_iff_linearIndependent).mp huv
  have hspan : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hlin, Fintype.card_fin,
        (Fact.out : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)])
  have hrange : Set.range ![u, v] = ({u, v} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext z; simp [or_comm]
  rw [hrange] at hspan
  have hmem2 : w ∈ Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hspan]; trivial
  rcases Submodule.mem_span_pair.mp hmem2 with ⟨α, β, hw_eq⟩
  have h1 : o.areaForm w v = α * o.areaForm u v := by
    rw [← hw_eq, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, o.areaForm_apply_self, smul_zero, add_zero, smul_eq_mul]
  have h2 : o.areaForm u w = β * o.areaForm u v := by
    rw [← hw_eq, map_add, map_smul, map_smul, o.areaForm_apply_self, smul_zero, zero_add,
      smul_eq_mul]
  have hα : α = o.areaForm w v / o.areaForm u v := eq_div_of_mul_eq huv h1.symm
  have hβ : β = o.areaForm u w / o.areaForm u v := eq_div_of_mul_eq huv h2.symm
  rw [hα, hβ] at hw_eq
  exact hw_eq.symm

/-- In a strictly convex polygon of `n ≥ 4` vertices ordered around its convex hull, two disjoint
chords `{a₁, a₂}` and `{b₁, b₂}` with `a₁ < a₂`, `b₁ < b₂`, and `a₁ < b₁` intersect in their open
interiors if and only if `a₁ < b₁ < a₂ < b₂`. -/
theorem convex_openSegment_inter_iff
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)} {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) (m + 4)} (hconv : poly.IsStrictlyPosConvex o)
    {a₁ a₂ b₁ b₂ : Fin (m + 4)} (ha : a₁ < a₂) (hb : b₁ < b₂) (hab : a₁ < b₁)
    (ha₂b₁ : a₂ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂) :
    (openSegment ℝ (poly a₁) (poly a₂) ∩ openSegment ℝ (poly b₁) (poly b₂)).Nonempty ↔
      a₁ < b₁ ∧ b₁ < a₂ ∧ a₂ < b₂ := by
  have hpos : ∀ {x y z : Fin (m + 4)}, x < y → y < z →
      0 < o.areaForm (poly y -ᵥ poly x) (poly z -ᵥ poly x) := fun hxy hyz ↦ by
    simpa using isStrictlyPosConvex_areaForm_vsub_pos_of_lt (m := m + 1) hconv hxy hyz
  constructor
  · rintro ⟨q, hq1, hq2⟩
    rw [openSegment_eq_image] at hq1 hq2
    rcases hq1 with ⟨s, hs, rfl⟩
    rcases hq2 with ⟨t, ht, hst⟩
    dsimp at hst
    have hzero : o.areaForm (poly a₂ -ᵥ poly a₁)
        (((1 - t) • poly b₁ + t • poly b₂) -ᵥ poly a₁) = 0 := by
      rw [hst]
      have hvec : ((1 - s) • poly a₁ + s • poly a₂) -ᵥ poly a₁ = s • (poly a₂ -ᵥ poly a₁) := by
        simp only [vsub_eq_sub, sub_smul, one_smul, smul_sub]; abel
      rw [hvec, map_smul, o.areaForm_apply_self, smul_zero]
    have hsplit : o.areaForm (poly a₂ -ᵥ poly a₁)
        (((1 - t) • poly b₁ + t • poly b₂) -ᵥ poly a₁) =
        (1 - t) * o.areaForm (poly a₂ -ᵥ poly a₁) (poly b₁ -ᵥ poly a₁) +
          t * o.areaForm (poly a₂ -ᵥ poly a₁) (poly b₂ -ᵥ poly a₁) := by
      have hvec : ((1 - t) • poly b₁ + t • poly b₂) -ᵥ poly a₁ =
          (1 - t) • (poly b₁ -ᵥ poly a₁) + t • (poly b₂ -ᵥ poly a₁) := by
        simp only [vsub_eq_sub, sub_smul, one_smul, smul_sub]; abel
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hsplit] at hzero
    rcases lt_trichotomy a₂ b₁ with ha₂b₁_lt | ha₂b₁_eq | hb₁a₂_lt
    · have h1 := hpos ha ha₂b₁_lt
      have h2 := hpos ha (ha₂b₁_lt.trans hb)
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      nlinarith
    · exact absurd ha₂b₁_eq ha₂b₁
    · rcases lt_trichotomy a₂ b₂ with ha₂b₂_lt | ha₂b₂_eq | hb₂a₂_lt
      · exact ⟨hab, hb₁a₂_lt, ha₂b₂_lt⟩
      · exact absurd ha₂b₂_eq ha₂b₂
      · have h1 : o.areaForm (poly a₂ -ᵥ poly a₁) (poly b₁ -ᵥ poly a₁) < 0 := by
          rw [o.areaForm_swap]; linarith [hpos hab hb₁a₂_lt]
        have h2 : o.areaForm (poly a₂ -ᵥ poly a₁) (poly b₂ -ᵥ poly a₁) < 0 := by
          rw [o.areaForm_swap]; linarith [hpos (hab.trans hb) hb₂a₂_lt]
        have ht0 : 0 < t := ht.1
        have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
        nlinarith
  · rintro ⟨_, hb₁a₂, ha₂b₂⟩
    let u := poly b₁ -ᵥ poly a₁
    let v := poly b₂ -ᵥ poly a₁
    let w := poly a₂ -ᵥ poly a₁
    have huv : 0 < o.areaForm u v := hpos hab hb
    have huw : 0 < o.areaForm u w := hpos hab hb₁a₂
    have hwv : 0 < o.areaForm w v := hpos ha ha₂b₂
    have hdiff : 0 < o.areaForm (w - u) (v - u) := by
      have hw' : w - u = poly a₂ -ᵥ poly b₁ := by simp [w, u, vsub_eq_sub]
      have hv' : v - u = poly b₂ -ᵥ poly b₁ := by simp [v, u, vsub_eq_sub]
      rw [hw', hv']
      exact hpos hb₁a₂ ha₂b₂
    let α := o.areaForm w v / o.areaForm u v
    let β := o.areaForm u w / o.areaForm u v
    have hα : 0 < α := div_pos hwv huv
    have hβ : 0 < β := div_pos huw huv
    have hsum_gt : 1 < α + β := by
      have hnum : 0 < o.areaForm w v + o.areaForm u w - o.areaForm u v := by
        have hid : o.areaForm (w - u) (v - u) =
            o.areaForm w v + o.areaForm u w - o.areaForm u v := by
          rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, o.areaForm_apply_self,
            sub_zero, o.areaForm_swap w u]
          ring
        linarith
      dsimp [α, β]
      rw [← add_div, one_lt_div huv]
      linarith
    have hw_exp : w = α • u + β • v := areaForm_twoDim_basis_expand o huv.ne'
    let t : ℝ := 1 / (α + β)
    let s : ℝ := β / (α + β)
    have hαβ_pos : 0 < α + β := add_pos hα hβ
    have ht0 : 0 < t := one_div_pos.mpr hαβ_pos
    have ht1 : t < 1 := (div_lt_one hαβ_pos).mpr hsum_gt
    have hs0 : 0 < s := div_pos hβ hαβ_pos
    have hs1 : s < 1 := (div_lt_one hαβ_pos).mpr (by linarith)
    have hp : (1 - t) • poly a₁ + t • poly a₂ = (1 - s) • poly b₁ + s • poly b₂ := by
      have h1s : 1 - s = α / (α + β) := by dsimp [s]; field_simp [hαβ_pos.ne']; ring
      have hlhs : (1 - t) • poly a₁ + t • poly a₂ = poly a₁ + t • w := by
        simp only [w, vsub_eq_sub, sub_smul, one_smul, smul_sub]; abel
      have hrhs : (1 - s) • poly b₁ + s • poly b₂ = poly a₁ + (1 - s) • u + s • v := by
        simp only [u, v, vsub_eq_sub, sub_smul, one_smul, smul_sub]; abel
      rw [hlhs, hrhs, hw_exp, h1s, smul_add, smul_smul, smul_smul]
      dsimp [t]
      ring_nf
      abel
    refine ⟨(1 - t) • poly a₁ + t • poly a₂, ?_, ?_⟩
    · rw [openSegment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · rw [hp, openSegment_eq_image]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩

/-- In any geometric `n`-clique `Kbar` whose vertices `0, 1, ..., n - 1` form a strictly convex
polygon ordered around their convex hull, edges `{a₁, a₂}` and `{b₁, b₂}` (`a₁ < a₂`, `b₁ < b₂`,
`a₁ < b₁`) cross if and only if `a₁ < b₁ < a₂ < b₂`. -/
theorem convex_edgesCross_iff
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)} {n : ℕ}
    {Kbar : GeometricGraph (Fin n)} (hK : Kbar.graph = ⊤)
    (hconv : (Polygon.mk Kbar.pos).IsStrictlyPosConvex o)
    {a₁ a₂ b₁ b₂ : Fin n} (ha : a₁ < a₂) (hb : b₁ < b₂) (hab : a₁ < b₁) :
    Kbar.EdgesCross s(a₁, a₂) s(b₁, b₂) ↔ a₁ < b₁ ∧ b₁ < a₂ ∧ a₂ < b₂ := by
  by_cases hn : 4 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    by_cases ha₂b₁ : a₂ = b₁
    · subst ha₂b₁
      constructor
      · intro hcross
        exact absurd (edgesCross_disjoint hcross a₂
          ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩) id
      · rintro ⟨_, hlt, _⟩; exact absurd hlt (lt_irrefl _)
    · by_cases ha₂b₂ : a₂ = b₂
      · subst ha₂b₂
        constructor
        · intro hcross
          exact absurd (edgesCross_disjoint hcross a₂
            ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩) id
        · rintro ⟨_, _, hlt⟩; exact absurd hlt (lt_irrefl _)
      · have hadj1 : Kbar.graph.Adj a₁ a₂ := by rw [hK, SimpleGraph.top_adj]; exact ha.ne
        have hadj2 : Kbar.graph.Adj b₁ b₂ := by rw [hK, SimpleGraph.top_adj]; exact hb.ne
        have hne : s(a₁, a₂) ≠ s(b₁, b₂) := by
          intro heq
          have hb₁mem : b₁ ∈ s(a₁, a₂) := heq ▸ Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.mp hb₁mem with rfl | rfl
          · exact hab.ne rfl
          · exact ha₂b₁ rfl
        rw [edgesCross_mk_iff]
        refine ⟨fun ⟨_, _, _, hinter⟩ ↦ ?_, fun hord ↦ ?_⟩
        · exact (convex_openSegment_inter_iff hconv ha hb hab ha₂b₁ ha₂b₂).mp hinter
        · exact ⟨hadj1, hadj2, hne,
            (convex_openSegment_inter_iff hconv ha hb hab ha₂b₁ ha₂b₂).mpr hord⟩
  · constructor
    · intro hcross
      exfalso
      have ha_ne_b₁ := hab.ne
      have ha_ne_b₂ := (hab.trans hb).ne
      have ha₂_ne_b₁ : a₂ ≠ b₁ := fun h ↦
        edgesCross_disjoint hcross a₂ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
      have ha₂_ne_b₂ : a₂ ≠ b₂ := fun h ↦
        edgesCross_disjoint hcross a₂ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
      have hcard : ({a₁, a₂, b₁, b₂} : Finset (Fin n)).card = 4 := by
        classical
        rw [Finset.card_insert_of_notMem (by simp [ha.ne, ha_ne_b₁, ha_ne_b₂]),
          Finset.card_insert_of_notMem (by simp [ha₂_ne_b₁, ha₂_ne_b₂]),
          Finset.card_insert_of_notMem (by simp [hb.ne]), Finset.card_singleton]
      have hle := Finset.card_le_univ ({a₁, a₂, b₁, b₂} : Finset (Fin n))
      rw [Fintype.card_fin] at hle
      omega
    · rintro ⟨h1, h2, h3⟩
      omega

/-- In `convexClique n`, edges `{a₁, a₂}` and `{b₁, b₂}` (`a₁ < a₂`, `b₁ < b₂`, `a₁ < b₁`) cross if
and only if `a₁ < b₁ < a₂ < b₂`. -/
theorem convexClique_edgesCross_iff {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hab : a₁ < b₁) :
    (convexClique n).EdgesCross s(a₁, a₂) s(b₁, b₂) ↔ a₁ < b₁ ∧ b₁ < a₂ ∧ a₂ < b₂ := by
  by_cases hn : 3 ≤ n
  · exact convex_edgesCross_iff (convexClique_graph n) (convexClique_isStrictlyPosConvex hn)
      ha hb hab
  · constructor
    · intro hcross
      exfalso
      have ha_ne_b₁ := hab.ne
      have ha_ne_b₂ := (hab.trans hb).ne
      have ha₂_ne_b₁ : a₂ ≠ b₁ := fun h ↦
        edgesCross_disjoint hcross a₂ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
      have ha₂_ne_b₂ : a₂ ≠ b₂ := fun h ↦
        edgesCross_disjoint hcross a₂ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
      have hcard : ({a₁, a₂, b₁, b₂} : Finset (Fin n)).card = 4 := by
        classical
        rw [Finset.card_insert_of_notMem (by simp [ha.ne, ha_ne_b₁, ha_ne_b₂]),
          Finset.card_insert_of_notMem (by simp [ha₂_ne_b₁, ha₂_ne_b₂]),
          Finset.card_insert_of_notMem (by simp [hb.ne]), Finset.card_singleton]
      have hle := Finset.card_le_univ ({a₁, a₂, b₁, b₂} : Finset (Fin n))
      rw [Fintype.card_fin] at hle
      omega
    · rintro ⟨h1, h2, h3⟩
      omega

/-- Symmetric convex-chord crossing criterion via `Sym2.IsInterleaved`. -/
theorem convexClique_edgesCross_iff_isInterleaved {n : ℕ} {e₁ e₂ : Sym2 (Fin n)} :
    (convexClique n).EdgesCross e₁ e₂ ↔ Sym2.IsInterleaved e₁ e₂ := by
  have haux : ∀ {a b c d : Fin n}, a < b → c < d → a ≤ c →
      ((convexClique n).EdgesCross s(a, b) s(c, d) ↔ Sym2.IsInterleaved s(a, b) s(c, d)) := by
    intro a b c d hab_lt hcd_lt hac
    rcases eq_or_lt_of_le hac with rfl | hac_lt
    · constructor
      · intro hc; exact absurd (edgesCross_disjoint hc a ⟨by simp, by simp⟩) id
      · intro hi; exact absurd ⟨by simp, by simp⟩ (hi.disjoint a)
    rw [convexClique_edgesCross_iff hab_lt hcd_lt hac_lt,
      Sym2.isInterleaved_mk_iff_of_lt hab_lt hcd_lt]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact Or.inl ⟨h1, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, _, _⟩)
      · exact ⟨h1, h2, h3⟩
      · exact absurd (hac_lt.trans h1) (lt_irrefl _)
  rcases Sym2.exists.mp ⟨e₁, rfl⟩ with ⟨a, b, rfl⟩
  rcases Sym2.exists.mp ⟨e₂, rfl⟩ with ⟨c, d, rfl⟩
  wlog hab : a ≤ b generalizing a b
  · rw [Sym2.eq_swap]; exact this b a (le_of_not_ge hab)
  wlog hcd : c ≤ d generalizing c d
  · rw [Sym2.eq_swap (a := c) (b := d)]; exact this d c (le_of_not_ge hcd)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · constructor
    · intro hc; exact absurd ((edgesCross_mk_iff.mp hc).1) (SimpleGraph.irrefl _)
    · intro hi; exact absurd rfl hi.not_isDiag_left
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · constructor
    · intro hc; exact absurd ((edgesCross_mk_iff.mp hc).2.1) (SimpleGraph.irrefl _)
    · intro hi; exact absurd rfl hi.not_isDiag_right
  rcases le_total a c with hac | hca
  · exact haux hab_lt hcd_lt hac
  · rw [edgesCross_comm, Sym2.isInterleaved_comm]
    exact haux hcd_lt hab_lt hca

end GeometricGraph

end Papers.arxiv_2403_16088
