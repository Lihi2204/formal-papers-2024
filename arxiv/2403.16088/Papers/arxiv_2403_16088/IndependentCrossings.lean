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

public import Papers.arxiv_2403_16088.Defs
public import Papers.arxiv_2403_16088.ConvexChords

/-!
# Geochromatic Upper Bounds Under Independent Crossings

Proves Boutin and Dean's upper bounds on the geochromatic number $X(\overline{G})$ in terms of
the chromatic number $\chi(G)$ when edge crossings in $\overline{G}$ are pairwise independent
(at graph distance at least $1$) or at graph distance at least $2$.

## Main declarations

- `geochromaticNumber_le_chromaticNumber_add_two_of_allCrossingsDistAtLeast_two`:
  if all distinct crossings are at graph distance at least $2$, then
  $X(\overline{G}) \le \chi(G) + 2$.
- `geochromaticNumber_le_two_mul_of_hom_completeGraph`:
  if $\overline{G}$ has independent crossings and $G \to K_n$ maps no crossing edges to the same
  edge, then $X(\overline{G}) \le 2n$.
- `geochromaticNumber_le_three_mul_chromaticNumber`:
  if $\overline{G}$ has independent crossings, then $X(\overline{G}) \le 3\chi(G)$.
- `geochromaticNumber_le_two_mul_chromaticNumber_of_eq_two_or_three`:
  if $\overline{G}$ has independent crossings and $\chi(G) \in \{2, 3\}$, then
  $X(\overline{G}) \le 2\chi(G)$.

## Source correspondence

- `GeochromIndep.tex` lines 287–410:
  `geochromaticNumber_le_chromaticNumber_add_two_of_allCrossingsDistAtLeast_two`
- `GeochromIndep.tex` lines 417–435:
  `geochromaticNumber_le_two_mul_of_hom_completeGraph`
- `GeochromIndep.tex` lines 443–456:
  `geochromaticNumber_le_three_mul_chromaticNumber`
- `GeochromIndep.tex` lines 461–473:
  `geochromaticNumber_le_two_mul_chromaticNumber_of_eq_two_or_three`
- Source version: `arXiv:2403.16088` (2024-03-24).

## Formalization Notes

- In `GeochromIndep.tex` line 470 (proof of `thm:2n3`, case $\chi(G) = 3$), for incident edge
  images $\alpha(e_1) = \{1, 3\}$ and $\alpha(e_2) = \{3, 5\}$ with $\alpha(v) = \alpha(x) = 3$,
  the text modifies $\beta(x) = 4$ and writes $\beta(e_2) = \{2, 5\}$ (mixing the shared-color-$3$
  case, where shifting $3 \mapsto 4$ on $e_1$ gives $\{1, 4\}$ crossing $\{3, 5\}$, with the
  shared-color-$1$ case $\{1, 3\}, \{1, 5\} \mapsto \{1, 3\}, \{2, 5\}$). `doubleRule` handles all
  incident-edge color orderings uniformly; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_16088

open SimpleGraph PaperLib

namespace GeometricGraph

variable {V : Type*}

/-! ### Shared crossing-recoloring machinery -/

private lemma isInterleaved_of_lt₁ {α : Type*} [LinearOrder α] {x y z w : α}
    (h1 : x < z) (h2 : z < y) (h3 : y < w) :
    Sym2.IsInterleaved s(x, y) s(z, w) :=
  (Sym2.isInterleaved_mk_iff_of_lt (h1.trans h2) (h2.trans h3)).mpr (.inl ⟨h1, h2, h3⟩)

private lemma isInterleaved_of_lt₁_swapRight {α : Type*} [LinearOrder α] {x y z w : α}
    (h1 : x < w) (h2 : w < y) (h3 : y < z) :
    Sym2.IsInterleaved s(x, y) s(z, w) := by
  rw [Sym2.eq_swap (a := z)]
  exact isInterleaved_of_lt₁ h1 h2 h3

private lemma isInterleaved_of_lt₂ {α : Type*} [LinearOrder α] {x y z w : α}
    (h1 : z < x) (h2 : x < w) (h3 : w < y) :
    Sym2.IsInterleaved s(x, y) s(z, w) :=
  (Sym2.isInterleaved_mk_iff_of_lt (h2.trans h3) (h1.trans h2)).mpr (.inr ⟨h1, h2, h3⟩)

private lemma isInterleaved_of_lt₂_swapLeft {α : Type*} [LinearOrder α] {x y z w : α}
    (h1 : z < y) (h2 : y < w) (h3 : w < x) :
    Sym2.IsInterleaved s(x, y) s(z, w) := by
  rw [Sym2.eq_swap (a := x)]
  exact isInterleaved_of_lt₂ h1 h2 h3

private lemma isInterleaved_pairwise_ne {α : Type*} [LinearOrder α] {x y z w : α}
    (h : Sym2.IsInterleaved s(x, y) s(z, w)) :
    x ≠ y ∧ z ≠ w ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w := by
  have h12 : x ≠ y := fun heq ↦ h.not_isDiag_left (by simp [heq])
  have h34 : z ≠ w := fun heq ↦ h.not_isDiag_right (by simp [heq])
  have hdisj := h.disjoint
  refine ⟨h12, h34, ?_, ?_, ?_, ?_⟩
  · exact fun heq ↦ hdisj x ⟨Sym2.mem_mk_left _ _, heq ▸ Sym2.mem_mk_left _ _⟩
  · exact fun heq ↦ hdisj x ⟨Sym2.mem_mk_left _ _, heq ▸ Sym2.mem_mk_right _ _⟩
  · exact fun heq ↦ hdisj y ⟨Sym2.mem_mk_right _ _, heq ▸ Sym2.mem_mk_left _ _⟩
  · exact fun heq ↦ hdisj y ⟨Sym2.mem_mk_right _ _, heq ▸ Sym2.mem_mk_right _ _⟩

private lemma edgesCross_pairwise_ne {Gbar : GeometricGraph V} {u v x y : V}
    (hc : Gbar.EdgesCross s(u, v) s(x, y)) :
    u ≠ v ∧ x ≠ y ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  have hmk := edgesCross_mk_iff.mp hc
  have hdisj := edgesCross_disjoint hc
  refine ⟨Gbar.graph.ne_of_adj hmk.1, Gbar.graph.ne_of_adj hmk.2.1, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ hdisj u ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  · exact fun h ↦ hdisj u ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩
  · exact fun h ↦ hdisj v ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
  · exact fun h ↦ hdisj v ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩

private lemma exists_crossingQuad {Gbar : GeometricGraph V} {c : Sym2 (Sym2 V)}
    (hc : Gbar.IsCrossing c) :
    ∃ q : V × V × V × V,
      c = s(s(q.1, q.2.1), s(q.2.2.1, q.2.2.2)) ∧
        Gbar.EdgesCross s(q.1, q.2.1) s(q.2.2.1, q.2.2.2) := by
  rcases (isCrossing_def Gbar c).mp hc with ⟨e₁, e₂, rfl, hcr⟩
  rcases (edgesCross_def Gbar e₁ e₂).mp hcr with
    ⟨u, v, x, y, rfl, rfl, huv, hxy, hne, hinter⟩
  exact ⟨(u, v, x, y), rfl, edgesCross_mk_iff.mpr ⟨huv, hxy, hne, hinter⟩⟩

private noncomputable def normalizedCrossingQuad {Gbar : GeometricGraph V} {n : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n)) (c : Sym2 (Sym2 V))
    (hc : Gbar.IsCrossing c) : V × V × V × V :=
  let q := Classical.choose (exists_crossingQuad hc)
  let u₁ := if α q.1 < α q.2.1 then q.1 else q.2.1
  let v₁ := if α q.1 < α q.2.1 then q.2.1 else q.1
  let x₁ := if α q.2.2.1 < α q.2.2.2 then q.2.2.1 else q.2.2.2
  let y₁ := if α q.2.2.1 < α q.2.2.2 then q.2.2.2 else q.2.2.1
  if α u₁ ≤ α x₁ then (u₁, v₁, x₁, y₁) else (x₁, y₁, u₁, v₁)

private lemma normalizedCrossingQuad_spec {Gbar : GeometricGraph V} {n : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n)) {c : Sym2 (Sym2 V)}
    (hc : Gbar.IsCrossing c) :
    let q := normalizedCrossingQuad α c hc
    c = s(s(q.1, q.2.1), s(q.2.2.1, q.2.2.2)) ∧
      Gbar.EdgesCross s(q.1, q.2.1) s(q.2.2.1, q.2.2.2) ∧
      α q.1 < α q.2.1 ∧ α q.2.2.1 < α q.2.2.2 ∧ α q.1 ≤ α q.2.2.1 := by
  let q₀ := Classical.choose (exists_crossingQuad hc)
  have hspec := Classical.choose_spec (exists_crossingQuad hc)
  have hmk := edgesCross_mk_iff.mp hspec.2
  have huv_ne : α q₀.1 ≠ α q₀.2.1 := α.map_rel hmk.1
  have hxy_ne : α q₀.2.2.1 ≠ α q₀.2.2.2 := α.map_rel hmk.2.1
  let u₁ := if α q₀.1 < α q₀.2.1 then q₀.1 else q₀.2.1
  let v₁ := if α q₀.1 < α q₀.2.1 then q₀.2.1 else q₀.1
  let x₁ := if α q₀.2.2.1 < α q₀.2.2.2 then q₀.2.2.1 else q₀.2.2.2
  let y₁ := if α q₀.2.2.1 < α q₀.2.2.2 then q₀.2.2.2 else q₀.2.2.1
  have hu₁v₁ : α u₁ < α v₁ := by
    dsimp only [u₁, v₁]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) huv_ne.symm
  have hx₁y₁ : α x₁ < α y₁ := by
    dsimp only [x₁, y₁]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) hxy_ne.symm
  have hs1 : s(u₁, v₁) = s(q₀.1, q₀.2.1) := by
    dsimp only [u₁, v₁]
    split_ifs
    · rfl
    · exact Sym2.eq_swap
  have hs2 : s(x₁, y₁) = s(q₀.2.2.1, q₀.2.2.2) := by
    dsimp only [x₁, y₁]
    split_ifs
    · rfl
    · exact Sym2.eq_swap
  have hcr₁ : Gbar.EdgesCross s(u₁, v₁) s(x₁, y₁) := by
    rw [hs1, hs2]
    exact hspec.2
  have hc₁ : c = s(s(u₁, v₁), s(x₁, y₁)) := by
    rw [hs1, hs2]
    exact hspec.1
  by_cases hux : α u₁ ≤ α x₁
  · have hq : normalizedCrossingQuad α c hc = (u₁, v₁, x₁, y₁) := by
      change (if α u₁ ≤ α x₁ then (u₁, v₁, x₁, y₁) else (x₁, y₁, u₁, v₁)) = _
      simp [hux]
    dsimp only
    rw [hq]
    exact ⟨hc₁, hcr₁, hu₁v₁, hx₁y₁, hux⟩
  · have hq : normalizedCrossingQuad α c hc = (x₁, y₁, u₁, v₁) := by
      change (if α u₁ ≤ α x₁ then (u₁, v₁, x₁, y₁) else (x₁, y₁, u₁, v₁)) = _
      simp [hux]
    dsimp only
    rw [hq]
    exact ⟨hc₁.trans Sym2.eq_swap, edgesCross_symm hcr₁, hx₁y₁, hu₁v₁, le_of_not_ge hux⟩

private lemma mem_crossingVertices_normalizedCrossingQuad {Gbar : GeometricGraph V} {n : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n)) {c : Sym2 (Sym2 V)}
    (hc : Gbar.IsCrossing c) {w : V} :
    w ∈ crossingVertices c ↔
      let q := normalizedCrossingQuad α c hc
      w = q.1 ∨ w = q.2.1 ∨ w = q.2.2.1 ∨ w = q.2.2.2 := by
  have hceq := (normalizedCrossingQuad_spec α hc).1
  conv_lhs => rw [hceq]
  rw [mem_crossingVertices_mk_iff, Sym2.mem_iff, Sym2.mem_iff, or_assoc]

private noncomputable def quadColor {Gbar : GeometricGraph V} {n M : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n))
    (rule : Fin n → Fin n → Fin n → Fin n → Fin M × Fin M × Fin M × Fin M)
    (c : Sym2 (Sym2 V)) (hc : Gbar.IsCrossing c) (w : V) : Fin M := by
  classical
  let q := normalizedCrossingQuad α c hc
  let res := rule (α q.1) (α q.2.1) (α q.2.2.1) (α q.2.2.2)
  exact if w = q.1 then res.1
    else if w = q.2.1 then res.2.1
    else if w = q.2.2.1 then res.2.2.1
    else res.2.2.2

private lemma quadColor_congr {Gbar : GeometricGraph V} {n M : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n))
    (rule : Fin n → Fin n → Fin n → Fin n → Fin M × Fin M × Fin M × Fin M)
    {c₁ c₂ : Sym2 (Sym2 V)} (hc₁ : Gbar.IsCrossing c₁) (hc₂ : Gbar.IsCrossing c₂)
    (hceq : c₁ = c₂) (w : V) :
    quadColor α rule c₁ hc₁ w = quadColor α rule c₂ hc₂ w := by
  subst hceq
  rfl

private lemma quadColor_eq_of_quad {Gbar : GeometricGraph V} {n M : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n))
    (rule : Fin n → Fin n → Fin n → Fin n → Fin M × Fin M × Fin M × Fin M)
    {c : Sym2 (Sym2 V)} (hc : Gbar.IsCrossing c) :
    let q := normalizedCrossingQuad α c hc
    let res := rule (α q.1) (α q.2.1) (α q.2.2.1) (α q.2.2.2)
    quadColor α rule c hc q.1 = res.1 ∧
      quadColor α rule c hc q.2.1 = res.2.1 ∧
      quadColor α rule c hc q.2.2.1 = res.2.2.1 ∧
      quadColor α rule c hc q.2.2.2 = res.2.2.2 := by
  classical
  have hcr := (normalizedCrossingQuad_spec α hc).2.1
  have hne := edgesCross_pairwise_ne hcr
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [quadColor]
  · simp [quadColor, hne.1.symm]
  · simp [quadColor, hne.2.2.1.symm, hne.2.2.2.2.1.symm]
  · simp [quadColor, hne.2.2.2.1.symm, hne.2.2.2.2.2.symm, hne.2.1.symm]

private noncomputable def crossingRecolor {Gbar : GeometricGraph V} {n M : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n)) (embed : Fin n → Fin M)
    (rule : Fin n → Fin n → Fin n → Fin n → Fin M × Fin M × Fin M × Fin M)
    (w : V) : Fin M := by
  classical
  exact if hw : Gbar.IsCrossingVertex w then
    let c := Classical.choose (isCrossingVertex_iff_exists_isCrossing.mp hw)
    let hc := (Classical.choose_spec (isCrossingVertex_iff_exists_isCrossing.mp hw)).1
    quadColor α rule c hc w
  else
    embed (α w)

private lemma crossingRecolor_of_not_isCrossingVertex {Gbar : GeometricGraph V} {n M : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n)) (embed : Fin n → Fin M)
    (rule : Fin n → Fin n → Fin n → Fin n → Fin M × Fin M × Fin M × Fin M)
    {w : V} (hw : ¬ Gbar.IsCrossingVertex w) :
    crossingRecolor α embed rule w = embed (α w) := by
  classical
  simp [crossingRecolor, hw]

private lemma crossingRecolor_eq_quadColor {Gbar : GeometricGraph V}
    (hind : Gbar.HasIndependentCrossings) {n M : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n)) (embed : Fin n → Fin M)
    (rule : Fin n → Fin n → Fin n → Fin n → Fin M × Fin M × Fin M × Fin M)
    {c : Sym2 (Sym2 V)} (hc : Gbar.IsCrossing c) {w : V} (hwc : w ∈ crossingVertices c) :
    crossingRecolor α embed rule w = quadColor α rule c hc w := by
  classical
  have hw : Gbar.IsCrossingVertex w := isCrossingVertex_iff_exists_isCrossing.mpr ⟨c, hc, hwc⟩
  have hspec := Classical.choose_spec (isCrossingVertex_iff_exists_isCrossing.mp hw)
  obtain ⟨_, _, huniq⟩ := hind.unique_crossing_of_vertex hw
  have hceq : Classical.choose (isCrossingVertex_iff_exists_isCrossing.mp hw) = c :=
    (huniq _ hspec).trans (huniq c ⟨hc, hwc⟩).symm
  simp only [crossingRecolor, hw, ↓reduceDIte]
  exact quadColor_congr α rule hspec.1 hc hceq w

private lemma crossingRecolor_quad_eq {Gbar : GeometricGraph V}
    (hind : Gbar.HasIndependentCrossings) {n M : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n)) (embed : Fin n → Fin M)
    (rule : Fin n → Fin n → Fin n → Fin n → Fin M × Fin M × Fin M × Fin M)
    {c : Sym2 (Sym2 V)} (hc : Gbar.IsCrossing c) :
    let q := normalizedCrossingQuad α c hc
    let res := rule (α q.1) (α q.2.1) (α q.2.2.1) (α q.2.2.2)
    crossingRecolor α embed rule q.1 = res.1 ∧
      crossingRecolor α embed rule q.2.1 = res.2.1 ∧
      crossingRecolor α embed rule q.2.2.1 = res.2.2.1 ∧
      crossingRecolor α embed rule q.2.2.2 = res.2.2.2 := by
  have hq1 : (normalizedCrossingQuad α c hc).1 ∈ crossingVertices c :=
    (mem_crossingVertices_normalizedCrossingQuad α hc).mpr (Or.inl rfl)
  have hq2 : (normalizedCrossingQuad α c hc).2.1 ∈ crossingVertices c :=
    (mem_crossingVertices_normalizedCrossingQuad α hc).mpr (Or.inr (Or.inl rfl))
  have hq3 : (normalizedCrossingQuad α c hc).2.2.1 ∈ crossingVertices c :=
    (mem_crossingVertices_normalizedCrossingQuad α hc).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hq4 : (normalizedCrossingQuad α c hc).2.2.2 ∈ crossingVertices c :=
    (mem_crossingVertices_normalizedCrossingQuad α hc).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hqc := quadColor_eq_of_quad α rule hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [crossingRecolor_eq_quadColor hind α embed rule hc hq1]; exact hqc.1
  · rw [crossingRecolor_eq_quadColor hind α embed rule hc hq2]; exact hqc.2.1
  · rw [crossingRecolor_eq_quadColor hind α embed rule hc hq3]; exact hqc.2.2.1
  · rw [crossingRecolor_eq_quadColor hind α embed rule hc hq4]; exact hqc.2.2.2

private lemma geoColorable_of_crossingRecolor {Gbar : GeometricGraph V}
    (hind : Gbar.HasIndependentCrossings) {n M : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n)) (embed : Fin n → Fin M)
    (rule : Fin n → Fin n → Fin n → Fin n → Fin M × Fin M × Fin M × Fin M)
    (hadj : ∀ ⦃w₁ w₂ : V⦄, Gbar.graph.Adj w₁ w₂ →
      crossingRecolor α embed rule w₁ ≠ crossingRecolor α embed rule w₂)
    (hcross : ∀ (c : Sym2 (Sym2 V)) (hc : Gbar.IsCrossing c),
      let q := normalizedCrossingQuad α c hc
      let res := rule (α q.1) (α q.2.1) (α q.2.2.1) (α q.2.2.2)
      Sym2.IsInterleaved s(res.1, res.2.1) s(res.2.2.1, res.2.2.2)) :
    Gbar.GeoColorable M := by
  rw [geoColorable_def]
  refine ⟨convexClique M, convexClique_graph M, ⟨{
    toFun := crossingRecolor α embed rule
    map_rel' := fun {w₁ w₂} hw ↦ by
      rw [convexClique_graph, SimpleGraph.top_adj]
      exact hadj hw
    map_cross' := fun {e₁ e₂} hcr ↦ by
      let c := s(e₁, e₂)
      have hc : Gbar.IsCrossing c := isCrossing_mk_iff.mpr hcr
      have hspec := normalizedCrossingQuad_spec α hc
      have hquad := crossingRecolor_quad_eq hind α embed rule hc
      have hint : Sym2.IsInterleaved
          s(crossingRecolor α embed rule (normalizedCrossingQuad α c hc).1,
            crossingRecolor α embed rule (normalizedCrossingQuad α c hc).2.1)
          s(crossingRecolor α embed rule (normalizedCrossingQuad α c hc).2.2.1,
            crossingRecolor α embed rule (normalizedCrossingQuad α c hc).2.2.2) := by
        rw [hquad.1, hquad.2.1, hquad.2.2.1, hquad.2.2.2]
        exact hcross c hc
      rw [convexClique_edgesCross_iff_isInterleaved]
      rcases Sym2.eq_iff.mp hspec.1 with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · rw [he1, he2, Sym2.map_mk, Sym2.map_mk]
        exact hint
      · rw [he1, he2, Sym2.map_mk, Sym2.map_mk, Sym2.isInterleaved_comm]
        exact hint }⟩⟩

private lemma geoColorable_of_projRule {Gbar : GeometricGraph V}
    (hind : Gbar.HasIndependentCrossings) {n M : ℕ}
    (α : Gbar.graph →g completeGraph (Fin n)) (embed : Fin n → Fin M)
    (rule : Fin n → Fin n → Fin n → Fin n → Fin M × Fin M × Fin M × Fin M)
    (proj : Fin M → Fin n)
    (hproj_embed : ∀ a : Fin n, proj (embed a) = a)
    (hproj_rule : ∀ {a₁ a₂ b₁ b₂ : Fin n},
      let res := rule a₁ a₂ b₁ b₂
      proj res.1 = a₁ ∧ proj res.2.1 = a₂ ∧ proj res.2.2.1 = b₁ ∧ proj res.2.2.2 = b₂)
    (hcross : ∀ (c : Sym2 (Sym2 V)) (hc : Gbar.IsCrossing c),
      let q := normalizedCrossingQuad α c hc
      let res := rule (α q.1) (α q.2.1) (α q.2.2.1) (α q.2.2.2)
      Sym2.IsInterleaved s(res.1, res.2.1) s(res.2.2.1, res.2.2.2)) :
    Gbar.GeoColorable M := by
  have hproj : ∀ w : V, proj (crossingRecolor α embed rule w) = α w := by
    intro w
    by_cases hw : Gbar.IsCrossingVertex w
    · rcases isCrossingVertex_iff_exists_isCrossing.mp hw with ⟨c, hc, hwc⟩
      have hquad := crossingRecolor_quad_eq hind α embed rule hc
      have hpr := hproj_rule (a₁ := α (normalizedCrossingQuad α c hc).1)
        (a₂ := α (normalizedCrossingQuad α c hc).2.1)
        (b₁ := α (normalizedCrossingQuad α c hc).2.2.1)
        (b₂ := α (normalizedCrossingQuad α c hc).2.2.2)
      rcases (mem_crossingVertices_normalizedCrossingQuad α hc).mp hwc with
        rfl | rfl | rfl | rfl
      · rw [hquad.1]; exact hpr.1
      · rw [hquad.2.1]; exact hpr.2.1
      · rw [hquad.2.2.1]; exact hpr.2.2.1
      · rw [hquad.2.2.2]; exact hpr.2.2.2
    · rw [crossingRecolor_of_not_isCrossingVertex α embed rule hw, hproj_embed]
  refine geoColorable_of_crossingRecolor hind α embed rule ?_ hcross
  intro w₁ w₂ hadj heq
  exact α.map_rel hadj (by rw [← hproj w₁, ← hproj w₂, heq])

/-! ### Theorem 3: Crossings at distance at least 2 (`thm:dist2`) -/

private def dist2Rule (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n) :
    Fin (n + 2) × Fin (n + 2) × Fin (n + 2) × Fin (n + 2) :=
  let embed : Fin n → Fin (n + 2) := Fin.castAdd 2
  let p₀ : Fin (n + 2) := ⟨n, by omega⟩
  let p₁ : Fin (n + 2) := ⟨n + 1, by omega⟩
  if a₁ = b₁ ∨ a₂ < b₁ then (embed a₁, p₀, p₁, embed b₂)
  else if a₂ = b₁ then (embed a₁, p₀, embed b₁, p₁)
  else if a₂ < b₂ then (embed a₁, embed a₂, embed b₁, embed b₂)
  else (embed a₁, embed a₂, embed b₁, p₀)

private lemma dist2Rule_isInterleaved {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hab : a₁ ≤ b₁) :
    let res := dist2Rule n a₁ a₂ b₁ b₂
    Sym2.IsInterleaved s(res.1, res.2.1) s(res.2.2.1, res.2.2.2) := by
  have ha1 := a₁.isLt; have ha2 := a₂.isLt; have hb1 := b₁.isLt; have hb2 := b₂.isLt
  dsimp only [dist2Rule]
  split_ifs with h1 h2 h3
  · apply isInterleaved_of_lt₁_swapRight <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castAdd] at * <;> omega
  · apply isInterleaved_of_lt₁ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castAdd] at * <;> omega
  · apply isInterleaved_of_lt₁ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castAdd] at * <;> omega
  · apply isInterleaved_of_lt₁ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castAdd] at * <;> omega

private lemma dist2Rule_cases {n : ℕ} (a₁ a₂ b₁ b₂ : Fin n) :
    let res := dist2Rule n a₁ a₂ b₁ b₂
    let embed : Fin n → Fin (n + 2) := Fin.castAdd 2
    (res.1 = embed a₁ ∨ n ≤ res.1.val) ∧
      (res.2.1 = embed a₂ ∨ n ≤ res.2.1.val) ∧
      (res.2.2.1 = embed b₁ ∨ n ≤ res.2.2.1.val) ∧
      (res.2.2.2 = embed b₂ ∨ n ≤ res.2.2.2.val) := by
  dsimp only [dist2Rule]
  split_ifs <;> simp

/-- If all pairs of distinct crossings in `Gbar` are at graph distance at least `2`, then
`Gbar.geochromaticNumber ≤ Gbar.graph.chromaticNumber + 2`. -/
theorem geochromaticNumber_le_chromaticNumber_add_two_of_allCrossingsDistAtLeast_two
    {Gbar : GeometricGraph V} (hdist : Gbar.AllCrossingsDistAtLeast 2) :
    Gbar.geochromaticNumber ≤ Gbar.graph.chromaticNumber + 2 := by
  cases hchi : Gbar.graph.chromaticNumber with
  | top => exact le_top
  | coe n =>
    have hcol : Gbar.graph.Colorable n :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp hchi.le
    rcases hcol with ⟨α⟩
    have hind : Gbar.HasIndependentCrossings := hdist.hasIndependentCrossings (by decide)
    let embed : Fin n → Fin (n + 2) := Fin.castAdd 2
    let rule := dist2Rule n
    have hcross : ∀ (c : Sym2 (Sym2 V)) (hc : Gbar.IsCrossing c),
        let q := normalizedCrossingQuad α c hc
        let res := rule (α q.1) (α q.2.1) (α q.2.2.1) (α q.2.2.2)
        Sym2.IsInterleaved s(res.1, res.2.1) s(res.2.2.1, res.2.2.2) := by
      intro c hc
      have hspec := normalizedCrossingQuad_spec α hc
      exact dist2Rule_isInterleaved hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2
    have hval_or : ∀ {c : Sym2 (Sym2 V)} (hc : Gbar.IsCrossing c) {w : V},
        w ∈ crossingVertices c →
        crossingRecolor α embed rule w = embed (α w) ∨
          n ≤ (crossingRecolor α embed rule w).val := by
      intro c hc w hwc
      have hquad := crossingRecolor_quad_eq hind α embed rule hc
      have hcases := dist2Rule_cases (α (normalizedCrossingQuad α c hc).1)
        (α (normalizedCrossingQuad α c hc).2.1)
        (α (normalizedCrossingQuad α c hc).2.2.1)
        (α (normalizedCrossingQuad α c hc).2.2.2)
      rcases (mem_crossingVertices_normalizedCrossingQuad α hc).mp hwc with
        rfl | rfl | rfl | rfl
      · rw [hquad.1]; exact hcases.1
      · rw [hquad.2.1]; exact hcases.2.1
      · rw [hquad.2.2.1]; exact hcases.2.2.1
      · rw [hquad.2.2.2]; exact hcases.2.2.2
    have hadj : ∀ ⦃w₁ w₂ : V⦄, Gbar.graph.Adj w₁ w₂ →
        crossingRecolor α embed rule w₁ ≠ crossingRecolor α embed rule w₂ := by
      intro w₁ w₂ hw
      by_cases hw₁ : Gbar.IsCrossingVertex w₁ <;> by_cases hw₂ : Gbar.IsCrossingVertex w₂
      · rcases isCrossingVertex_iff_exists_isCrossing.mp hw₁ with ⟨c₁, hc₁, hwc₁⟩
        rcases isCrossingVertex_iff_exists_isCrossing.mp hw₂ with ⟨c₂, hc₂, hwc₂⟩
        have hceq : c₁ = c₂ := by
          by_contra hne
          have h2 := two_le_crossingEdist_iff.mp
            ((allCrossingsDistAtLeast_def Gbar 2).mp hdist c₁ c₂ hc₁ hc₂ hne) w₁ hwc₁ w₂ hwc₂
          exact h2.2 hw
        subst hceq
        have hquad := crossingRecolor_quad_eq hind α embed rule hc₁
        obtain ⟨hne12, hne34, h13, h14, h23, h24⟩ :=
          isInterleaved_pairwise_ne (hcross c₁ hc₁)
        rcases (mem_crossingVertices_normalizedCrossingQuad α hc₁).mp hwc₁ with
          rfl | rfl | rfl | rfl <;>
        rcases (mem_crossingVertices_normalizedCrossingQuad α hc₁).mp hwc₂ with
          rfl | rfl | rfl | rfl <;>
        try exact absurd rfl hw.ne
        all_goals
          simp only [hquad.1, hquad.2.1, hquad.2.2.1, hquad.2.2.2]
          first
          | exact hne12 | exact hne12.symm | exact h13 | exact h13.symm
          | exact h14 | exact h14.symm | exact h23 | exact h23.symm
          | exact h24 | exact h24.symm | exact hne34 | exact hne34.symm
      · rcases isCrossingVertex_iff_exists_isCrossing.mp hw₁ with ⟨c₁, hc₁, hwc₁⟩
        rw [crossingRecolor_of_not_isCrossingVertex α embed rule hw₂]
        rcases hval_or hc₁ hwc₁ with h1 | h1
        · rw [h1]; exact fun h ↦ α.map_rel hw (Fin.ext (by simpa [embed] using congrArg Fin.val h))
        · intro h
          have hval := congrArg Fin.val h
          have hlt : (embed (α w₂)).val < n := (α w₂).isLt
          omega
      · rcases isCrossingVertex_iff_exists_isCrossing.mp hw₂ with ⟨c₂, hc₂, hwc₂⟩
        rw [crossingRecolor_of_not_isCrossingVertex α embed rule hw₁]
        rcases hval_or hc₂ hwc₂ with h2 | h2
        · rw [h2]; exact fun h ↦ α.map_rel hw (Fin.ext (by simpa [embed] using congrArg Fin.val h))
        · intro h
          have hval := congrArg Fin.val h
          have hlt : (embed (α w₁)).val < n := (α w₁).isLt
          omega
      · rw [crossingRecolor_of_not_isCrossingVertex α embed rule hw₁,
          crossingRecolor_of_not_isCrossingVertex α embed rule hw₂]
        exact fun h ↦ α.map_rel hw (Fin.ext (by simpa [embed] using congrArg Fin.val h))
    have hgc := geoColorable_of_crossingRecolor hind α embed rule hadj hcross
    simpa [Nat.cast_add] using hgc.geochromaticNumber_le

/-! ### Theorem 4: Independent crossings with edge-separating coloring (`thm:chinX2n`) -/

private def twoMulRule (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n) :
    Fin (2 * n) × Fin (2 * n) × Fin (2 * n) × Fin (2 * n) :=
  let embed₀ : Fin n → Fin (2 * n) := fun i ↦ ⟨i.val, by omega⟩
  let shift₁ : Fin n → Fin (2 * n) := fun i ↦ ⟨i.val + n, by omega⟩
  if a₁ = b₁ then
    if a₂ < b₂ then (shift₁ a₁, embed₀ a₂, embed₀ b₁, embed₀ b₂)
    else (embed₀ a₁, embed₀ a₂, shift₁ b₁, embed₀ b₂)
  else if a₂ < b₁ then (embed₀ a₁, shift₁ a₂, shift₁ b₁, embed₀ b₂)
  else if a₂ = b₁ then (embed₀ a₁, shift₁ a₂, embed₀ b₁, shift₁ b₂)
  else if a₂ < b₂ then (embed₀ a₁, embed₀ a₂, embed₀ b₁, embed₀ b₂)
  else (embed₀ a₁, embed₀ a₂, embed₀ b₁, shift₁ b₂)

private lemma twoMulRule_isInterleaved {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hab : a₁ ≤ b₁) (hne : s(a₁, a₂) ≠ s(b₁, b₂)) :
    let res := twoMulRule n a₁ a₂ b₁ b₂
    Sym2.IsInterleaved s(res.1, res.2.1) s(res.2.2.1, res.2.2.2) := by
  have ha1 := a₁.isLt; have ha2 := a₂.isLt; have hb1 := b₁.isLt; have hb2 := b₂.isLt
  dsimp only [twoMulRule]
  split_ifs with h1 h2 h3 h4 h5
  · apply isInterleaved_of_lt₂_swapLeft <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
  · have ha₂b₂ : b₂ < a₂ := by
      refine lt_of_le_of_ne (le_of_not_gt h2) fun heq ↦ hne ?_
      rw [h1, heq]
    apply isInterleaved_of_lt₁_swapRight <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
  · apply isInterleaved_of_lt₁_swapRight <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
  · apply isInterleaved_of_lt₁ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
  · apply isInterleaved_of_lt₁ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
  · apply isInterleaved_of_lt₁ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega

private lemma twoMulRule_proj {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n} :
    let proj : Fin (2 * n) → Fin n := fun k ↦ ⟨k.val % n, Nat.mod_lt _ (by have := k.isLt; omega)⟩
    let res := twoMulRule n a₁ a₂ b₁ b₂
    proj res.1 = a₁ ∧ proj res.2.1 = a₂ ∧ proj res.2.2.1 = b₁ ∧ proj res.2.2.2 = b₂ := by
  dsimp only [twoMulRule]
  have hmod₀ : ∀ i : Fin n, i.val % n = i.val := fun i ↦ Nat.mod_eq_of_lt i.isLt
  have hmod₁ : ∀ i : Fin n, (i.val + n) % n = i.val := fun i ↦ by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  split_ifs <;> refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> simp [hmod₀, hmod₁]

/-- If `Gbar` has independent crossings and admits an `n`-coloring `α` sending no pair of
crossing edges to the same edge of `K_n`, then `Gbar.geochromaticNumber ≤ 2 * n`. -/
theorem geochromaticNumber_le_two_mul_of_hom_completeGraph
    {Gbar : GeometricGraph V} (hind : Gbar.HasIndependentCrossings)
    {n : ℕ} (α : Gbar.graph →g completeGraph (Fin n))
    (hsep : ∀ ⦃e₁ e₂ : Sym2 V⦄, Gbar.EdgesCross e₁ e₂ → e₁.map α ≠ e₂.map α) :
    Gbar.geochromaticNumber ≤ 2 * n := by
  let embed₀ : Fin n → Fin (2 * n) := fun i ↦ ⟨i.val, by omega⟩
  let proj : Fin (2 * n) → Fin n :=
    fun k ↦ ⟨k.val % n, Nat.mod_lt _ (by have := k.isLt; omega)⟩
  have hgc : Gbar.GeoColorable (2 * n) := by
    refine geoColorable_of_projRule hind α embed₀ (twoMulRule n) proj ?_ ?_ ?_
    · intro a; exact Fin.ext (Nat.mod_eq_of_lt a.isLt)
    · intro a₁ a₂ b₁ b₂; exact twoMulRule_proj
    · intro c hc
      have hspec := normalizedCrossingQuad_spec α hc
      have hne : s(α (normalizedCrossingQuad α c hc).1,
          α (normalizedCrossingQuad α c hc).2.1) ≠
          s(α (normalizedCrossingQuad α c hc).2.2.1,
            α (normalizedCrossingQuad α c hc).2.2.2) := by
        simpa [Sym2.map_mk] using hsep hspec.2.1
      exact twoMulRule_isInterleaved hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2 hne
  exact hgc.geochromaticNumber_le

/-! ### Theorem 5: General `3χ(G)` bound for independent crossings (`thm:chinX3n`) -/

private def threeMulRule (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n) :
    Fin (3 * n) × Fin (3 * n) × Fin (3 * n) × Fin (3 * n) :=
  let embed₀ : Fin n → Fin (3 * n) := fun i ↦ ⟨i.val, by omega⟩
  let shift₁ : Fin n → Fin (3 * n) := fun i ↦ ⟨i.val + n, by omega⟩
  let shift₂ : Fin n → Fin (3 * n) := fun i ↦ ⟨i.val + 2 * n, by omega⟩
  if a₁ = b₁ ∧ a₂ = b₂ then (shift₂ a₁, embed₀ a₂, embed₀ b₁, shift₁ b₂)
  else
    let r := twoMulRule n a₁ a₂ b₁ b₂
    let up : Fin (2 * n) → Fin (3 * n) := Fin.castLE (by omega)
    (up r.1, up r.2.1, up r.2.2.1, up r.2.2.2)

private lemma threeMulRule_isInterleaved {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hab : a₁ ≤ b₁) :
    let res := threeMulRule n a₁ a₂ b₁ b₂
    Sym2.IsInterleaved s(res.1, res.2.1) s(res.2.2.1, res.2.2.2) := by
  have ha1 := a₁.isLt; have ha2 := a₂.isLt; have hb1 := b₁.isLt; have hb2 := b₂.isLt
  dsimp only [threeMulRule]
  split_ifs with h
  · rw [Sym2.eq_swap (a := (⟨a₁.val + 2 * n, by omega⟩ : Fin (3 * n)))]
    apply isInterleaved_of_lt₂ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
  · have hne : s(a₁, a₂) ≠ s(b₁, b₂) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h ⟨h1, h2⟩
      · exact absurd (h1 ▸ h2 ▸ ha) (lt_asymm hb)
    have hup : StrictMono (Fin.castLE (show 2 * n ≤ 3 * n by omega)) := fun _ _ hlt ↦ hlt
    have hint := twoMulRule_isInterleaved ha hb hab hne
    simpa only [Sym2.map_mk] using (Sym2.IsInterleaved.map_iff_of_strictMono hup).mpr hint

private lemma threeMulRule_proj {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n} :
    let proj : Fin (3 * n) → Fin n := fun k ↦ ⟨k.val % n, Nat.mod_lt _ (by have := k.isLt; omega)⟩
    let res := threeMulRule n a₁ a₂ b₁ b₂
    proj res.1 = a₁ ∧ proj res.2.1 = a₂ ∧ proj res.2.2.1 = b₁ ∧ proj res.2.2.2 = b₂ := by
  dsimp only [threeMulRule]
  have hmod₀ : ∀ i : Fin n, i.val % n = i.val := fun i ↦ Nat.mod_eq_of_lt i.isLt
  have hmod₁ : ∀ i : Fin n, (i.val + n) % n = i.val := fun i ↦ by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hmod₂ : ∀ i : Fin n, (i.val + 2 * n) % n = i.val := fun i ↦ by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  split_ifs
  · refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> simp [hmod₀, hmod₁, hmod₂]
  · have hp := twoMulRule_proj (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
    exact ⟨Fin.ext (congrArg Fin.val hp.1), Fin.ext (congrArg Fin.val hp.2.1),
      Fin.ext (congrArg Fin.val hp.2.2.1), Fin.ext (congrArg Fin.val hp.2.2.2)⟩

/-- If `Gbar` has independent crossings, then
`Gbar.geochromaticNumber ≤ 3 * Gbar.graph.chromaticNumber`. -/
theorem geochromaticNumber_le_three_mul_chromaticNumber {Gbar : GeometricGraph V}
    (hind : Gbar.HasIndependentCrossings) :
    Gbar.geochromaticNumber ≤ 3 * Gbar.graph.chromaticNumber := by
  cases hchi : Gbar.graph.chromaticNumber with
  | top => simp
  | coe n =>
    have hcol : Gbar.graph.Colorable n :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp hchi.le
    rcases hcol with ⟨α⟩
    let embed₀ : Fin n → Fin (3 * n) := fun i ↦ ⟨i.val, by omega⟩
    let proj : Fin (3 * n) → Fin n :=
      fun k ↦ ⟨k.val % n, Nat.mod_lt _ (by have := k.isLt; omega)⟩
    have hgc : Gbar.GeoColorable (3 * n) := by
      refine geoColorable_of_projRule hind α embed₀ (threeMulRule n) proj ?_ ?_ ?_
      · intro a; exact Fin.ext (Nat.mod_eq_of_lt a.isLt)
      · intro a₁ a₂ b₁ b₂; exact threeMulRule_proj
      · intro c hc
        have hspec := normalizedCrossingQuad_spec α hc
        exact threeMulRule_isInterleaved hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2
    simpa [Nat.cast_mul] using hgc.geochromaticNumber_le

/-! ### Theorem 6: `2χ(G)` bound for `χ(G) ∈ {2, 3}` (`thm:2n3`) -/

private def doubleRule (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n) :
    Fin (2 * n) × Fin (2 * n) × Fin (2 * n) × Fin (2 * n) :=
  let even : Fin n → Fin (2 * n) := fun i ↦ ⟨2 * i.val, by omega⟩
  let odd : Fin n → Fin (2 * n) := fun i ↦ ⟨2 * i.val + 1, by omega⟩
  if a₁ = b₁ then
    if a₂ = b₂ then (even a₁, even a₂, odd b₁, odd b₂)
    else if a₂ < b₂ then (even a₁, even a₂, odd b₁, even b₂)
    else (odd a₁, even a₂, even b₁, even b₂)
  else if a₂ = b₁ then (even a₁, odd a₂, even b₁, even b₂)
  else (even a₁, even a₂, even b₁, odd b₂)

private lemma doubleRule_isInterleaved {n : ℕ} (hn : n ≤ 3) {a₁ a₂ b₁ b₂ : Fin n}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hab : a₁ ≤ b₁) :
    let res := doubleRule n a₁ a₂ b₁ b₂
    Sym2.IsInterleaved s(res.1, res.2.1) s(res.2.2.1, res.2.2.2) := by
  have ha1 := a₁.isLt; have ha2 := a₂.isLt; have hb1 := b₁.isLt; have hb2 := b₂.isLt
  dsimp only [doubleRule]
  split_ifs with h1 h2 h3 h4
  · apply isInterleaved_of_lt₁ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
  · apply isInterleaved_of_lt₁ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
  · apply isInterleaved_of_lt₂ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
  · apply isInterleaved_of_lt₁ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega
  · apply isInterleaved_of_lt₁ <;>
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega

private lemma doubleRule_proj {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n} :
    let proj : Fin (2 * n) → Fin n := fun k ↦ ⟨k.val / 2, by have := k.isLt; omega⟩
    let res := doubleRule n a₁ a₂ b₁ b₂
    proj res.1 = a₁ ∧ proj res.2.1 = a₂ ∧ proj res.2.2.1 = b₁ ∧ proj res.2.2.2 = b₂ := by
  dsimp only [doubleRule]
  split_ifs <;> refine ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega),
    Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩

private lemma geochromaticNumber_le_two_mul_of_colorable_of_le_three
    {Gbar : GeometricGraph V} (hind : Gbar.HasIndependentCrossings) {n : ℕ}
    (hn : n ≤ 3) (hcol : Gbar.graph.Colorable n) :
    Gbar.geochromaticNumber ≤ 2 * n := by
  rcases hcol with ⟨α⟩
  let even : Fin n → Fin (2 * n) := fun i ↦ ⟨2 * i.val, by omega⟩
  let proj : Fin (2 * n) → Fin n := fun k ↦ ⟨k.val / 2, by have := k.isLt; omega⟩
  have hgc : Gbar.GeoColorable (2 * n) := by
    refine geoColorable_of_projRule hind α even (doubleRule n) proj ?_ ?_ ?_
    · intro a; exact Fin.ext (by dsimp only [proj, even]; omega)
    · intro a₁ a₂ b₁ b₂; exact doubleRule_proj
    · intro c hc
      have hspec := normalizedCrossingQuad_spec α hc
      exact doubleRule_isInterleaved hn hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2
  exact hgc.geochromaticNumber_le

/-- If `Gbar` has independent crossings and `Gbar.graph.chromaticNumber` equals `2` or `3`, then
`Gbar.geochromaticNumber ≤ 2 * Gbar.graph.chromaticNumber`. -/
theorem geochromaticNumber_le_two_mul_chromaticNumber_of_eq_two_or_three
    {Gbar : GeometricGraph V} (hind : Gbar.HasIndependentCrossings)
    (hchi : Gbar.graph.chromaticNumber = 2 ∨ Gbar.graph.chromaticNumber = 3) :
    Gbar.geochromaticNumber ≤ 2 * Gbar.graph.chromaticNumber := by
  rcases hchi with h2 | h3
  · have hcol : Gbar.graph.Colorable 2 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp h2.le
    simpa [h2] using geochromaticNumber_le_two_mul_of_colorable_of_le_three hind (by omega) hcol
  · have hcol : Gbar.graph.Colorable 3 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp h3.le
    simpa [h3] using geochromaticNumber_le_two_mul_of_colorable_of_le_three hind (by omega) hcol

end GeometricGraph

end Papers.arxiv_2403_16088
