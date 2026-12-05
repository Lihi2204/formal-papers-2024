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

public import Papers.arxiv_2403_16088.ConvexChords
public import Papers.arxiv_2403_16088.Defs
public import Papers.arxiv_2403_16088.Obstructions

/-!
# Pseudo-Geochromatic Number and Arbitrary Gap Witnesses

Formalizes Section 4 (`sec:pseudo`) of Boutin and Dean: the comparison between the
pseudo-geochromatic number $X'(\overline{G})$ and the geochromatic number $X(\overline{G})$,
the 6-vertex example `fig:diffcolor` with $X'(\overline{G}) = 5 < 6 = X(\overline{G})$, a
repaired infinite family `gapWitnessGraph n` with $X(\overline{G}) - X'(\overline{G}) = n$ for every
$n \in \mathbb{N}$ (Theorem 7), and the compiling counterexample to the paper's `fig:NewThm`
construction at $m = 3$ ($n = 2$), where $X'(\overline{G}) = 7$ while $X(\overline{G}) \le 8 < 9$.

## Main declarations

- `figDiffColor`, `figDiffColor_pseudoGeochromaticNumber`, `figDiffColor_geochromaticNumber`:
  the 6-vertex graph of Figure `fig:diffcolor` (`GeochromIndep.tex:477-504`) with $X' = 5$, $X = 6$.
- `gapWitnessGraph`, `gapWitnessGraph_pseudoGeochromaticNumber`,
  `gapWitnessGraph_geochromaticNumber`,
  `exists_geochromaticNumber_sub_pseudoGeochromaticNumber_eq`: repaired convex family on
  `Fin (4 * n + 4)` satisfying $X' = 3n + 4$, $X = 4n + 4$, and $X - X' = n$ for every `n : ℕ`.
- `figNewThm`, `figNewThm_three_pseudoGeochromaticNumber`,
  `figNewThm_three_geochromaticNumber_le_eight`: formalization of the paper's `fig:NewThm` family
  and compiling counterexample at $m = 3$ ($n = 2$), showing $X' = 7$ and $X \le 8$.

## Source correspondence

- `GeochromIndep.tex` lines 477–504 (Figure `fig:diffcolor` and $X' = 5 < 6 = X$)
- `GeochromIndep.tex` lines 510–585 (Figure `fig:NewThm` and Theorem 7,
  $X(\overline{G}) - X'(\overline{G}) = n$)
- Source version: `arXiv:2403.16088` (2024-03-24).

## Formalization Notes

In `GeochromIndep.tex` lines 510–585 (`fig:NewThm` and Theorem 7), the paper places $3m$ vertices
in convex position ($m = n + 1$) with cycle $(v_1, v_{m+1}, v_{2m+1})$ and $m - 1$ length-2 paths
$v_{m+i} - v_i - v_{2m+i}$ for $2 \le i \le m$ (line 582 writes $3 \le i \le m - 1$ by an index
typo, while line 584 counts $m - 1$ paths), claiming $X(\overline{G}) = 3m$. At $m = 3$ ($n = 2$),
the edges $\{v_3, v_6\}$ and $\{v_2, v_8\}$ do not cross, allowing vertices $v_6$ and $v_8$ to be
identified under a geometric homomorphism into a non-convex geometric $\overline{K}_8$; hence
$X(\overline{G}) \le 8 < 9$ while $X'(\overline{G}) = 7$, giving
$X(\overline{G}) - X'(\overline{G}) \le 1 \ne 2$. Replacing the base by a convex $K_4$ on four
boundary vertices `{0, n + 1, 2 * n + 2, 3 * n + 3}` and inserting `n` copies of `K_4 - {x_i, y_i}`
on four cyclically separated vertices `{z_i, x_i, w_i, y_i}` yields $X'(\overline{G}) = 3n + 4$ and
$X(\overline{G}) = 4n + 4$, establishing Theorem 7 for all $n \in \mathbb{N}$.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_16088

open EuclideanGeometry Function Set PaperLib

namespace GeometricGraph

/-! ### Helper for planar general position from rational coordinates -/

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma pt2_coords (x y : ℝ) : pt2 x y 0 = x ∧ pt2 x y 1 = y := by
  simp [pt2]

private lemma orientedSide_pt2 (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    orientedSide (pt2 x₁ y₁) (pt2 x₂ y₂) (pt2 x₃ y₃) =
      (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁) := by
  rw [orientedSide_eq_areaForm, (pt2_coords x₁ y₁).1, (pt2_coords x₁ y₁).2,
    (pt2_coords x₂ y₂).1, (pt2_coords x₂ y₂).2, (pt2_coords x₃ y₃).1, (pt2_coords x₃ y₃).2]

private lemma inGeneralPosition_of_three_ne_zero {m : ℕ} (hm : 3 ≤ m)
    (p : Fin m → EuclideanSpace ℝ (Fin 2))
    (h3 : ∀ a b c : Fin m, a ≠ b → b ≠ c → a ≠ c → orientedSide (p a) (p b) (p c) ≠ 0) :
    EuclideanSpace.InGeneralPosition p := by
  classical
  intro s hs
  have hcard : s.card ≤ 3 := hs
  by_cases h0 : s.card = 0
  · have hemp : IsEmpty s := ⟨fun x ↦ by
      have hs0 := Finset.card_eq_zero.mp h0
      exact Finset.notMem_empty x.1 (hs0 ▸ x.2)⟩
    exact affineIndependent_of_subsingleton _ _
  · by_cases h1 : s.card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have hsub : Subsingleton s := ⟨fun x y ↦ by
        have hx : x.1 = a := Finset.mem_singleton.mp (ha ▸ x.2)
        have hy : y.1 = a := Finset.mem_singleton.mp (ha ▸ y.2)
        exact Subtype.ext (hx.trans hy.symm)⟩
      exact affineIndependent_of_subsingleton _ _
    · by_cases h2 : s.card = 2
      · obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp h2
        have hex_c : ∃ c : Fin m, c ≠ a ∧ c ≠ b := by
          by_contra hc_all
          push Not at hc_all
          have hsub_univ : (Finset.univ : Finset (Fin m)) ⊆ {a, b} := by
            intro c _
            by_cases hca : c = a
            · simp [hca]
            · simp [hc_all c hca]
          have hle := Finset.card_le_card hsub_univ
          rw [Finset.card_univ, Fintype.card_fin, ← hsab, h2] at hle
          omega
        rcases hex_c with ⟨c, hca, hcb⟩
        have haff3 : AffineIndependent ℝ ![p a, p b, p c] :=
          (orientedSide_ne_zero_iff_affineIndependent _ _ _).mp
            (h3 a b c hab hcb.symm hca.symm)
        let emb : s → Fin 3 := fun x ↦ if x.1 = a then 0 else 1
        have hemb_inj : Injective emb := by
          intro x y hxy
          have hx : x.1 = a ∨ x.1 = b := by simpa [hsab] using x.2
          have hy : y.1 = a ∨ y.1 = b := by simpa [hsab] using y.2
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · exact Subtype.ext (hx.trans hy.symm)
          · exfalso
            simp [emb, hx, hy, hab.symm] at hxy
          · exfalso
            simp [emb, hx, hy, hab.symm] at hxy
          · exact Subtype.ext (hx.trans hy.symm)
        have hcomp : (fun x : s ↦ p x.1) = (![p a, p b, p c]) ∘ emb := by
          ext x j
          have hx : x.1 = a ∨ x.1 = b := by simpa [hsab] using x.2
          rcases hx with hx | hx
          · simp [emb, hx]
          · simp [emb, hx, hab.symm]
        rw [hcomp]
        exact haff3.comp_embedding ⟨emb, hemb_inj⟩
      · have h3card : s.card = 3 := by omega
        obtain ⟨a, b, c, hab, hac, hbc, hsabc⟩ := Finset.card_eq_three.mp h3card
        have haff3 : AffineIndependent ℝ ![p a, p b, p c] :=
          (orientedSide_ne_zero_iff_affineIndependent _ _ _).mp (h3 a b c hab hbc hac)
        let eqv : s ≃ Fin 3 :=
          { toFun := fun x ↦ if x.1 = a then 0 else if x.1 = b then 1 else 2
            invFun := fun k ↦ match k with
              | 0 => ⟨a, by simp [hsabc]⟩
              | 1 => ⟨b, by simp [hsabc]⟩
              | 2 => ⟨c, by simp [hsabc]⟩
            left_inv := fun x ↦ by
              have hx : x.1 = a ∨ x.1 = b ∨ x.1 = c := by simpa [hsabc] using x.2
              rcases hx with hx | hx | hx
              · apply Subtype.ext; simp [hx]
              · apply Subtype.ext; simp [hx, hab.symm]
              · apply Subtype.ext; simp [hx, hac.symm, hbc.symm]
            right_inv := fun k ↦ by
              fin_cases k
              · simp
              · simp [hab.symm]
              · simp [hac.symm, hbc.symm] }
        have hcomp : (fun x : s ↦ p x.1) ∘ eqv.symm = ![p a, p b, p c] := by
          ext k j
          fin_cases k <;> rfl
        rw [← affineIndependent_equiv eqv.symm, hcomp]
        exact haff3

private lemma edgesCross_of_orientedSide_signs {V : Type*} {Gbar : GeometricGraph V} {u v x y : V}
    (huv : Gbar.graph.Adj u v) (hxy : Gbar.graph.Adj x y)
    (hdisj : u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y)
    (h1 : orientedSide (Gbar.pos u) (Gbar.pos v) (Gbar.pos x) *
        orientedSide (Gbar.pos u) (Gbar.pos v) (Gbar.pos y) < 0)
    (h2 : orientedSide (Gbar.pos x) (Gbar.pos y) (Gbar.pos u) *
        orientedSide (Gbar.pos x) (Gbar.pos y) (Gbar.pos v) < 0) :
    Gbar.EdgesCross s(u, v) s(x, y) :=
  (edgesCross_mk_iff_orientedSide huv hxy hdisj).mpr ⟨h1, h2⟩

/-! ### Figure `fig:diffcolor`: $X'(\overline{G}) = 5 < 6 = X(\overline{G})$ -/

private noncomputable def figDiffColorPos : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 (-1 / 2) 0
  | 1 => pt2 (1 / 2) 0
  | 2 => pt2 0 (3 / 4)
  | 3 => pt2 (-1 / 2) (1 / 2)
  | 4 => pt2 (1 / 2) (1 / 2)
  | 5 => pt2 0 (-2 / 5)

private def figDiffColorAdj (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 0) || (u == 0 && v == 2) ||
  (u == 3 && v == 5) || (u == 5 && v == 3) ||
  (u == 4 && v == 5) || (u == 5 && v == 4)

private lemma figDiffColorPos_generalPosition :
    EuclideanSpace.InGeneralPosition figDiffColorPos := by
  refine inGeneralPosition_of_three_ne_zero (by decide) figDiffColorPos ?_
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hac
    | (simp only [figDiffColorPos, orientedSide_pt2]; norm_num)

/-- Six-vertex geometric graph $\overline{G}$ consisting of the triangle `(0, 1, 2)` and the
length-2 path `3 - 5 - 4` whose edges cross all three sides of the triangle. -/
noncomputable def figDiffColor : GeometricGraph (Fin 6) where
  graph :=
    { Adj u v := figDiffColorAdj u v = true
      symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
      loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩ }
  pos := figDiffColorPos
  generalPosition := figDiffColorPos_generalPosition

@[simp]
private lemma figDiffColor_adj_iff {u v : Fin 6} :
    figDiffColor.graph.Adj u v ↔ figDiffColorAdj u v = true := Iff.rfl

private lemma figDiffColor_pos_eq (u : Fin 6) :
    figDiffColor.pos u = figDiffColorPos u := rfl

private lemma figDiffColor_cross_01_35 :
    figDiffColor.EdgesCross s((0 : Fin 6), 1) s(3, 5) := by
  refine edgesCross_of_orientedSide_signs
    (figDiffColor_adj_iff.mpr (by decide)) (figDiffColor_adj_iff.mpr (by decide)) (by decide) ?_ ?_
  · simp only [figDiffColor_pos_eq, figDiffColorPos, orientedSide_pt2]; norm_num
  · simp only [figDiffColor_pos_eq, figDiffColorPos, orientedSide_pt2]; norm_num

private lemma figDiffColor_cross_01_45 :
    figDiffColor.EdgesCross s((0 : Fin 6), 1) s(4, 5) := by
  refine edgesCross_of_orientedSide_signs
    (figDiffColor_adj_iff.mpr (by decide)) (figDiffColor_adj_iff.mpr (by decide)) (by decide) ?_ ?_
  · simp only [figDiffColor_pos_eq, figDiffColorPos, orientedSide_pt2]; norm_num
  · simp only [figDiffColor_pos_eq, figDiffColorPos, orientedSide_pt2]; norm_num

private lemma figDiffColor_cross_02_35 :
    figDiffColor.EdgesCross s((0 : Fin 6), 2) s(3, 5) := by
  refine edgesCross_of_orientedSide_signs
    (figDiffColor_adj_iff.mpr (by decide)) (figDiffColor_adj_iff.mpr (by decide)) (by decide) ?_ ?_
  · simp only [figDiffColor_pos_eq, figDiffColorPos, orientedSide_pt2]; norm_num
  · simp only [figDiffColor_pos_eq, figDiffColorPos, orientedSide_pt2]; norm_num

private lemma figDiffColor_cross_12_45 :
    figDiffColor.EdgesCross s((1 : Fin 6), 2) s(4, 5) := by
  refine edgesCross_of_orientedSide_signs
    (figDiffColor_adj_iff.mpr (by decide)) (figDiffColor_adj_iff.mpr (by decide)) (by decide) ?_ ?_
  · simp only [figDiffColor_pos_eq, figDiffColorPos, orientedSide_pt2]; norm_num
  · simp only [figDiffColor_pos_eq, figDiffColorPos, orientedSide_pt2]; norm_num

private lemma figDiffColor_not_cross_35_45 :
    ¬ figDiffColor.EdgesCross s((3 : Fin 6), 5) s(4, 5) := by
  intro hc
  exact edgesCross_disjoint hc 5 ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

private lemma figDiffColor_not_cross_02_45 :
    ¬ figDiffColor.EdgesCross s((0 : Fin 6), 2) s(4, 5) := by
  intro hc
  have hneg := orientedSide_mul_neg_of_edgesCross hc
  have hpos : 0 < orientedSide (figDiffColor.pos 0) (figDiffColor.pos 2) (figDiffColor.pos 4) *
      orientedSide (figDiffColor.pos 0) (figDiffColor.pos 2) (figDiffColor.pos 5) := by
    simp only [figDiffColor_pos_eq, figDiffColorPos, orientedSide_pt2]; norm_num
  linarith

private lemma figDiffColor_not_cross_12_35 :
    ¬ figDiffColor.EdgesCross s((1 : Fin 6), 2) s(3, 5) := by
  intro hc
  have hneg := orientedSide_mul_neg_of_edgesCross hc
  have hpos : 0 < orientedSide (figDiffColor.pos 1) (figDiffColor.pos 2) (figDiffColor.pos 3) *
      orientedSide (figDiffColor.pos 1) (figDiffColor.pos 2) (figDiffColor.pos 5) := by
    simp only [figDiffColor_pos_eq, figDiffColorPos, orientedSide_pt2]; norm_num
  linarith

private lemma figDiffColor_edge_cases {u v : Fin 6} (h : figDiffColor.graph.Adj u v) :
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨
      s(u, v) = s(3, 5) ∨ s(u, v) = s(4, 5) := by
  rw [figDiffColor_adj_iff] at h
  revert h
  fin_cases u <;> fin_cases v <;> decide

/-- The pseudo-geochromatic number of `figDiffColor` is `5`. -/
theorem figDiffColor_pseudoGeochromaticNumber :
    figDiffColor.pseudoGeochromaticNumber = 5 := by
  refine le_antisymm ?_ ?_
  · let c : Fin 6 → Fin 5
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 4
      | 4 => 4
      | 5 => 3
    have hc : figDiffColor.IsPseudoGeoColoring c := by
      rw [isPseudoGeoColoring_def]
      refine ⟨fun u v hadj ↦ ?_, fun e₁ e₂ hcr u v hu hv ↦ ?_⟩
      · rw [figDiffColor_adj_iff] at hadj
        revert hadj
        fin_cases u <;> fin_cases v <;> decide +revert
      · rcases edgesCross_iff.mp hcr with ⟨a, b, x, y, rfl, rfl, hab, hxy, _, _⟩
        have ha_cases := figDiffColor_edge_cases hab
        have hx_cases := figDiffColor_edge_cases hxy
        have hnot_share : ∀ {p q r : Fin 6}, ¬ figDiffColor.EdgesCross s(p, q) s(p, r) := by
          intro p q r hcr'
          exact edgesCross_disjoint hcr' p ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        have hnot_share_r : ∀ {p q r : Fin 6}, ¬ figDiffColor.EdgesCross s(q, p) s(r, p) := by
          intro p q r hcr'
          exact edgesCross_disjoint hcr' p ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
        have hnot_share_lr : ∀ {p q r : Fin 6}, ¬ figDiffColor.EdgesCross s(p, q) s(r, p) := by
          intro p q r hcr'
          exact edgesCross_disjoint hcr' p ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
        have hnot_share_rl : ∀ {p q r : Fin 6}, ¬ figDiffColor.EdgesCross s(q, p) s(p, r) := by
          intro p q r hcr'
          exact edgesCross_disjoint hcr' p ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
        rcases ha_cases with h1 | h1 | h1 | h1 | h1 <;>
        rcases hx_cases with h2 | h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hcr <;>
        rw [h1] at hu <;>
        rw [h2] at hv
        · exact absurd hcr (figDiffColor.edgesCross_irrefl _)
        · exact absurd hcr hnot_share_rl
        · exact absurd hcr hnot_share
        · rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide +revert
        · rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide +revert
        · exact absurd hcr hnot_share_lr
        · exact absurd hcr (figDiffColor.edgesCross_irrefl _)
        · exact absurd hcr hnot_share_r
        · exact absurd hcr figDiffColor_not_cross_12_35
        · rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide +revert
        · exact absurd hcr hnot_share
        · exact absurd hcr hnot_share_r
        · exact absurd hcr (figDiffColor.edgesCross_irrefl _)
        · rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide +revert
        · exact absurd hcr figDiffColor_not_cross_02_45
        · rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide +revert
        · exact absurd (edgesCross_symm hcr) figDiffColor_not_cross_12_35
        · rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide +revert
        · exact absurd hcr (figDiffColor.edgesCross_irrefl _)
        · exact absurd hcr figDiffColor_not_cross_35_45
        · rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide +revert
        · rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide +revert
        · exact absurd (edgesCross_symm hcr) figDiffColor_not_cross_02_45
        · exact absurd (edgesCross_symm hcr) figDiffColor_not_cross_35_45
        · exact absurd hcr (figDiffColor.edgesCross_irrefl _)
    have hcol : figDiffColor.PseudoGeoColorable 5 := by
      rw [pseudoGeoColorable_def]
      exact ⟨c, hc⟩
    exact hcol.pseudoGeochromaticNumber_le
  · rw [le_pseudoGeochromaticNumber_iff]
    intro m hm
    rw [pseudoGeoColorable_def] at hm
    rcases hm with ⟨c, hc⟩
    rw [isPseudoGeoColoring_def] at hc
    rcases hc with ⟨hadj, hcr⟩
    have h01 : c 0 ≠ c 1 := hadj (figDiffColor_adj_iff.mpr (by decide))
    have h02 : c 0 ≠ c 2 := hadj (figDiffColor_adj_iff.mpr (by decide))
    have h12 : c 1 ≠ c 2 := hadj (figDiffColor_adj_iff.mpr (by decide))
    have h35 : c 3 ≠ c 5 := hadj (figDiffColor_adj_iff.mpr (by decide))
    have h03 : c 0 ≠ c 3 :=
      hcr figDiffColor_cross_01_35 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have h05 : c 0 ≠ c 5 :=
      hcr figDiffColor_cross_01_35 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have h13 : c 1 ≠ c 3 :=
      hcr figDiffColor_cross_01_35 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    have h15 : c 1 ≠ c 5 :=
      hcr figDiffColor_cross_01_35 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
    have h23 : c 2 ≠ c 3 :=
      hcr figDiffColor_cross_02_35 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    have h25 : c 2 ≠ c 5 :=
      hcr figDiffColor_cross_02_35 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
    let emb : Fin 5 → Fin 6
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 3
      | 4 => 5
    have hinj : Injective (c ∘ emb) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [emb]
    have hle := Fintype.card_le_of_injective (c ∘ emb) hinj
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    exact_mod_cast hle

/-- The geochromatic number of `figDiffColor` is `6`. -/
theorem figDiffColor_geochromaticNumber :
    figDiffColor.geochromaticNumber = 6 := by
  refine le_antisymm (geochromaticNumber_le_of_fin figDiffColor) ?_
  rw [le_geochromaticNumber_iff]
  intro m hm
  rw [geoColorable_def] at hm
  rcases hm with ⟨Kbar, _, ⟨f⟩⟩
  have h01 : f 0 ≠ f 1 := f.ne_of_adj (figDiffColor_adj_iff.mpr (by decide))
  have h02 : f 0 ≠ f 2 := f.ne_of_adj (figDiffColor_adj_iff.mpr (by decide))
  have h12 : f 1 ≠ f 2 := f.ne_of_adj (figDiffColor_adj_iff.mpr (by decide))
  have h35 : f 3 ≠ f 5 := f.ne_of_adj (figDiffColor_adj_iff.mpr (by decide))
  have h45 : f 4 ≠ f 5 := f.ne_of_adj (figDiffColor_adj_iff.mpr (by decide))
  have h03 : f 0 ≠ f 3 :=
    f.ne_of_edgesCross figDiffColor_cross_01_35 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  have h04 : f 0 ≠ f 4 :=
    f.ne_of_edgesCross figDiffColor_cross_01_45 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  have h05 : f 0 ≠ f 5 :=
    f.ne_of_edgesCross figDiffColor_cross_01_35 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  have h13 : f 1 ≠ f 3 :=
    f.ne_of_edgesCross figDiffColor_cross_01_35 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have h14 : f 1 ≠ f 4 :=
    f.ne_of_edgesCross figDiffColor_cross_01_45 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have h15 : f 1 ≠ f 5 :=
    f.ne_of_edgesCross figDiffColor_cross_01_35 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
  have h23 : f 2 ≠ f 3 :=
    f.ne_of_edgesCross figDiffColor_cross_02_35 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have h24 : f 2 ≠ f 4 :=
    f.ne_of_edgesCross figDiffColor_cross_12_45 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have h25 : f 2 ≠ f 5 :=
    f.ne_of_edgesCross figDiffColor_cross_02_35 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
  have hadj01 : figDiffColor.graph.Adj 0 1 := figDiffColor_adj_iff.mpr (by decide)
  have hadj12 : figDiffColor.graph.Adj 1 2 := figDiffColor_adj_iff.mpr (by decide)
  have hadj20 : figDiffColor.graph.Adj 2 0 := figDiffColor_adj_iff.mpr (by decide)
  let cyc : figDiffColor.graph.Walk 0 0 :=
    SimpleGraph.Walk.cons hadj01
      (SimpleGraph.Walk.cons hadj12 (SimpleGraph.Walk.cons hadj20 SimpleGraph.Walk.nil))
  have hcyc_odd : Odd cyc.length := ⟨1, by simp [cyc]⟩
  have h34 : f 3 ≠ f 4 := by
    refine f.ne_of_two_path_crossed_odd_closedWalk (z := 5) (a := 0) hcyc_odd ?_
    intro e' he'
    simp only [cyc, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · exact Or.inl figDiffColor_cross_01_35
    · refine Or.inr ?_
      rw [Sym2.eq_swap (a := (5 : Fin 6)) (b := 4)]
      exact figDiffColor_cross_12_45
    · rw [Sym2.eq_swap (a := (2 : Fin 6)) (b := 0)]
      exact Or.inl figDiffColor_cross_02_35
  have hinj : Injective f := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  exact_mod_cast hle

/-! ### Repaired gap witness family for $X(\overline{G}) - X'(\overline{G}) = n$ -/

private def gapBlock (n : ℕ) (u : Fin (4 * n + 4)) : ℕ :=
  u.val % (n + 1)

private def gapQuad (n : ℕ) (u : Fin (4 * n + 4)) : ℕ :=
  u.val / (n + 1)

private lemma gapBlock_lt (n : ℕ) (u : Fin (4 * n + 4)) : gapBlock n u < n + 1 :=
  Nat.mod_lt u.val (by omega)

private lemma gapQuad_lt_four (n : ℕ) (u : Fin (4 * n + 4)) : gapQuad n u < 4 := by
  dsimp [gapQuad]
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by have := u.isLt; omega)

private lemma gap_val_decomp {n : ℕ} (u : Fin (4 * n + 4)) :
    (n + 1) * gapQuad n u + gapBlock n u = u.val :=
  Nat.div_add_mod u.val (n + 1)

private def gVertex (n q k : ℕ) (hq : q < 4) (hk : k < n + 1) : Fin (4 * n + 4) :=
  ⟨(n + 1) * q + k, by nlinarith⟩

@[simp]
private lemma gapBlock_gVertex (n q k : ℕ) (hq : q < 4) (hk : k < n + 1) :
    gapBlock n (gVertex n q k hq hk) = k := by
  dsimp [gapBlock, gVertex]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

@[simp]
private lemma gapQuad_gVertex (n q k : ℕ) (hq : q < 4) (hk : k < n + 1) :
    gapQuad n (gVertex n q k hq hk) = q := by
  dsimp [gapQuad, gVertex]
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]

private def gapWitnessAdj (n : ℕ) (u v : Fin (4 * n + 4)) : Prop :=
  u ≠ v ∧ gapBlock n u = gapBlock n v ∧
    (gapBlock n u = 0 ∨ ¬ ((gapQuad n u = 1 ∧ gapQuad n v = 3) ∨
      (gapQuad n u = 3 ∧ gapQuad n v = 1)))

/-- Convex geometric graph on `4 * n + 4` vertices witnessing
$X(\overline{G}) - X'(\overline{G}) = n$ for every `n : ℕ`. Block `0`
(`{0, n+1, 2n+2, 3n+3}`) induces a convex $K_4$, and each block `k` (`1 ≤ k ≤ n`) induces
$K_4 - \{x_k, y_k\}$ on `{k, n+1+k, 2n+2+k, 3n+3+k}` where `x_k = (n+1)+k` and
`y_k = 3(n+1)+k`. -/
noncomputable def gapWitnessGraph (n : ℕ) : GeometricGraph (Fin (4 * n + 4)) where
  graph :=
    { Adj := gapWitnessAdj n
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨hne, hblk, h0 | hnot⟩
        · exact ⟨hne.symm, hblk.symm, Or.inl (hblk.symm.trans h0)⟩
        · refine ⟨hne.symm, hblk.symm, Or.inr ?_⟩
          tauto⟩
      loopless := ⟨fun u h ↦ h.1 rfl⟩ }
  pos := (convexClique (4 * n + 4)).pos
  generalPosition := (convexClique (4 * n + 4)).generalPosition

@[simp]
private lemma gapWitnessGraph_adj_iff {n : ℕ} {u v : Fin (4 * n + 4)} :
    (gapWitnessGraph n).graph.Adj u v ↔ gapWitnessAdj n u v := Iff.rfl

private lemma gapWitnessGraph_pos_eq (n : ℕ) :
    (gapWitnessGraph n).pos = (convexClique (4 * n + 4)).pos := rfl

private lemma gapWitnessGraph_edgesCross_of_lt {n : ℕ} {a b c d : Fin (4 * n + 4)}
    (hab : (gapWitnessGraph n).graph.Adj a b) (hcd : (gapWitnessGraph n).graph.Adj c d)
    (ha : a < b) (hc : c < d) (hac : a < c) (hcb : c < b) (hbd : b < d) :
    (gapWitnessGraph n).EdgesCross s(a, b) s(c, d) := by
  have hcv : (convexClique (4 * n + 4)).EdgesCross s(a, b) s(c, d) :=
    (convexClique_edgesCross_iff ha hc hac).mpr ⟨hac, hcb, hbd⟩
  rcases edgesCross_mk_iff.mp hcv with ⟨_, _, hne, hinter⟩
  rw [← gapWitnessGraph_pos_eq n] at hinter
  exact edgesCross_mk_iff.mpr ⟨hab, hcd, hne, hinter⟩

private lemma gapWitnessGraph_edgesCross_interleaved {n : ℕ} {e₁ e₂ : Sym2 (Fin (4 * n + 4))}
    (hc : (gapWitnessGraph n).EdgesCross e₁ e₂) : Sym2.IsInterleaved e₁ e₂ := by
  rcases edgesCross_iff.mp hc with ⟨u, v, x, y, rfl, rfl, huv, hxy, hne, hinter⟩
  rw [gapWitnessGraph_pos_eq n] at hinter
  have huv_top : (convexClique (4 * n + 4)).graph.Adj u v := by
    rw [convexClique_graph, SimpleGraph.top_adj]
    exact (gapWitnessGraph n).graph.ne_of_adj huv
  have hxy_top : (convexClique (4 * n + 4)).graph.Adj x y := by
    rw [convexClique_graph, SimpleGraph.top_adj]
    exact (gapWitnessGraph n).graph.ne_of_adj hxy
  have hcv : (convexClique (4 * n + 4)).EdgesCross s(u, v) s(x, y) :=
    edgesCross_mk_iff.mpr ⟨huv_top, hxy_top, hne, hinter⟩
  exact convexClique_edgesCross_iff_isInterleaved.mp hcv

private lemma gapWitnessGraph_no_same_block_cross_ord {n : ℕ} {u v x y : Fin (4 * n + 4)}
    (hc : (gapWitnessGraph n).EdgesCross s(u, v) s(x, y))
    (huv_lt : u < v) (hxy_lt : x < y)
    (hpos : 0 < gapBlock n u) (hsame : gapBlock n u = gapBlock n x) : False := by
  rcases edgesCross_mk_iff.mp hc with ⟨huv, hxy, _, _⟩
  rw [gapWitnessGraph_adj_iff] at huv hxy
  have hbuv : gapBlock n u = gapBlock n v := huv.2.1
  have hbxy : gapBlock n x = gapBlock n y := hxy.2.1
  have hnot1 : ¬ ((gapQuad n u = 1 ∧ gapQuad n v = 3) ∨ (gapQuad n u = 3 ∧ gapQuad n v = 1)) := by
    rcases huv.2.2 with h0 | hn0
    · omega
    · exact hn0
  have hnot2 : ¬ ((gapQuad n x = 1 ∧ gapQuad n y = 3) ∨ (gapQuad n x = 3 ∧ gapQuad n y = 1)) := by
    rcases hxy.2.2 with h0 | hn0
    · omega
    · exact hn0
  have hint : Sym2.IsInterleaved s(u, v) s(x, y) := gapWitnessGraph_edgesCross_interleaved hc
  have hqu := gapQuad_lt_four n u
  have hqv := gapQuad_lt_four n v
  have hqx := gapQuad_lt_four n x
  have hqy := gapQuad_lt_four n y
  have hdu := gap_val_decomp u
  have hdv := gap_val_decomp v
  have hdx := gap_val_decomp x
  have hdy := gap_val_decomp y
  rw [Sym2.isInterleaved_mk_iff_of_lt huv_lt hxy_lt] at hint
  rcases hint with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hv1 : u.val < x.val := h1
    have hv2 : x.val < v.val := h2
    have hv3 : v.val < y.val := h3
    have hq1 : gapQuad n u < gapQuad n x := by nlinarith
    have hq2 : gapQuad n x < gapQuad n v := by nlinarith
    have hq3 : gapQuad n v < gapQuad n y := by nlinarith
    omega
  · have hv1 : x.val < u.val := h1
    have hv2 : u.val < y.val := h2
    have hv3 : y.val < v.val := h3
    have hq1 : gapQuad n x < gapQuad n u := by nlinarith
    have hq2 : gapQuad n u < gapQuad n y := by nlinarith
    have hq3 : gapQuad n y < gapQuad n v := by nlinarith
    omega

private lemma gapWitnessGraph_no_same_block_cross {n : ℕ} {u v x y : Fin (4 * n + 4)}
    (hc : (gapWitnessGraph n).EdgesCross s(u, v) s(x, y))
    (hpos : 0 < gapBlock n u) (hsame : gapBlock n u = gapBlock n x) : False := by
  rcases edgesCross_mk_iff.mp hc with ⟨huv, hxy, _, _⟩
  rw [gapWitnessGraph_adj_iff] at huv hxy
  have hbuv : gapBlock n u = gapBlock n v := huv.2.1
  have hbxy : gapBlock n x = gapBlock n y := hxy.2.1
  rcases lt_or_gt_of_ne huv.1 with huv_lt | hvu_lt <;>
  rcases lt_or_gt_of_ne hxy.1 with hxy_lt | hyx_lt
  · exact gapWitnessGraph_no_same_block_cross_ord hc huv_lt hxy_lt hpos hsame
  · rw [Sym2.eq_swap (a := x) (b := y)] at hc
    exact gapWitnessGraph_no_same_block_cross_ord hc huv_lt hyx_lt hpos (hsame.trans hbxy)
  · rw [Sym2.eq_swap (a := u) (b := v)] at hc
    exact gapWitnessGraph_no_same_block_cross_ord hc hvu_lt hxy_lt (hbuv ▸ hpos)
      (hbuv.symm.trans hsame)
  · rw [Sym2.eq_swap (a := u) (b := v), Sym2.eq_swap (a := x) (b := y)] at hc
    exact gapWitnessGraph_no_same_block_cross_ord hc hvu_lt hyx_lt (hbuv ▸ hpos)
      (hbuv.symm.trans (hsame.trans hbxy))

private lemma gapWitnessGraph_diff_block_cross {n : ℕ} {u v : Fin (4 * n + 4)}
    (hblk_lt : gapBlock n u < gapBlock n v) :
    ∃ e₁ e₂ : Sym2 (Fin (4 * n + 4)),
      (gapWitnessGraph n).EdgesCross e₁ e₂ ∧ u ∈ e₁ ∧ v ∈ e₂ := by
  set ku := gapBlock n u
  set kv := gapBlock n v
  set qu := gapQuad n u
  set qv := gapQuad n v
  have hku_lt : ku < n + 1 := gapBlock_lt n u
  have hkv_lt : kv < n + 1 := gapBlock_lt n v
  have hqu_lt : qu < 4 := gapQuad_lt_four n u
  have hqv_lt : qv < 4 := gapQuad_lt_four n v
  have hu_eq : u = gVertex n qu ku hqu_lt hku_lt := Fin.ext (gap_val_decomp u).symm
  have hv_eq : v = gVertex n qv kv hqv_lt hkv_lt := Fin.ext (gap_val_decomp v).symm
  have hmk_adj : ∀ (p r k : ℕ) (hp : p < 4) (hr : r < 4) (hk : k < n + 1),
      p < r → ¬ (p = 1 ∧ r = 3) →
      (gapWitnessGraph n).graph.Adj (gVertex n p k hp hk) (gVertex n r k hr hk) := by
    intro p r k hp hr hk hpr hnot13
    rw [gapWitnessGraph_adj_iff]
    refine ⟨fun heq ↦ ?_, by simp, Or.inr ?_⟩
    · have := congrArg (gapQuad n) heq
      simp at this
      omega
    · simp only [gapQuad_gVertex]
      rintro (⟨hp1, hr3⟩ | ⟨hp3, hr1⟩)
      · exact hnot13 ⟨hp1, hr3⟩
      · omega
  have hcross_ord1 : ∀ (a₁ a₂ b₁ b₂ : ℕ) (ha₁ : a₁ < 4) (ha₂ : a₂ < 4)
      (hb₁ : b₁ < 4) (hb₂ : b₂ < 4),
      a₁ < a₂ → b₁ < b₂ → ¬ (a₁ = 1 ∧ a₂ = 3) → ¬ (b₁ = 1 ∧ b₂ = 3) →
      a₁ ≤ b₁ → b₁ < a₂ → a₂ ≤ b₂ →
      (gapWitnessGraph n).EdgesCross
        s(gVertex n a₁ ku ha₁ hku_lt, gVertex n a₂ ku ha₂ hku_lt)
        s(gVertex n b₁ kv hb₁ hkv_lt, gVertex n b₂ kv hb₂ hkv_lt) := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ ha hb hna hnb h1 h2 h3
    refine gapWitnessGraph_edgesCross_of_lt
      (hmk_adj a₁ a₂ ku ha₁ ha₂ hku_lt ha hna)
      (hmk_adj b₁ b₂ kv hb₁ hb₂ hkv_lt hb hnb) ?_ ?_ ?_ ?_ ?_
    · exact Fin.lt_def.mpr (by dsimp [gVertex]; nlinarith)
    · exact Fin.lt_def.mpr (by dsimp [gVertex]; nlinarith)
    · exact Fin.lt_def.mpr (by dsimp [gVertex]; nlinarith)
    · exact Fin.lt_def.mpr (by dsimp [gVertex]; nlinarith)
    · exact Fin.lt_def.mpr (by dsimp [gVertex]; nlinarith)
  have hcross_ord2 : ∀ (a₁ a₂ b₁ b₂ : ℕ) (ha₁ : a₁ < 4) (ha₂ : a₂ < 4)
      (hb₁ : b₁ < 4) (hb₂ : b₂ < 4),
      a₁ < a₂ → b₁ < b₂ → ¬ (a₁ = 1 ∧ a₂ = 3) → ¬ (b₁ = 1 ∧ b₂ = 3) →
      b₁ < a₁ → a₁ ≤ b₂ → b₂ < a₂ →
      (gapWitnessGraph n).EdgesCross
        s(gVertex n a₁ ku ha₁ hku_lt, gVertex n a₂ ku ha₂ hku_lt)
        s(gVertex n b₁ kv hb₁ hkv_lt, gVertex n b₂ kv hb₂ hkv_lt) := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ ha hb hna hnb h1 h2 h3
    refine edgesCross_symm (gapWitnessGraph_edgesCross_of_lt
      (hmk_adj b₁ b₂ kv hb₁ hb₂ hkv_lt hb hnb)
      (hmk_adj a₁ a₂ ku ha₁ ha₂ hku_lt ha hna) ?_ ?_ ?_ ?_ ?_)
    · exact Fin.lt_def.mpr (by dsimp [gVertex]; nlinarith)
    · exact Fin.lt_def.mpr (by dsimp [gVertex]; nlinarith)
    · exact Fin.lt_def.mpr (by dsimp [gVertex]; nlinarith)
    · exact Fin.lt_def.mpr (by dsimp [gVertex]; nlinarith)
    · exact Fin.lt_def.mpr (by dsimp [gVertex]; nlinarith)
  have hmem_l : ∀ (p q r k : ℕ) (hp : p < 4) (hq : q < 4) (hr : r < 4) (hk : k < n + 1),
      p = q → gVertex n p k hp hk ∈ s(gVertex n q k hq hk, gVertex n r k hr hk) := by
    intro p q r k hp hq hr hk hpq
    subst hpq
    exact Sym2.mem_mk_left _ _
  have hmem_r : ∀ (p q r k : ℕ) (hp : p < 4) (hq : q < 4) (hr : r < 4) (hk : k < n + 1),
      p = r → gVertex n p k hp hk ∈ s(gVertex n q k hq hk, gVertex n r k hr hk) := by
    intro p q r k hp hq hr hk hpr
    subst hpr
    exact Sym2.mem_mk_right _ _
  rw [hu_eq, hv_eq]
  have hqu_cases : qu = 0 ∨ qu = 1 ∨ qu = 2 ∨ qu = 3 := by omega
  have hqv_cases : qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 := by omega
  rcases hqu_cases with hqu_eq | hqu_eq | hqu_eq | hqu_eq <;>
  rcases hqv_cases with hqv_eq | hqv_eq | hqv_eq | hqv_eq
  -- `qu = 0`
  · exact ⟨_, _, hcross_ord1 0 1 0 1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_l _ _ _ _ _ _ _ _ hqu_eq, hmem_l _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord1 0 1 0 1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_l _ _ _ _ _ _ _ _ hqu_eq, hmem_r _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord1 0 2 0 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_l _ _ _ _ _ _ _ _ hqu_eq, hmem_r _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord1 0 3 0 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_l _ _ _ _ _ _ _ _ hqu_eq, hmem_r _ _ _ _ _ _ _ _ hqv_eq⟩
  -- `qu = 1`
  · exact ⟨_, _, hcross_ord1 0 1 0 1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_r _ _ _ _ _ _ _ _ hqu_eq, hmem_l _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord1 1 2 1 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_l _ _ _ _ _ _ _ _ hqu_eq, hmem_l _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord1 1 2 1 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_l _ _ _ _ _ _ _ _ hqu_eq, hmem_r _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord1 0 1 0 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_r _ _ _ _ _ _ _ _ hqu_eq, hmem_r _ _ _ _ _ _ _ _ hqv_eq⟩
  -- `qu = 2`
  · exact ⟨_, _, hcross_ord1 0 2 0 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_r _ _ _ _ _ _ _ _ hqu_eq, hmem_l _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord1 1 2 1 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_r _ _ _ _ _ _ _ _ hqu_eq, hmem_l _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord1 1 2 1 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_r _ _ _ _ _ _ _ _ hqu_eq, hmem_r _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord1 2 3 2 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_l _ _ _ _ _ _ _ _ hqu_eq, hmem_r _ _ _ _ _ _ _ _ hqv_eq⟩
  -- `qu = 3`
  · exact ⟨_, _, hcross_ord1 0 3 0 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_r _ _ _ _ _ _ _ _ hqu_eq, hmem_l _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord2 2 3 1 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_r _ _ _ _ _ _ _ _ hqu_eq, hmem_l _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord1 2 3 2 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_r _ _ _ _ _ _ _ _ hqu_eq, hmem_l _ _ _ _ _ _ _ _ hqv_eq⟩
  · exact ⟨_, _, hcross_ord1 2 3 2 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hmem_r _ _ _ _ _ _ _ _ hqu_eq, hmem_r _ _ _ _ _ _ _ _ hqv_eq⟩

private lemma gapWitnessGraph_pair_separated {n : ℕ} {u v : Fin (4 * n + 4)}
    (hne : u ≠ v)
    (hnot_xy : ¬ (0 < gapBlock n u ∧ gapBlock n u = gapBlock n v ∧
      ((gapQuad n u = 1 ∧ gapQuad n v = 3) ∨ (gapQuad n u = 3 ∧ gapQuad n v = 1)))) :
    (gapWitnessGraph n).graph.Adj u v ∨
      ∃ e₁ e₂ : Sym2 (Fin (4 * n + 4)),
        (gapWitnessGraph n).EdgesCross e₁ e₂ ∧ u ∈ e₁ ∧ v ∈ e₂ := by
  by_cases hsame : gapBlock n u = gapBlock n v
  · refine Or.inl ?_
    rw [gapWitnessGraph_adj_iff]
    refine ⟨hne, hsame, ?_⟩
    by_cases h0 : gapBlock n u = 0
    · exact Or.inl h0
    · exact Or.inr fun h13 ↦ hnot_xy ⟨Nat.pos_of_ne_zero h0, hsame, h13⟩
  · rcases lt_or_gt_of_ne hsame with hlt | hgt
    · exact Or.inr (gapWitnessGraph_diff_block_cross hlt)
    · rcases gapWitnessGraph_diff_block_cross hgt with ⟨e₁, e₂, hcr, hv, hu⟩
      exact Or.inr ⟨e₂, e₁, edgesCross_symm hcr, hu, hv⟩

/-- For every `n : ℕ`, the pseudo-geochromatic number of `gapWitnessGraph n` is `3 * n + 4`. -/
theorem gapWitnessGraph_pseudoGeochromaticNumber (n : ℕ) :
    (gapWitnessGraph n).pseudoGeochromaticNumber = 3 * n + 4 := by
  refine le_antisymm ?_ ?_
  · let c : Fin (4 * n + 4) → Fin (3 * n + 4) := fun u ↦
      if h : u.val < 3 * n + 4 then ⟨u.val, h⟩
      else ⟨u.val - 2 * (n + 1), by have := u.isLt; omega⟩
    have hc_eq_iff : ∀ {u v : Fin (4 * n + 4)}, c u = c v → u ≠ v →
        0 < gapBlock n u ∧ gapBlock n u = gapBlock n v ∧
          ((gapQuad n u = 1 ∧ gapQuad n v = 3) ∨ (gapQuad n u = 3 ∧ gapQuad n v = 1)) := by
      intro u v hcuv hne
      have hval : (c u).val = (c v).val := congrArg Fin.val hcuv
      by_cases hu : u.val < 3 * n + 4 <;> by_cases hv : v.val < 3 * n + 4
      · simp only [c, hu, hv, ↓reduceDIte] at hval
        exact absurd (Fin.ext hval) hne
      · simp only [c, hu, hv, ↓reduceDIte] at hval
        have hv_lt := v.isLt
        let k := v.val - 3 * (n + 1)
        have hk_pos : 0 < k := by dsimp [k]; omega
        have hk_lt : k < n + 1 := by dsimp [k]; omega
        have hu_eq : u = gVertex n 1 k (by omega) hk_lt :=
          Fin.ext (by dsimp [gVertex, k]; omega)
        have hv_eq : v = gVertex n 3 k (by omega) hk_lt :=
          Fin.ext (by dsimp [gVertex, k]; omega)
        have hbu : gapBlock n u = k := by rw [hu_eq, gapBlock_gVertex]
        have hbv : gapBlock n v = k := by rw [hv_eq, gapBlock_gVertex]
        have hqu : gapQuad n u = 1 := by rw [hu_eq, gapQuad_gVertex]
        have hqv : gapQuad n v = 3 := by rw [hv_eq, gapQuad_gVertex]
        exact ⟨hbu ▸ hk_pos, hbu.trans hbv.symm, Or.inl ⟨hqu, hqv⟩⟩
      · simp only [c, hu, hv, ↓reduceDIte] at hval
        have hu_lt := u.isLt
        let k := u.val - 3 * (n + 1)
        have hk_pos : 0 < k := by dsimp [k]; omega
        have hk_lt : k < n + 1 := by dsimp [k]; omega
        have hu_eq : u = gVertex n 3 k (by omega) hk_lt :=
          Fin.ext (by dsimp [gVertex, k]; omega)
        have hv_eq : v = gVertex n 1 k (by omega) hk_lt :=
          Fin.ext (by dsimp [gVertex, k]; omega)
        have hbu : gapBlock n u = k := by rw [hu_eq, gapBlock_gVertex]
        have hbv : gapBlock n v = k := by rw [hv_eq, gapBlock_gVertex]
        have hqu : gapQuad n u = 3 := by rw [hu_eq, gapQuad_gVertex]
        have hqv : gapQuad n v = 1 := by rw [hv_eq, gapQuad_gVertex]
        exact ⟨hbu ▸ hk_pos, hbu.trans hbv.symm, Or.inr ⟨hqu, hqv⟩⟩
      · simp only [c, hu, hv, ↓reduceDIte] at hval
        have hu_lt := u.isLt
        have hv_lt := v.isLt
        exact absurd (Fin.ext (by omega)) hne
    have hps : (gapWitnessGraph n).IsPseudoGeoColoring c := by
      rw [isPseudoGeoColoring_def]
      refine ⟨fun u v hadj hcuv ↦ ?_, fun e₁ e₂ hcr u v hu hv hcuv ↦ ?_⟩
      · rw [gapWitnessGraph_adj_iff] at hadj
        rcases hc_eq_iff hcuv hadj.1 with ⟨hpos, _, h13⟩
        rcases hadj.2.2 with h0 | hn13
        · omega
        · exact hn13 h13
      · have hne : u ≠ v := fun heq ↦ edgesCross_disjoint hcr u ⟨hu, heq ▸ hv⟩
        rcases hc_eq_iff hcuv hne with ⟨hpos, hsame, _⟩
        rcases edgesCross_iff.mp hcr with ⟨a, b, x, y, rfl, rfl, hab, hxy, hne_e, hinter⟩
        have hcr_mk : (gapWitnessGraph n).EdgesCross s(a, b) s(x, y) :=
          edgesCross_mk_iff.mpr ⟨hab, hxy, hne_e, hinter⟩
        rw [gapWitnessGraph_adj_iff] at hab hxy
        have hba : gapBlock n a = gapBlock n u := by
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · rfl
          · exact hab.2.1
        have hbx : gapBlock n x = gapBlock n v := by
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · rfl
          · exact hxy.2.1
        exact gapWitnessGraph_no_same_block_cross hcr_mk (by omega) (by omega)
    have hcol : (gapWitnessGraph n).PseudoGeoColorable (3 * n + 4) := by
      rw [pseudoGeoColorable_def]
      exact ⟨c, hps⟩
    exact_mod_cast hcol.pseudoGeochromaticNumber_le
  · rw [le_pseudoGeochromaticNumber_iff]
    intro m hm
    rw [pseudoGeoColorable_def] at hm
    rcases hm with ⟨c, hc⟩
    rw [isPseudoGeoColoring_def] at hc
    rcases hc with ⟨hadj, hcr⟩
    let emb : Fin (3 * n + 4) → Fin (4 * n + 4) := fun a ↦ ⟨a.val, by have := a.isLt; omega⟩
    have hinj : Injective (c ∘ emb) := by
      intro a b hab
      by_contra hne
      let ua := emb a
      let ub := emb b
      have hua_ne : ua ≠ ub := fun h ↦
        hne (Fin.ext (by simpa [ua, ub, emb] using congrArg Fin.val h))
      have hnot_xy : ¬ (0 < gapBlock n ua ∧ gapBlock n ua = gapBlock n ub ∧
          ((gapQuad n ua = 1 ∧ gapQuad n ub = 3) ∨ (gapQuad n ua = 3 ∧ gapQuad n ub = 1))) := by
        rintro ⟨hpos, hsame, ⟨_, hqb3⟩ | ⟨hqa3, _⟩⟩
        · have hdb := gap_val_decomp ub
          have hb_lt : ub.val < 3 * n + 4 := b.isLt
          nlinarith
        · have hda := gap_val_decomp ua
          have ha_lt : ua.val < 3 * n + 4 := a.isLt
          nlinarith
      rcases gapWitnessGraph_pair_separated hua_ne hnot_xy with huv_adj | ⟨e₁, e₂, he_cr, hua, hub⟩
      · exact hadj huv_adj hab
      · exact hcr he_cr hua hub hab
    have hle := Fintype.card_le_of_injective (c ∘ emb) hinj
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    exact_mod_cast hle

/-- For every `n : ℕ`, the geochromatic number of `gapWitnessGraph n` is `4 * n + 4`. -/
theorem gapWitnessGraph_geochromaticNumber (n : ℕ) :
    (gapWitnessGraph n).geochromaticNumber = 4 * n + 4 := by
  refine le_antisymm ?_ ?_
  · exact_mod_cast geochromaticNumber_le_of_fin (gapWitnessGraph n)
  · rw [le_geochromaticNumber_iff]
    intro m hm
    rw [geoColorable_def] at hm
    rcases hm with ⟨Kbar, _, ⟨f⟩⟩
    have hinj : Injective f := by
      intro u v huv
      by_contra hne
      by_cases hxy : 0 < gapBlock n u ∧ gapBlock n u = gapBlock n v ∧
          ((gapQuad n u = 1 ∧ gapQuad n v = 3) ∨ (gapQuad n u = 3 ∧ gapQuad n v = 1))
      · rcases hxy with ⟨hk_pos, hblk, h13⟩
        let k := gapBlock n u
        have hk_lt : k < n + 1 := gapBlock_lt n u
        let v00 := gVertex n 0 0 (by omega) (by omega)
        let v10 := gVertex n 1 0 (by omega) (by omega)
        let v20 := gVertex n 2 0 (by omega) (by omega)
        let z := gVertex n 0 k (by omega) hk_lt
        let x := gVertex n 1 k (by omega) hk_lt
        let y := gVertex n 3 k (by omega) hk_lt
        have hadj_01 : (gapWitnessGraph n).graph.Adj v00 v10 := by
          rw [gapWitnessGraph_adj_iff]
          refine ⟨fun h ↦ ?_, by simp [v00, v10], Or.inl (by simp [v00])⟩
          have := congrArg (gapQuad n) h; simp [v00, v10] at this
        have hadj_12 : (gapWitnessGraph n).graph.Adj v10 v20 := by
          rw [gapWitnessGraph_adj_iff]
          refine ⟨fun h ↦ ?_, by simp [v10, v20], Or.inl (by simp [v10])⟩
          have := congrArg (gapQuad n) h; simp [v10, v20] at this
        have hadj_20 : (gapWitnessGraph n).graph.Adj v20 v00 := by
          rw [gapWitnessGraph_adj_iff]
          refine ⟨fun h ↦ ?_, by simp [v20, v00], Or.inl (by simp [v20])⟩
          have := congrArg (gapQuad n) h; simp [v20, v00] at this
        have hadj_xz : (gapWitnessGraph n).graph.Adj x z := by
          rw [gapWitnessGraph_adj_iff]
          refine ⟨fun h ↦ ?_, by simp [x, z], Or.inr (by simp [x, z])⟩
          have := congrArg (gapQuad n) h; simp [x, z] at this
        have hadj_zy : (gapWitnessGraph n).graph.Adj z y := by
          rw [gapWitnessGraph_adj_iff]
          refine ⟨fun h ↦ ?_, by simp [z, y], Or.inr (by simp [z, y])⟩
          have := congrArg (gapQuad n) h; simp [z, y] at this
        let cyc : (gapWitnessGraph n).graph.Walk v00 v00 :=
          SimpleGraph.Walk.cons hadj_01
            (SimpleGraph.Walk.cons hadj_12 (SimpleGraph.Walk.cons hadj_20 SimpleGraph.Walk.nil))
        have hcyc_odd : Odd cyc.length := ⟨1, by simp [cyc]⟩
        have hfx_ne_fy : f x ≠ f y := by
          refine f.ne_of_two_path_crossed_odd_closedWalk (z := z) hcyc_odd ?_
          intro e' he'
          simp only [cyc, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false] at he'
          rcases he' with rfl | rfl | rfl
          · refine Or.inl ?_
            rw [Sym2.eq_swap (a := x) (b := z)]
            refine gapWitnessGraph_edgesCross_of_lt hadj_01 hadj_xz.symm ?_ ?_ ?_ ?_ ?_
            · exact Fin.lt_def.mpr (by dsimp [v00, v10, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [z, x, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [v00, z, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [z, v10, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [v10, x, gVertex]; omega)
          · refine Or.inl ?_
            rw [Sym2.eq_swap (a := x) (b := z)]
            refine edgesCross_symm
              (gapWitnessGraph_edgesCross_of_lt hadj_xz.symm hadj_12 ?_ ?_ ?_ ?_ ?_)
            · exact Fin.lt_def.mpr (by dsimp [z, x, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [v10, v20, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [z, v10, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [v10, x, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [x, v20, gVertex]; omega)
          · refine Or.inr ?_
            rw [Sym2.eq_swap (a := v20) (b := v00)]
            refine gapWitnessGraph_edgesCross_of_lt hadj_20.symm hadj_zy ?_ ?_ ?_ ?_ ?_
            · exact Fin.lt_def.mpr (by dsimp [v00, v20, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [z, y, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [v00, z, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [z, v20, gVertex]; omega)
            · exact Fin.lt_def.mpr (by dsimp [v20, y, gVertex]; omega)
        rcases h13 with ⟨hqu1, hqv3⟩ | ⟨hqu3, hqv1⟩
        · have hu_eq : u = x := Fin.ext (by
            have hdu := gap_val_decomp u
            dsimp [x, gVertex, k]
            nlinarith)
          have hv_eq : v = y := Fin.ext (by
            have hdv := gap_val_decomp v
            dsimp [y, gVertex, k]
            nlinarith)
          exact hfx_ne_fy (hu_eq ▸ hv_eq ▸ huv)
        · have hu_eq : u = y := Fin.ext (by
            have hdu := gap_val_decomp u
            dsimp [y, gVertex, k]
            nlinarith)
          have hv_eq : v = x := Fin.ext (by
            have hdv := gap_val_decomp v
            dsimp [x, gVertex, k]
            nlinarith)
          exact hfx_ne_fy (hv_eq ▸ hu_eq ▸ huv.symm)
      · rcases gapWitnessGraph_pair_separated hne hxy with hadj | ⟨e₁, e₂, hcr, hu, hv⟩
        · exact f.ne_of_adj hadj huv
        · exact f.ne_of_edgesCross hcr hu hv huv
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    exact_mod_cast hle

/-- For every `n : ℕ`, there exists a finite geometric graph $\overline{G}$ with finite
geochromatic and pseudo-geochromatic numbers whose gap $X(\overline{G}) - X'(\overline{G})$ equals
$n$. -/
theorem exists_geochromaticNumber_sub_pseudoGeochromaticNumber_eq (n : ℕ) :
    ∃ (k : ℕ) (Gbar : GeometricGraph (Fin k)),
      Gbar.geochromaticNumber ≠ ⊤ ∧
        Gbar.pseudoGeochromaticNumber ≠ ⊤ ∧
        Gbar.geochromaticNumber - Gbar.pseudoGeochromaticNumber = n := by
  refine ⟨4 * n + 4, gapWitnessGraph n, ?_, ?_, ?_⟩
  · rw [gapWitnessGraph_geochromaticNumber]
    exact ENat.natCast_ne_top (4 * n + 4)
  · rw [gapWitnessGraph_pseudoGeochromaticNumber]
    exact ENat.natCast_ne_top (3 * n + 4)
  · rw [gapWitnessGraph_geochromaticNumber, gapWitnessGraph_pseudoGeochromaticNumber]
    have hsub : (4 * n + 4) - (3 * n + 4) = n := by omega
    exact_mod_cast hsub

/-! ### Counterexample to the $3m$-vertex convex family at $m = 3$ ($n = 2$) -/

private def figNewThmDir (m : ℕ) (u v : Fin (3 * m)) : Prop :=
  (u.val = 0 ∧ v.val = m) ∨ (u.val = m ∧ v.val = 2 * m) ∨ (u.val = 0 ∧ v.val = 2 * m) ∨
    (0 < u.val ∧ u.val < m ∧ (v.val = m + u.val ∨ v.val = 2 * m + u.val))

private def figNewThmAdj (m : ℕ) (u v : Fin (3 * m)) : Prop :=
  figNewThmDir m u v ∨ figNewThmDir m v u

private lemma figNewThmDir_irrefl {m : ℕ} (u : Fin (3 * m)) : ¬ figNewThmDir m u u := by
  have hu := u.isLt
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3 | h3⟩) <;> omega

/-- Convex geometric graph on `3 * m` vertices consisting of the base triangle `{0, m, 2 * m}` and
the length-2 paths `(m + i) - i - (2 * m + i)` for `1 ≤ i < m`. -/
noncomputable def figNewThm (m : ℕ) : GeometricGraph (Fin (3 * m)) where
  graph :=
    { Adj := figNewThmAdj m
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ h.elim (figNewThmDir_irrefl u) (figNewThmDir_irrefl u)⟩ }
  pos := (convexClique (3 * m)).pos
  generalPosition := (convexClique (3 * m)).generalPosition

private lemma figNewThm_pos_eq (m : ℕ) :
    (figNewThm m).pos = (convexClique (3 * m)).pos := rfl

private lemma figNewThm_adj_iff (m : ℕ) (u v : Fin (3 * m)) :
    (figNewThm m).graph.Adj u v ↔ figNewThmAdj m u v := Iff.rfl

private lemma figNewThm3_adj_iff (u v : Fin (3 * 3)) :
    (figNewThm 3).graph.Adj u v ↔
      s(u, v) = s(0, 3) ∨ s(u, v) = s(3, 6) ∨ s(u, v) = s(0, 6) ∨
      s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 7) ∨ s(u, v) = s(2, 5) ∨ s(u, v) = s(2, 8) := by
  rw [figNewThm_adj_iff]
  fin_cases u <;> fin_cases v <;> simp [figNewThmAdj, figNewThmDir]

private lemma figNewThm3_cross_iff {e₁ e₂ : Sym2 (Fin (3 * 3))} :
    (figNewThm 3).EdgesCross e₁ e₂ ↔
      (e₁ ∈ ({s(0, 3), s(3, 6), s(0, 6), s(1, 4), s(1, 7), s(2, 5), s(2, 8)} :
          Set (Sym2 (Fin (3 * 3)))) ∧
        e₂ ∈ ({s(0, 3), s(3, 6), s(0, 6), s(1, 4), s(1, 7), s(2, 5), s(2, 8)} :
          Set (Sym2 (Fin (3 * 3)))) ∧
        Sym2.IsInterleaved e₁ e₂) := by
  constructor
  · intro hc
    rcases edgesCross_iff.mp hc with ⟨u, v, x, y, rfl, rfl, huv, hxy, hne, hinter⟩
    rw [figNewThm_pos_eq 3] at hinter
    have huv_top : (convexClique (3 * 3)).graph.Adj u v := by
      rw [convexClique_graph, SimpleGraph.top_adj]
      exact (figNewThm 3).graph.ne_of_adj huv
    have hxy_top : (convexClique (3 * 3)).graph.Adj x y := by
      rw [convexClique_graph, SimpleGraph.top_adj]
      exact (figNewThm 3).graph.ne_of_adj hxy
    have hcv : (convexClique (3 * 3)).EdgesCross s(u, v) s(x, y) :=
      edgesCross_mk_iff.mpr ⟨huv_top, hxy_top, hne, hinter⟩
    exact ⟨(figNewThm3_adj_iff u v).mp huv, (figNewThm3_adj_iff x y).mp hxy,
      convexClique_edgesCross_iff_isInterleaved.mp hcv⟩
  · rintro ⟨he₁, he₂, hint⟩
    have hcv : (convexClique (3 * 3)).EdgesCross e₁ e₂ :=
      convexClique_edgesCross_iff_isInterleaved.mpr hint
    rcases edgesCross_iff.mp hcv with ⟨u, v, x, y, hu, hx, _, _, hne, hinter⟩
    rw [← figNewThm_pos_eq 3] at hinter
    have huv : (figNewThm 3).graph.Adj u v := (figNewThm3_adj_iff u v).mpr (hu ▸ he₁)
    have hxy : (figNewThm 3).graph.Adj x y := (figNewThm3_adj_iff x y).mpr (hx ▸ he₂)
    rw [hu, hx] at hne ⊢
    exact edgesCross_mk_iff.mpr ⟨huv, hxy, hne, hinter⟩

private lemma figNewThm3_cross_mk {a b c d : Fin (3 * 3)}
    (hab : (figNewThm 3).graph.Adj a b) (hcd : (figNewThm 3).graph.Adj c d)
    (h1 : a < c) (h2 : c < b) (h3 : b < d) :
    (figNewThm 3).EdgesCross s(a, b) s(c, d) := by
  have ha : a < b := h1.trans h2
  have hc : c < d := h2.trans h3
  have hcv : (convexClique (3 * 3)).EdgesCross s(a, b) s(c, d) :=
    (convexClique_edgesCross_iff ha hc h1).mpr ⟨h1, h2, h3⟩
  rcases edgesCross_mk_iff.mp hcv with ⟨_, _, hne, hinter⟩
  rw [← figNewThm_pos_eq 3] at hinter
  exact edgesCross_mk_iff.mpr ⟨hab, hcd, hne, hinter⟩

private def figNewThm3Color : Fin (3 * 3) → Fin 7
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 5
  | ⟨6, _⟩ => 6
  | ⟨7, _⟩ => 4
  | ⟨8, _⟩ => 5

/-- At $m = 3$, `figNewThm 3` has pseudo-geochromatic number $7$. -/
theorem figNewThm_three_pseudoGeochromaticNumber :
    (figNewThm 3).pseudoGeochromaticNumber = 7 := by
  refine le_antisymm ?_ ?_
  · have hc : (figNewThm 3).IsPseudoGeoColoring figNewThm3Color := by
      rw [isPseudoGeoColoring_def]
      refine ⟨fun u v hadj ↦ ?_, fun e₁ e₂ hcr u v hu hv ↦ ?_⟩
      · have he := (figNewThm3_adj_iff u v).mp hadj
        rcases he with h | h | h | h | h | h | h <;>
          (rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      · rcases figNewThm3_cross_iff.mp hcr with ⟨he₁, he₂, hint⟩
        have hcheck : ∀ a b x y : Fin (3 * 3),
            s(a, b) ∈ ({s(0, 3), s(3, 6), s(0, 6), s(1, 4), s(1, 7), s(2, 5), s(2, 8)} :
              Set (Sym2 (Fin (3 * 3)))) →
            s(x, y) ∈ ({s(0, 3), s(3, 6), s(0, 6), s(1, 4), s(1, 7), s(2, 5), s(2, 8)} :
              Set (Sym2 (Fin (3 * 3)))) →
            a < b → x < y →
            ((a < x ∧ x < b ∧ b < y) ∨ (x < a ∧ a < y ∧ y < b)) →
            figNewThm3Color a ≠ figNewThm3Color x ∧ figNewThm3Color a ≠ figNewThm3Color y ∧
              figNewThm3Color b ≠ figNewThm3Color x ∧ figNewThm3Color b ≠ figNewThm3Color y := by
          intro a b x y ha hx hab hxy hord
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hx
          rcases ha with ha | ha | ha | ha | ha | ha | ha <;>
          rcases hx with hx | hx | hx | hx | hx | hx | hx <;>
          rcases Sym2.eq_iff.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          revert hab hxy hord <;> decide
        rcases Sym2.exists.mp ⟨e₁, rfl⟩ with ⟨a, b, rfl⟩
        rcases Sym2.exists.mp ⟨e₂, rfl⟩ with ⟨x, y, rfl⟩
        have hab_ne : a ≠ b := fun h ↦ hint.not_isDiag_left (h ▸ rfl)
        have hxy_ne : x ≠ y := fun h ↦ hint.not_isDiag_right (h ▸ rfl)
        have h4 : figNewThm3Color a ≠ figNewThm3Color x ∧
            figNewThm3Color a ≠ figNewThm3Color y ∧
            figNewThm3Color b ≠ figNewThm3Color x ∧
            figNewThm3Color b ≠ figNewThm3Color y := by
          rcases lt_or_gt_of_ne hab_ne with hab_lt | hba_lt <;>
          rcases lt_or_gt_of_ne hxy_ne with hxy_lt | hyx_lt
          · exact hcheck a b x y he₁ he₂ hab_lt hxy_lt
              ((Sym2.isInterleaved_mk_iff_of_lt hab_lt hxy_lt).mp hint)
          · rw [Sym2.eq_swap (a := x) (b := y)] at he₂ hint
            have h := hcheck a b y x he₁ he₂ hab_lt hyx_lt
              ((Sym2.isInterleaved_mk_iff_of_lt hab_lt hyx_lt).mp hint)
            exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
          · rw [Sym2.eq_swap (a := a) (b := b)] at he₁ hint
            have h := hcheck b a x y he₁ he₂ hba_lt hxy_lt
              ((Sym2.isInterleaved_mk_iff_of_lt hba_lt hxy_lt).mp hint)
            exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
          · rw [Sym2.eq_swap (a := a) (b := b)] at he₁ hint
            rw [Sym2.eq_swap (a := x) (b := y)] at he₂ hint
            have h := hcheck b a y x he₁ he₂ hba_lt hyx_lt
              ((Sym2.isInterleaved_mk_iff_of_lt hba_lt hyx_lt).mp hint)
            exact ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact h4.1
        · exact h4.2.1
        · exact h4.2.2.1
        · exact h4.2.2.2
    have hcol : (figNewThm 3).PseudoGeoColorable 7 := by
      rw [pseudoGeoColorable_def]
      exact ⟨figNewThm3Color, hc⟩
    exact hcol.pseudoGeochromaticNumber_le
  · rw [le_pseudoGeochromaticNumber_iff]
    intro m hm
    rw [pseudoGeoColorable_def] at hm
    rcases hm with ⟨c, hc⟩
    rw [isPseudoGeoColoring_def] at hc
    rcases hc with ⟨hadj, hcr⟩
    have ha03 : (figNewThm 3).graph.Adj 0 3 := (figNewThm3_adj_iff 0 3).mpr (by simp)
    have ha36 : (figNewThm 3).graph.Adj 3 6 := (figNewThm3_adj_iff 3 6).mpr (by simp)
    have ha06 : (figNewThm 3).graph.Adj 0 6 := (figNewThm3_adj_iff 0 6).mpr (by simp)
    have ha14 : (figNewThm 3).graph.Adj 1 4 := (figNewThm3_adj_iff 1 4).mpr (by simp)
    have ha25 : (figNewThm 3).graph.Adj 2 5 := (figNewThm3_adj_iff 2 5).mpr (by simp)
    have hc_03_14 : (figNewThm 3).EdgesCross s(0, 3) s(1, 4) :=
      figNewThm3_cross_mk ha03 ha14 (by decide) (by decide) (by decide)
    have hc_03_25 : (figNewThm 3).EdgesCross s(0, 3) s(2, 5) :=
      figNewThm3_cross_mk ha03 ha25 (by decide) (by decide) (by decide)
    have hc_14_25 : (figNewThm 3).EdgesCross s(1, 4) s(2, 5) :=
      figNewThm3_cross_mk ha14 ha25 (by decide) (by decide) (by decide)
    have hc_14_36 : (figNewThm 3).EdgesCross s(1, 4) s(3, 6) :=
      figNewThm3_cross_mk ha14 ha36 (by decide) (by decide) (by decide)
    have hc_25_36 : (figNewThm 3).EdgesCross s(2, 5) s(3, 6) :=
      figNewThm3_cross_mk ha25 ha36 (by decide) (by decide) (by decide)
    have h01 : c 0 ≠ c 1 := hcr hc_03_14 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have h02 : c 0 ≠ c 2 := hcr hc_03_25 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have h03 : c 0 ≠ c 3 := hadj ha03
    have h04 : c 0 ≠ c 4 := hcr hc_03_14 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have h05 : c 0 ≠ c 5 := hcr hc_03_25 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have h06 : c 0 ≠ c 6 := hadj ha06
    have h12 : c 1 ≠ c 2 := hcr hc_14_25 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have h13 : c 1 ≠ c 3 := (hcr hc_03_14 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)).symm
    have h14 : c 1 ≠ c 4 := hadj ha14
    have h15 : c 1 ≠ c 5 := hcr hc_14_25 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have h16 : c 1 ≠ c 6 := hcr hc_14_36 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have h23 : c 2 ≠ c 3 := (hcr hc_03_25 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)).symm
    have h24 : c 2 ≠ c 4 := (hcr hc_14_25 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)).symm
    have h25 : c 2 ≠ c 5 := hadj ha25
    have h26 : c 2 ≠ c 6 := hcr hc_25_36 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have h34 : c 3 ≠ c 4 := hcr hc_03_14 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
    have h35 : c 3 ≠ c 5 := hcr hc_03_25 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
    have h36 : c 3 ≠ c 6 := hadj ha36
    have h45 : c 4 ≠ c 5 := hcr hc_14_25 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
    have h46 : c 4 ≠ c 6 := hcr hc_14_36 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
    have h56 : c 5 ≠ c 6 := hcr hc_25_36 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
    let emb : Fin 7 → Fin (3 * 3)
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 3
      | 4 => 4
      | 5 => 5
      | 6 => 6
    have hinj : Injective (c ∘ emb) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | (dsimp [emb] at hab; exact absurd hab (by assumption))
        | (dsimp [emb] at hab; exact absurd hab.symm (by assumption))
    have hle := Fintype.card_le_of_injective (c ∘ emb) hinj
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    exact_mod_cast hle

private noncomputable def nonConvexK8Pos : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 0 0
  | 1 => pt2 4 (-20)
  | 2 => pt2 12 (-20)
  | 3 => pt2 20 0
  | 4 => pt2 18 30
  | 5 => pt2 11 40
  | 6 => pt2 10 20
  | 7 => pt2 2 30

private lemma nonConvexK8Pos_generalPosition :
    EuclideanSpace.InGeneralPosition nonConvexK8Pos := by
  refine inGeneralPosition_of_three_ne_zero (by decide) nonConvexK8Pos ?_
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hac
    | (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)

private noncomputable def nonConvexK8 : GeometricGraph (Fin 8) where
  graph := ⊤
  pos := nonConvexK8Pos
  generalPosition := nonConvexK8Pos_generalPosition

private lemma nonConvexK8_pos_eq (i : Fin 8) :
    nonConvexK8.pos i = nonConvexK8Pos i := rfl

private lemma nonConvexK8_adj_iff (a b : Fin 8) :
    nonConvexK8.graph.Adj a b ↔ a ≠ b := Iff.rfl

private lemma nonConvexK8_cross {a b c d : Fin 8}
    (hab : a ≠ b) (hcd : c ≠ d) (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (h1 : orientedSide (nonConvexK8Pos a) (nonConvexK8Pos b) (nonConvexK8Pos c) *
        orientedSide (nonConvexK8Pos a) (nonConvexK8Pos b) (nonConvexK8Pos d) < 0)
    (h2 : orientedSide (nonConvexK8Pos c) (nonConvexK8Pos d) (nonConvexK8Pos a) *
        orientedSide (nonConvexK8Pos c) (nonConvexK8Pos d) (nonConvexK8Pos b) < 0) :
    nonConvexK8.EdgesCross s(a, b) s(c, d) :=
  edgesCross_of_orientedSide_signs
    ((nonConvexK8_adj_iff a b).mpr hab) ((nonConvexK8_adj_iff c d).mpr hcd) hdisj h1 h2

private def figNewThm3GeoMap : Fin (3 * 3) → Fin 8
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 5
  | ⟨6, _⟩ => 6
  | ⟨7, _⟩ => 5
  | ⟨8, _⟩ => 7

/-- At $m = 3$, `figNewThm 3` admits a geometric homomorphism to a non-convex $8$-clique
identifying vertices `5` and `7`, so $X(\text{figNewThm } 3) \le 8$ and
$X(\text{figNewThm } 3) - X'(\text{figNewThm } 3) \le 1 < 2$. -/
theorem figNewThm_three_geochromaticNumber_le_eight :
    (figNewThm 3).geochromaticNumber ≤ 8 := by
  have hc_03_14 : nonConvexK8.EdgesCross s(0, 3) s(1, 4) := by
    refine nonConvexK8_cross (by decide) (by decide) (by decide) ?_ ?_ <;>
      (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)
  have hc_03_15 : nonConvexK8.EdgesCross s(0, 3) s(1, 5) := by
    refine nonConvexK8_cross (by decide) (by decide) (by decide) ?_ ?_ <;>
      (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)
  have hc_03_25 : nonConvexK8.EdgesCross s(0, 3) s(2, 5) := by
    refine nonConvexK8_cross (by decide) (by decide) (by decide) ?_ ?_ <;>
      (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)
  have hc_03_27 : nonConvexK8.EdgesCross s(0, 3) s(2, 7) := by
    refine nonConvexK8_cross (by decide) (by decide) (by decide) ?_ ?_ <;>
      (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)
  have hc_36_14 : nonConvexK8.EdgesCross s(3, 6) s(1, 4) := by
    refine nonConvexK8_cross (by decide) (by decide) (by decide) ?_ ?_ <;>
      (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)
  have hc_36_25 : nonConvexK8.EdgesCross s(3, 6) s(2, 5) := by
    refine nonConvexK8_cross (by decide) (by decide) (by decide) ?_ ?_ <;>
      (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)
  have hc_06_15 : nonConvexK8.EdgesCross s(0, 6) s(1, 5) := by
    refine nonConvexK8_cross (by decide) (by decide) (by decide) ?_ ?_ <;>
      (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)
  have hc_06_27 : nonConvexK8.EdgesCross s(0, 6) s(2, 7) := by
    refine nonConvexK8_cross (by decide) (by decide) (by decide) ?_ ?_ <;>
      (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)
  have hc_14_25 : nonConvexK8.EdgesCross s(1, 4) s(2, 5) := by
    refine nonConvexK8_cross (by decide) (by decide) (by decide) ?_ ?_ <;>
      (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)
  have hc_14_27 : nonConvexK8.EdgesCross s(1, 4) s(2, 7) := by
    refine nonConvexK8_cross (by decide) (by decide) (by decide) ?_ ?_ <;>
      (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)
  have hc_15_27 : nonConvexK8.EdgesCross s(1, 5) s(2, 7) := by
    refine nonConvexK8_cross (by decide) (by decide) (by decide) ?_ ?_ <;>
      (simp only [nonConvexK8Pos, orientedSide_pt2]; norm_num)
  let hom : GeoHom (figNewThm 3) nonConvexK8 :=
    { toFun := figNewThm3GeoMap
      map_rel' := fun {u v} hadj ↦ by
        rw [nonConvexK8_adj_iff]
        have he := (figNewThm3_adj_iff u v).mp hadj
        rcases he with h | h | h | h | h | h | h <;>
          (rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      map_cross' := fun {e₁ e₂} hcr ↦ by
        rcases figNewThm3_cross_iff.mp hcr with ⟨he₁, he₂, hint⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
        have hnot : ∀ a b c d : Fin (3 * 3), ¬ ((a < c ∧ c < b ∧ b < d) ∨
            (c < a ∧ a < d ∧ d < b)) → a < b → c < d → ¬ Sym2.IsInterleaved s(a, b) s(c, d) := by
          intro a b c d hn hab hcd hi
          exact hn ((Sym2.isInterleaved_mk_iff_of_lt hab hcd).mp hi)
        rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        -- Row 1: `s(0, 3)`
        · exact absurd rfl hint.ne
        · exact absurd hint (hnot 0 3 3 6 (by decide) (by decide) (by decide))
        · exact absurd hint (hnot 0 3 0 6 (by decide) (by decide) (by decide))
        · simpa [figNewThm3GeoMap] using hc_03_14
        · simpa [figNewThm3GeoMap] using hc_03_15
        · simpa [figNewThm3GeoMap] using hc_03_25
        · simpa [figNewThm3GeoMap] using hc_03_27
        -- Row 2: `s(3, 6)`
        · exact absurd hint (hnot 3 6 0 3 (by decide) (by decide) (by decide))
        · exact absurd rfl hint.ne
        · exact absurd hint (hnot 3 6 0 6 (by decide) (by decide) (by decide))
        · simpa [figNewThm3GeoMap] using hc_36_14
        · exact absurd hint (hnot 3 6 1 7 (by decide) (by decide) (by decide))
        · simpa [figNewThm3GeoMap] using hc_36_25
        · exact absurd hint (hnot 3 6 2 8 (by decide) (by decide) (by decide))
        -- Row 3: `s(0, 6)`
        · exact absurd hint (hnot 0 6 0 3 (by decide) (by decide) (by decide))
        · exact absurd hint (hnot 0 6 3 6 (by decide) (by decide) (by decide))
        · exact absurd rfl hint.ne
        · exact absurd hint (hnot 0 6 1 4 (by decide) (by decide) (by decide))
        · simpa [figNewThm3GeoMap] using hc_06_15
        · exact absurd hint (hnot 0 6 2 5 (by decide) (by decide) (by decide))
        · simpa [figNewThm3GeoMap] using hc_06_27
        -- Row 4: `s(1, 4)`
        · simpa [figNewThm3GeoMap] using edgesCross_symm hc_03_14
        · simpa [figNewThm3GeoMap] using edgesCross_symm hc_36_14
        · exact absurd hint (hnot 1 4 0 6 (by decide) (by decide) (by decide))
        · exact absurd rfl hint.ne
        · exact absurd hint (hnot 1 4 1 7 (by decide) (by decide) (by decide))
        · simpa [figNewThm3GeoMap] using hc_14_25
        · simpa [figNewThm3GeoMap] using hc_14_27
        -- Row 5: `s(1, 7)`
        · simpa [figNewThm3GeoMap] using edgesCross_symm hc_03_15
        · exact absurd hint (hnot 1 7 3 6 (by decide) (by decide) (by decide))
        · simpa [figNewThm3GeoMap] using edgesCross_symm hc_06_15
        · exact absurd hint (hnot 1 7 1 4 (by decide) (by decide) (by decide))
        · exact absurd rfl hint.ne
        · exact absurd hint (hnot 1 7 2 5 (by decide) (by decide) (by decide))
        · simpa [figNewThm3GeoMap] using hc_15_27
        -- Row 6: `s(2, 5)`
        · simpa [figNewThm3GeoMap] using edgesCross_symm hc_03_25
        · simpa [figNewThm3GeoMap] using edgesCross_symm hc_36_25
        · exact absurd hint (hnot 2 5 0 6 (by decide) (by decide) (by decide))
        · simpa [figNewThm3GeoMap] using edgesCross_symm hc_14_25
        · exact absurd hint (hnot 2 5 1 7 (by decide) (by decide) (by decide))
        · exact absurd rfl hint.ne
        · exact absurd hint (hnot 2 5 2 8 (by decide) (by decide) (by decide))
        -- Row 7: `s(2, 8)`
        · simpa [figNewThm3GeoMap] using edgesCross_symm hc_03_27
        · exact absurd hint (hnot 2 8 3 6 (by decide) (by decide) (by decide))
        · simpa [figNewThm3GeoMap] using edgesCross_symm hc_06_27
        · simpa [figNewThm3GeoMap] using edgesCross_symm hc_14_27
        · simpa [figNewThm3GeoMap] using edgesCross_symm hc_15_27
        · exact absurd hint (hnot 2 8 2 5 (by decide) (by decide) (by decide))
        · exact absurd rfl hint.ne }
  have hcol : (figNewThm 3).GeoColorable 8 := by
    rw [geoColorable_def]
    exact ⟨nonConvexK8, rfl, ⟨hom⟩⟩
  exact hcol.geochromaticNumber_le

end GeometricGraph

end Papers.arxiv_2403_16088
