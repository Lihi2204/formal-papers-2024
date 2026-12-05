module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Ismail Ozkaraca, "The Fibonacci
   Space-Filling Curve", arXiv:2406.05583 (v1), https://arxiv.org/abs/2406.05583v1. Original
   paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05583.CartesianFibonacci

/-!
# The 24 Decorated Prototiles, Decorations, and Substitution `ω`

Formalization of Section 2.2 (`arXiv:2406.05583v1`, *The Fibonacci Space-Filling Curve*):
1. The 24 decorated rectangle prototiles `Proto24` (`p₁, ..., p₂₄` = `A₁⁺, ..., D₄⁻`) and their
   explicit simple boundary/diagonal curve decorations `protoDecoration`.
2. The decorated substitution `omegaSub` (`ω`) from Figure `F_fibonacci_substitution_supertiles`
   (`\SFAI`..`\SFDRIV`).
3. The forgetful projection theorem `ψ ∘ ω = μ₂` on 1-supertiles (`psi_comp_omega`),
   together with 1-supertile endpoint chaining (`omegaChildren_head_start`,
   `omegaChildren_last_end`, `omegaChildren_adj_chain`).

## Main declarations

* `Papers.arxiv_2406_05583.Proto24`, `proto24EquivFin`, `psiColor`, `Proto24.flipSign`.
* `Papers.arxiv_2406_05583.RectCorner`, `protoCorners`, `protoStartG`, `protoEndG`, `protoTile`,
  `rectVertices`, `protoDecoration`.
* `Papers.arxiv_2406_05583.omegaChildren`, `omegaPatch`, `omegaSub`,
  `mem_omegaPatch_tiles_iff`.
* `Papers.arxiv_2406_05583.mapTileLabel`, `psi_comp_omega`.

## Source correspondence

* `main.tex` (`arXiv:2406.05583v1`):
  - Decorated prototiles `{p₁, ..., p₂₄}` (`main.tex:2485-2607`, Figure
    `F_fibonacci_substitution_prototiles`): `Proto24`, `protoTile`, `protoDecoration`.
  - Decorated substitution `ω` and `ψ ∘ ω = μ₂` (`main.tex:2609-2690`, Figure
    `F_fibonacci_substitution_supertiles`): `omegaChildren`, `omegaPatch`, `omegaSub`,
    `psiColor`, `psi_comp_omega`.

## Formalization Notes

* `main.tex:2512` states the decoration `e₁⁺` of `p₁ = A₁⁺` ends at `(1, 0)`; Figure
  `F_fibonacci_substitution_prototiles` (`\FAI`) and Proposition `proposition_supertile_decoration`
  require `(φ, 0)`.
* `main.tex:2609` lists `D₂⁺` in `ω(A₁⁺)`; the TikZ macros (`\SFAI`) and Remark (`main.tex:2716`)
  use `D₄⁺` (see `Papers/arxiv_2406_05583/README.md`).
-/

public section

namespace Papers.arxiv_2406_05583

open EuclideanGeometry Metric Set
open scoped Pointwise

/-! ### 1. The 24 decorated prototile labels `Proto24` -/

/-- The 24 decorated prototile labels `p₁, ..., p₂₄` (`A₁⁺, ..., D₄⁻`). -/
inductive Proto24
  | A1p | A2p | A3p | A4p
  | B1p | B2p | C1p | C2p
  | D1p | D2p | D3p | D4p
  | A1m | A2m | A3m | A4m
  | B1m | B2m | C1m | C2m
  | D1m | D2m | D3m | D4m
  deriving DecidableEq, Repr

/-- Explicit enumeration `Proto24 ≃ Fin 24` matching `p₁, ..., p₂₄`. -/
@[expose] def proto24EquivFin : Proto24 ≃ Fin 24 where
  toFun
    | .A1p => 0  | .A2p => 1  | .A3p => 2  | .A4p => 3
    | .B1p => 4  | .B2p => 5  | .C1p => 6  | .C2p => 7
    | .D1p => 8  | .D2p => 9  | .D3p => 10 | .D4p => 11
    | .A1m => 12 | .A2m => 13 | .A3m => 14 | .A4m => 15
    | .B1m => 16 | .B2m => 17 | .C1m => 18 | .C2m => 19
    | .D1m => 20 | .D2m => 21 | .D3m => 22 | .D4m => 23
  invFun i := match i.1 with
    | 0  => .A1p | 1  => .A2p | 2  => .A3p | 3  => .A4p
    | 4  => .B1p | 5  => .B2p | 6  => .C1p | 7  => .C2p
    | 8  => .D1p | 9  => .D2p | 10 => .D3p | 11 => .D4p
    | 12 => .A1m | 13 => .A2m | 14 => .A3m | 15 => .A4m
    | 16 => .B1m | 17 => .B2m | 18 => .C1m | 19 => .C2m
    | 20 => .D1m | 21 => .D2m | 22 => .D3m | _  => .D4m
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeProto24 : Fintype Proto24 :=
  Fintype.ofEquiv _ proto24EquivFin.symm

/-- Forgetful color projection `ψ : Proto24 → FibLabel2` (`A_i^± ↦ A`, etc.). -/
@[expose] def psiColor : Proto24 → FibLabel2
  | .A1p | .A2p | .A3p | .A4p | .A1m | .A2m | .A3m | .A4m => .A
  | .B1p | .B2p | .B1m | .B2m => .B
  | .C1p | .C2p | .C1m | .C2m => .C
  | .D1p | .D2p | .D3p | .D4p | .D1m | .D2m | .D3m | .D4m => .D

/-- Definitional pattern-matching equation for `psiColor`. -/
theorem psiColor_def (p : Proto24) :
    psiColor p = match p with
      | .A1p | .A2p | .A3p | .A4p | .A1m | .A2m | .A3m | .A4m => .A
      | .B1p | .B2p | .B1m | .B2m => .B
      | .C1p | .C2p | .C1m | .C2m => .C
      | .D1p | .D2p | .D3p | .D4p | .D1m | .D2m | .D3m | .D4m => .D := by
  cases p <;> rfl

/-- Orientation reversal `p⁺ ↔ p⁻`. -/
@[expose] def Proto24.flipSign : Proto24 → Proto24
  | .A1p => .A1m | .A2p => .A2m | .A3p => .A3m | .A4p => .A4m
  | .B1p => .B1m | .B2p => .B2m | .C1p => .C1m | .C2p => .C2m
  | .D1p => .D1m | .D2p => .D2m | .D3p => .D3m | .D4p => .D4m
  | .A1m => .A1p | .A2m => .A2p | .A3m => .A3p | .A4m => .A4p
  | .B1m => .B1p | .B2m => .B2p | .C1m => .C1p | .C2m => .C2p
  | .D1m => .D1p | .D2m => .D2p | .D3m => .D3p | .D4m => .D4p

theorem Proto24.flipSign_def (p : Proto24) :
    p.flipSign = match p with
      | .A1p => .A1m | .A2p => .A2m | .A3p => .A3m | .A4p => .A4m
      | .B1p => .B1m | .B2p => .B2m | .C1p => .C1m | .C2p => .C2m
      | .D1p => .D1m | .D2p => .D2m | .D3p => .D3m | .D4p => .D4m
      | .A1m => .A1p | .A2m => .A2p | .A3m => .A3p | .A4m => .A4p
      | .B1m => .B1p | .B2m => .B2p | .C1m => .C1p | .C2m => .C2p
      | .D1m => .D1p | .D2m => .D2p | .D3m => .D3p | .D4m => .D4p := by
  cases p <;> rfl

@[simp] theorem psiColor_flipSign (p : Proto24) : psiColor p.flipSign = psiColor p := by
  cases p <;> rfl

@[simp] theorem flipSign_flipSign (p : Proto24) : p.flipSign.flipSign = p := by cases p <;> rfl

/-! ### 2. Base tiles `protoTile` and decorations `protoDecoration` -/

/-- Normalized unit corners `{0, 1} × {0, 1}` of a rectangle tile. -/
inductive RectCorner | bl | br | tr | tl deriving DecidableEq, Repr

/-- Corner `(x, y)` coordinates `(0, 0), (1, 0), (1, 1), (0, 1)`. -/
@[expose] def RectCorner.toCoords : RectCorner → ℕ × ℕ
  | .bl => (0, 0) | .br => (1, 0) | .tr => (1, 1) | .tl => (0, 1)

theorem RectCorner.toCoords_def (c : RectCorner) :
    c.toCoords = match c with | .bl => (0, 0) | .br => (1, 0) | .tr => (1, 1) | .tl => (0, 1) := by
  cases c <;> rfl

/-- Start and end corners of the decoration of `p : Proto24` (from TikZ `\FAI`..`\FDRIV`). -/
@[expose] def protoCorners : Proto24 → RectCorner × RectCorner
  | .A1p => (.bl, .br) | .A2p => (.br, .tr) | .A3p => (.tr, .tl) | .A4p => (.tl, .bl)
  | .A1m => (.br, .bl) | .A2m => (.tr, .br) | .A3m => (.tl, .tr) | .A4m => (.bl, .tl)
  | .B1p => (.bl, .tr) | .B2p => (.br, .tl) | .B1m => (.tr, .bl) | .B2m => (.tl, .br)
  | .C1p => (.br, .tl) | .C2p => (.bl, .tr) | .C1m => (.tl, .br) | .C2m => (.tr, .bl)
  | .D1p => (.bl, .br) | .D2p => (.br, .tr) | .D3p => (.tr, .tl) | .D4p => (.tl, .bl)
  | .D1m => (.br, .bl) | .D2m => (.tr, .br) | .D3m => (.tl, .tr) | .D4m => (.bl, .tl)

/-- Definitional pattern-matching equation for `protoCorners`. -/
theorem protoCorners_def (p : Proto24) :
    protoCorners p = match p with
      | .A1p => (.bl, .br) | .A2p => (.br, .tr) | .A3p => (.tr, .tl) | .A4p => (.tl, .bl)
      | .A1m => (.br, .bl) | .A2m => (.tr, .br) | .A3m => (.tl, .tr) | .A4m => (.bl, .tl)
      | .B1p => (.bl, .tr) | .B2p => (.br, .tl) | .B1m => (.tr, .bl) | .B2m => (.tl, .br)
      | .C1p => (.br, .tl) | .C2p => (.bl, .tr) | .C1m => (.tl, .br) | .C2m => (.tr, .bl)
      | .D1p => (.bl, .br) | .D2p => (.br, .tr) | .D3p => (.tr, .tl) | .D4p => (.tl, .bl)
      | .D1m => (.br, .bl) | .D2m => (.tr, .br) | .D3m => (.tl, .tr) | .D4m => (.bl, .tl) := by
  cases p <;> rfl

theorem protoCorners_ne (p : Proto24) : (protoCorners p).1 ≠ (protoCorners p).2 := by
  cases p <;> decide

@[simp]
theorem protoCorners_flipSign (p : Proto24) :
    protoCorners p.flipSign = ((protoCorners p).2, (protoCorners p).1) := by
  cases p <;> rfl

/-- Exact `GoldenCoord` start point of `p`'s decoration on `[0, w] × [0, h]`. -/
@[expose] def protoStartG (p : Proto24) : GoldenCoord × GoldenCoord :=
  let c := (protoCorners p).1.toCoords
  (if c.1 = 0 then 0 else fibWidth2G (psiColor p),
   if c.2 = 0 then 0 else fibHeight2G (psiColor p))

theorem protoStartG_def (p : Proto24) :
    protoStartG p =
      (if (protoCorners p).1.toCoords.1 = 0 then 0 else fibWidth2G (psiColor p),
       if (protoCorners p).1.toCoords.2 = 0 then 0 else fibHeight2G (psiColor p)) := by rfl

/-- Exact `GoldenCoord` end point of `p`'s decoration on `[0, w] × [0, h]`. -/
@[expose] def protoEndG (p : Proto24) : GoldenCoord × GoldenCoord :=
  let c := (protoCorners p).2.toCoords
  (if c.1 = 0 then 0 else fibWidth2G (psiColor p),
   if c.2 = 0 then 0 else fibHeight2G (psiColor p))

theorem protoEndG_def (p : Proto24) :
    protoEndG p =
      (if (protoCorners p).2.toCoords.1 = 0 then 0 else fibWidth2G (psiColor p),
       if (protoCorners p).2.toCoords.2 = 0 then 0 else fibHeight2G (psiColor p)) := by rfl

@[simp]
theorem protoStartG_flipSign (p : Proto24) : protoStartG p.flipSign = protoEndG p := by
  cases p <;> rfl

@[simp]
theorem protoEndG_flipSign (p : Proto24) : protoEndG p.flipSign = protoStartG p := by
  cases p <;> rfl

/-- Base tile `[0, w] × [0, h]` labeled by `p : Proto24`. -/
noncomputable def protoTile (p : Proto24) : EuclideanTile 2 Proto24 :=
  boxTile (a := vec2 0 0)
    (b := vec2 (fibWidth2G (psiColor p)).toReal (fibHeight2G (psiColor p)).toReal)
    (vec2_lt_vec2 (fibWidth2_pos (psiColor p)) (fibHeight2_pos (psiColor p))) p

@[simp]
theorem support_protoTile (p : Proto24) :
    (protoTile p).support =
      boxSet (vec2 0 0)
        (vec2 (fibWidth2G (psiColor p)).toReal (fibHeight2G (psiColor p)).toReal) := by
  simp [protoTile]

@[simp]
theorem label_protoTile (p : Proto24) : (protoTile p).label = p := by
  simp [protoTile]

theorem protoTile_injective : Function.Injective protoTile := by
  intro a b h
  simpa using congrArg EuclideanTile.label h

theorem protoTile_translate_support (p : Proto24) (sx sy : ℝ) :
    ((protoTile p).translate (pt2 sx sy)).support =
      boxSet (vec2 sx sy)
        (vec2 (sx + (fibWidth2G (psiColor p)).toReal)
          (sy + (fibHeight2G (psiColor p)).toReal)) := by
  have h0 := box2_translate (x₀ := 0) (y₀ := 0)
    (fibWidth2_pos (psiColor p)) (fibHeight2_pos (psiColor p)) sx sy p
  have heq : boxTile (vec2_lt_vec2 (by linarith [fibWidth2_pos (psiColor p)] :
      (0 : ℝ) < 0 + (fibWidth2G (psiColor p)).toReal)
      (by linarith [fibHeight2_pos (psiColor p)] :
        (0 : ℝ) < 0 + (fibHeight2G (psiColor p)).toReal)) p = protoTile p := by
    ext q <;> simp [protoTile]
  rw [heq] at h0
  simpa [zero_add, add_comm] using h0

/-- Corner vertex set `{0, w} × {0, h}` of `[0, w] × [0, h]`. -/
noncomputable def rectVertices (w h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {pt2 0 0, pt2 w 0, pt2 w h, pt2 0 h}

theorem rectVertices_def (w h : ℝ) :
    rectVertices w h = {pt2 0 0, pt2 w 0, pt2 w h, pt2 0 h} := by rfl

@[simp]
theorem mem_rectVertices_iff {w h : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ rectVertices w h ↔ z = pt2 0 0 ∨ z = pt2 w 0 ∨ z = pt2 w h ∨ z = pt2 0 h := by
  simp [rectVertices]

private noncomputable def segPath (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) : Path p₀ p₁ where
  toFun t := (1 - (t : ℝ)) • p₀ + (t : ℝ) • p₁
  continuous_toFun :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by simp

private noncomputable def veePath (p₀ c p₁ : EuclideanSpace ℝ (Fin 2)) : Path p₀ p₁ where
  toFun t :=
    if (t : ℝ) ≤ 1 / 2 then (1 - 2 * (t : ℝ)) • p₀ + (2 * (t : ℝ)) • c
    else (2 - 2 * (t : ℝ)) • c + (2 * (t : ℝ) - 1) • p₁
  continuous_toFun :=
    Continuous.if_le
      (((continuous_const.sub (continuous_const.mul continuous_subtype_val)).smul
        continuous_const).add ((continuous_const.mul continuous_subtype_val).smul continuous_const))
      (((continuous_const.sub (continuous_const.mul continuous_subtype_val)).smul
        continuous_const).add
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).smul
          continuous_const))
      continuous_subtype_val continuous_const (fun x hx ↦ by
        simp only [hx]
        norm_num)
  source' := by
    change (if (0 : ℝ) ≤ 1 / 2 then ((1 : ℝ) - 2 * 0) • p₀ + ((2 : ℝ) * 0) • c else _) = p₀
    simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, mul_zero, sub_zero, one_smul,
      zero_smul, add_zero]
  target' := by
    change (if (1 : ℝ) ≤ 1 / 2 then _ else ((2 : ℝ) - 2 * 1) • c + ((2 : ℝ) * 1 - 1) • p₁) = p₁
    simp only [show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, mul_one, sub_self, zero_smul,
      zero_add]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_smul]

private lemma veePath_mem_boxSet {p₀ c p₁ : EuclideanSpace ℝ (Fin 2)} {a b : Fin 2 → ℝ}
    (hp₀ : p₀ ∈ boxSet a b) (hc : c ∈ boxSet a b) (hp₁ : p₁ ∈ boxSet a b) (t : unitInterval) :
    veePath p₀ c p₁ t ∈ boxSet a b := by
  have ht := t.2
  simp only [veePath, Path.coe_mk_mk]
  split_ifs with h
  · exact convex_boxSet a b hp₀ hc (by linarith [ht.1]) (by linarith [ht.1]) (by ring)
  · exact convex_boxSet a b hc hp₁ (by linarith [ht.2]) (by linarith [not_le.mp h]) (by ring)

private lemma segPath_mem_boxSet {p₀ p₁ : EuclideanSpace ℝ (Fin 2)} {a b : Fin 2 → ℝ}
    (hp₀ : p₀ ∈ boxSet a b) (hp₁ : p₁ ∈ boxSet a b) (t : unitInterval) :
    segPath p₀ p₁ t ∈ boxSet a b :=
  convex_boxSet a b hp₀ hp₁ (by linarith [t.2.2]) t.2.1 (by ring)

private lemma segPath_inj {p₀ p₁ : EuclideanSpace ℝ (Fin 2)} (hne : p₀ ≠ p₁) :
    Function.Injective (segPath p₀ p₁) := by
  intro t₁ t₂ h
  have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) • (p₁ - p₀) = 0 := by
    have h' : (1 - (t₁ : ℝ)) • p₀ + (t₁ : ℝ) • p₁ =
        (1 - (t₂ : ℝ)) • p₀ + (t₂ : ℝ) • p₁ := h
    have hsub := sub_eq_zero.mpr h'
    have hid : ((1 - (t₁ : ℝ)) • p₀ + (t₁ : ℝ) • p₁) -
        ((1 - (t₂ : ℝ)) • p₀ + (t₂ : ℝ) • p₁) = ((t₁ : ℝ) - (t₂ : ℝ)) • (p₁ - p₀) := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rwa [hid] at hsub
  rcases smul_eq_zero.mp hdiff with ht | hp
  · exact Subtype.ext (sub_eq_zero.mp ht)
  · exact absurd (sub_eq_zero.mp hp).symm hne

private noncomputable def cornerPt (w h : ℝ) : RectCorner → EuclideanSpace ℝ (Fin 2)
  | .bl => pt2 0 0
  | .br => pt2 w 0
  | .tr => pt2 w h
  | .tl => pt2 0 h

private lemma cornerPt_mem_rectVertices {w h : ℝ} (c : RectCorner) :
    cornerPt w h c ∈ rectVertices w h := by
  cases c <;> simp [cornerPt, rectVertices]

private lemma cornerPt_mem_boxSet {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) (c : RectCorner) :
    cornerPt w h c ∈ boxSet (vec2 0 0) (vec2 w h) := by
  cases c <;> rw [mem_boxSet_vec2_iff] <;> simp [cornerPt, hw, hh]

private lemma cornerPt_inj {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    Function.Injective (cornerPt w h) := by
  intro c₁ c₂ heq
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
  cases c₁ <;> cases c₂ <;> simp only [cornerPt, pt2_apply_zero, pt2_apply_one] at h0 h1 <;>
    first | rfl | linarith

private noncomputable def rectPath (col : FibLabel2)
    (p₀ c p₁ : EuclideanSpace ℝ (Fin 2)) : Path p₀ p₁ :=
  match col with
  | .A | .D => veePath p₀ c p₁
  | .B | .C => segPath p₀ p₁

private noncomputable def protoPath (p : Proto24) :
    Path (cornerPt (fibWidth2G (psiColor p)).toReal (fibHeight2G (psiColor p)).toReal
        (protoCorners p).1)
      (cornerPt (fibWidth2G (psiColor p)).toReal (fibHeight2G (psiColor p)).toReal
        (protoCorners p).2) :=
  let w := (fibWidth2G (psiColor p)).toReal
  let h := (fibHeight2G (psiColor p)).toReal
  rectPath (psiColor p) (cornerPt w h (protoCorners p).1) (pt2 (w / 2) (h / 2))
    (cornerPt w h (protoCorners p).2)

private lemma veePath_coord0_eq {w h y₀ y₁ : ℝ} {t : unitInterval} :
    veePath (pt2 0 y₀) (pt2 (w / 2) (h / 2)) (pt2 w y₁) t 0 = (t : ℝ) * w := by
  simp only [veePath, Path.coe_mk_mk]
  split_ifs
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero]; ring

private lemma veePath_coord0_rev {w h y₀ y₁ : ℝ} {t : unitInterval} :
    veePath (pt2 w y₀) (pt2 (w / 2) (h / 2)) (pt2 0 y₁) t 0 = (1 - (t : ℝ)) * w := by
  simp only [veePath, Path.coe_mk_mk]
  split_ifs
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero]; ring

private lemma veePath_coord1_eq {w h x₀ x₁ : ℝ} {t : unitInterval} :
    veePath (pt2 x₀ 0) (pt2 (w / 2) (h / 2)) (pt2 x₁ h) t 1 = (t : ℝ) * h := by
  simp only [veePath, Path.coe_mk_mk]
  split_ifs
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_one]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_one]; ring

private lemma veePath_coord1_rev {w h x₀ x₁ : ℝ} {t : unitInterval} :
    veePath (pt2 x₀ h) (pt2 (w / 2) (h / 2)) (pt2 x₁ 0) t 1 = (1 - (t : ℝ)) * h := by
  simp only [veePath, Path.coe_mk_mk]
  split_ifs
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_one]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_one]; ring

private lemma veePath_inj_zero_eq {w h y₀ y₁ : ℝ} (hw : w ≠ 0) :
    Function.Injective (veePath (pt2 0 y₀) (pt2 (w / 2) (h / 2)) (pt2 w y₁)) := by
  intro t₁ t₂ h0
  have hx := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
  rw [veePath_coord0_eq, veePath_coord0_eq] at hx
  exact Subtype.ext (mul_right_cancel₀ hw hx)

private lemma veePath_inj_zero_rev {w h y₀ y₁ : ℝ} (hw : w ≠ 0) :
    Function.Injective (veePath (pt2 w y₀) (pt2 (w / 2) (h / 2)) (pt2 0 y₁)) := by
  intro t₁ t₂ h0
  have hx := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
  rw [veePath_coord0_rev, veePath_coord0_rev] at hx
  exact Subtype.ext (by linarith [mul_right_cancel₀ hw hx])

private lemma veePath_inj_one_eq {w h x₀ x₁ : ℝ} (hh : h ≠ 0) :
    Function.Injective (veePath (pt2 x₀ 0) (pt2 (w / 2) (h / 2)) (pt2 x₁ h)) := by
  intro t₁ t₂ h0
  have hy := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
  rw [veePath_coord1_eq, veePath_coord1_eq] at hy
  exact Subtype.ext (mul_right_cancel₀ hh hy)

private lemma veePath_inj_one_rev {w h x₀ x₁ : ℝ} (hh : h ≠ 0) :
    Function.Injective (veePath (pt2 x₀ h) (pt2 (w / 2) (h / 2)) (pt2 x₁ 0)) := by
  intro t₁ t₂ h0
  have hy := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
  rw [veePath_coord1_rev, veePath_coord1_rev] at hy
  exact Subtype.ext (by linarith [mul_right_cancel₀ hh hy])

private lemma protoPath_inj (p : Proto24) : Function.Injective (protoPath p) := by
  have hne : cornerPt (fibWidth2G (psiColor p)).toReal (fibHeight2G (psiColor p)).toReal
      (protoCorners p).1 ≠
      cornerPt (fibWidth2G (psiColor p)).toReal (fibHeight2G (psiColor p)).toReal
      (protoCorners p).2 :=
    fun h ↦ protoCorners_ne p (cornerPt_inj (fibWidth2_pos _) (fibHeight2_pos _) h)
  cases p <;> simp only [protoPath, rectPath, psiColor, protoCorners, cornerPt] at hne ⊢
  case B1p | B2p | C1p | C2p | B1m | B2m | C1m | C2m => exact segPath_inj hne
  case A1p | A3m | D1p | D3m => exact veePath_inj_zero_eq (fibWidth2_pos _).ne'
  case A3p | A1m | D3p | D1m => exact veePath_inj_zero_rev (fibWidth2_pos _).ne'
  case A2p | A4m | D2p | D4m => exact veePath_inj_one_eq (fibHeight2_pos _).ne'
  case A4p | A2m | D4p | D2m => exact veePath_inj_one_rev (fibHeight2_pos _).ne'

private lemma rectPath_mem_boxSet (col : FibLabel2) {p₀ c p₁ : EuclideanSpace ℝ (Fin 2)}
    {a b : Fin 2 → ℝ} (hp₀ : p₀ ∈ boxSet a b) (hc : c ∈ boxSet a b) (hp₁ : p₁ ∈ boxSet a b)
    (t : unitInterval) :
    rectPath col p₀ c p₁ t ∈ boxSet a b := by
  cases col
  · exact veePath_mem_boxSet hp₀ hc hp₁ t
  · exact segPath_mem_boxSet hp₀ hp₁ t
  · exact segPath_mem_boxSet hp₀ hp₁ t
  · exact veePath_mem_boxSet hp₀ hc hp₁ t

/-- Concrete `TileDecoration` on `protoTile p` matching Figure
`F_fibonacci_substitution_prototiles`. -/
noncomputable def protoDecoration (p : Proto24) :
    TileDecoration (protoTile p)
      (rectVertices (fibWidth2G (psiColor p)).toReal (fibHeight2G (psiColor p)).toReal) where
  startPt := cornerPt (fibWidth2G (psiColor p)).toReal (fibHeight2G (psiColor p)).toReal
    (protoCorners p).1
  endPt := cornerPt (fibWidth2G (psiColor p)).toReal (fibHeight2G (psiColor p)).toReal
    (protoCorners p).2
  toPath := protoPath p
  start_mem := cornerPt_mem_rectVertices _
  end_mem := cornerPt_mem_rectVertices _
  endpoints_ne := fun h ↦
    protoCorners_ne p (cornerPt_inj (fibWidth2_pos _) (fibHeight2_pos _) h)
  range_subset := by
    rintro _ ⟨t, rfl⟩
    rw [support_protoTile]
    have hw := (fibWidth2_pos (psiColor p)).le
    have hh := (fibHeight2_pos (psiColor p)).le
    have hc : pt2 ((fibWidth2G (psiColor p)).toReal / 2)
        ((fibHeight2G (psiColor p)).toReal / 2) ∈
        boxSet (vec2 0 0)
          (vec2 (fibWidth2G (psiColor p)).toReal (fibHeight2G (psiColor p)).toReal) := by
      rw [mem_boxSet_vec2_iff, pt2_apply_zero, pt2_apply_one]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact rectPath_mem_boxSet (psiColor p)
      (cornerPt_mem_boxSet hw hh (protoCorners p).1) hc
      (cornerPt_mem_boxSet hw hh (protoCorners p).2) t
  injective := protoPath_inj p

@[simp]
theorem protoDecoration_startPt_eq (p : Proto24) :
    (protoDecoration p).startPt = pt2 (protoStartG p).1.toReal (protoStartG p).2.toReal := by
  cases p <;>
    simp [protoDecoration, cornerPt, protoStartG, protoCorners, RectCorner.toCoords, psiColor]

@[simp]
theorem protoDecoration_endPt_eq (p : Proto24) :
    (protoDecoration p).endPt = pt2 (protoEndG p).1.toReal (protoEndG p).2.toReal := by
  cases p <;>
    simp [protoDecoration, cornerPt, protoEndG, protoCorners, RectCorner.toCoords, psiColor]

/-! ### 3. The decorated substitution `ω` and the forgetful law `ψ ∘ ω = μ₂` -/

/-- Ordered child list `(childLabel, shiftX, shiftY)` of the 1-supertile `ω(p)` directly from
Figure `F_fibonacci_substitution_supertiles` (`\SFAI`..`\SFDRIV`). -/
@[expose] def omegaChildren : Proto24 → List (Proto24 × GoldenCoord × GoldenCoord)
  | .A1p => [(.A4m, 0, 0), (.B1p, 0, .phi), (.D4p, .phi, .phi), (.C1m, .phi, 0)]
  | .A2p => [(.C1p, .phi, 0), (.A3p, 0, 0), (.B1p, 0, .phi), (.D3m, .phi, .phi)]
  | .A3p => [(.D2m, .phi, .phi), (.C2m, .phi, 0), (.A2p, 0, 0), (.B2p, 0, .phi)]
  | .A4p => [(.B2m, 0, .phi), (.D1p, .phi, .phi), (.C2m, .phi, 0), (.A1m, 0, 0)]
  | .A1m => [(.C1p, .phi, 0), (.D4m, .phi, .phi), (.B1m, 0, .phi), (.A4p, 0, 0)]
  | .A2m => [(.D3p, .phi, .phi), (.B1m, 0, .phi), (.A3m, 0, 0), (.C1m, .phi, 0)]
  | .A3m => [(.B2m, 0, .phi), (.A2m, 0, 0), (.C2p, .phi, 0), (.D2p, .phi, .phi)]
  | .A4m => [(.A1p, 0, 0), (.C2p, .phi, 0), (.D1m, .phi, .phi), (.B2p, 0, .phi)]
  | .B1p => [(.A1p, 0, 0), (.C2p, .phi, 0)]
  | .B2p => [(.C1p, .phi, 0), (.A3p, 0, 0)]
  | .B1m => [(.C2m, .phi, 0), (.A1m, 0, 0)]
  | .B2m => [(.A3m, 0, 0), (.C1m, .phi, 0)]
  | .C1p => [(.A2p, 0, 0), (.B2p, 0, .phi)]
  | .C2p => [(.A4m, 0, 0), (.B1p, 0, .phi)]
  | .C1m => [(.B2m, 0, .phi), (.A2m, 0, 0)]
  | .C2m => [(.B1m, 0, .phi), (.A4p, 0, 0)]
  | .D1p => [(.A1p, 0, 0)] | .D2p => [(.A2p, 0, 0)]
  | .D3p => [(.A3p, 0, 0)] | .D4p => [(.A4p, 0, 0)]
  | .D1m => [(.A1m, 0, 0)] | .D2m => [(.A2m, 0, 0)]
  | .D3m => [(.A3m, 0, 0)] | .D4m => [(.A4m, 0, 0)]

/-- Definitional pattern-matching equation for `omegaChildren`. -/
theorem omegaChildren_def (p : Proto24) :
    omegaChildren p = match p with
      | .A1p => [(.A4m, 0, 0), (.B1p, 0, .phi), (.D4p, .phi, .phi), (.C1m, .phi, 0)]
      | .A2p => [(.C1p, .phi, 0), (.A3p, 0, 0), (.B1p, 0, .phi), (.D3m, .phi, .phi)]
      | .A3p => [(.D2m, .phi, .phi), (.C2m, .phi, 0), (.A2p, 0, 0), (.B2p, 0, .phi)]
      | .A4p => [(.B2m, 0, .phi), (.D1p, .phi, .phi), (.C2m, .phi, 0), (.A1m, 0, 0)]
      | .A1m => [(.C1p, .phi, 0), (.D4m, .phi, .phi), (.B1m, 0, .phi), (.A4p, 0, 0)]
      | .A2m => [(.D3p, .phi, .phi), (.B1m, 0, .phi), (.A3m, 0, 0), (.C1m, .phi, 0)]
      | .A3m => [(.B2m, 0, .phi), (.A2m, 0, 0), (.C2p, .phi, 0), (.D2p, .phi, .phi)]
      | .A4m => [(.A1p, 0, 0), (.C2p, .phi, 0), (.D1m, .phi, .phi), (.B2p, 0, .phi)]
      | .B1p => [(.A1p, 0, 0), (.C2p, .phi, 0)]
      | .B2p => [(.C1p, .phi, 0), (.A3p, 0, 0)]
      | .B1m => [(.C2m, .phi, 0), (.A1m, 0, 0)]
      | .B2m => [(.A3m, 0, 0), (.C1m, .phi, 0)]
      | .C1p => [(.A2p, 0, 0), (.B2p, 0, .phi)]
      | .C2p => [(.A4m, 0, 0), (.B1p, 0, .phi)]
      | .C1m => [(.B2m, 0, .phi), (.A2m, 0, 0)]
      | .C2m => [(.B1m, 0, .phi), (.A4p, 0, 0)]
      | .D1p => [(.A1p, 0, 0)] | .D2p => [(.A2p, 0, 0)]
      | .D3p => [(.A3p, 0, 0)] | .D4p => [(.A4p, 0, 0)]
      | .D1m => [(.A1m, 0, 0)] | .D2m => [(.A2m, 0, 0)]
      | .D3m => [(.A3m, 0, 0)] | .D4m => [(.A4m, 0, 0)] := by
  cases p <;> rfl

theorem omegaChildren_flipSign (p : Proto24) :
    omegaChildren p.flipSign =
      (omegaChildren p).reverse.map (fun x ↦ (x.1.flipSign, x.2.1, x.2.2)) := by
  cases p <;> rfl

theorem omegaChildren_nonempty (p : Proto24) : omegaChildren p ≠ [] := by
  cases p <;> simp [omegaChildren]

private lemma goldenPair_eq_of_toReal {a b : GoldenCoord × GoldenCoord}
    (h1 : a.1.toReal = b.1.toReal) (h2 : a.2.toReal = b.2.toReal) : a = b :=
  Prod.ext (GoldenCoord.toReal_injective h1) (GoldenCoord.toReal_injective h2)

/-- First child's shifted decoration start point matches `φ • protoStartG p`. -/
theorem omegaChildren_head_start (p : Proto24) :
    let h := (omegaChildren p).head (omegaChildren_nonempty p)
    (h.2.1 + (protoStartG h.1).1, h.2.2 + (protoStartG h.1).2) =
      ((protoStartG p).1.mulPhi, (protoStartG p).2.mulPhi) := by
  have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
    simpa only [sq] using Real.goldenRatio_sq
  cases p <;> apply goldenPair_eq_of_toReal <;>
    simp only [omegaChildren, List.head_cons, protoStartG, protoCorners, RectCorner.toCoords,
      psiColor, fibWidth2G_A, fibWidth2G_B, fibWidth2G_C, fibWidth2G_D,
      fibHeight2G_A, fibHeight2G_B, fibHeight2G_C, fibHeight2G_D,
      GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhi, GoldenCoord.toReal_zero,
      GoldenCoord.toReal_one, GoldenCoord.toReal_phi, ↓reduceIte, Nat.one_ne_zero] <;>
    nlinarith [hsq]

/-- Last child's shifted decoration end point matches `φ • protoEndG p`. -/
theorem omegaChildren_last_end (p : Proto24) :
    let l := (omegaChildren p).getLast (omegaChildren_nonempty p)
    (l.2.1 + (protoEndG l.1).1, l.2.2 + (protoEndG l.1).2) =
      ((protoEndG p).1.mulPhi, (protoEndG p).2.mulPhi) := by
  have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
    simpa only [sq] using Real.goldenRatio_sq
  cases p <;> apply goldenPair_eq_of_toReal <;>
    simp only [omegaChildren, List.getLast_cons_cons, List.getLast_singleton,
      protoEndG, protoCorners, RectCorner.toCoords, psiColor, fibWidth2G_A, fibWidth2G_B,
      fibWidth2G_C, fibWidth2G_D, fibHeight2G_A, fibHeight2G_B, fibHeight2G_C, fibHeight2G_D,
      GoldenCoord.toReal_add, GoldenCoord.toReal_mulPhi, GoldenCoord.toReal_zero,
      GoldenCoord.toReal_one, GoldenCoord.toReal_phi, ↓reduceIte, Nat.one_ne_zero] <;>
    nlinarith [hsq]

/-- Adjacent children in `omegaChildren p` share their shifted endpoint/startpoint. -/
theorem omegaChildren_adj_chain (p : Proto24) (i : ℕ)
    (hi : i + 1 < (omegaChildren p).length) :
    let a := (omegaChildren p)[i]
    let b := (omegaChildren p)[i + 1]
    (a.2.1 + (protoEndG a.1).1, a.2.2 + (protoEndG a.1).2) =
      (b.2.1 + (protoStartG b.1).1, b.2.2 + (protoStartG b.1).2) := by
  cases p <;>
    (simp only [omegaChildren, List.length_cons, List.length_nil] at hi;
     rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl) <;>
    first
    | omega
    | (apply goldenPair_eq_of_toReal <;>
       simp only [omegaChildren, Nat.zero_add, Nat.reduceAdd,
         List.getElem_cons_zero, List.getElem_cons_succ,
         protoStartG, protoEndG, protoCorners, RectCorner.toCoords, psiColor,
         fibWidth2G_A, fibWidth2G_B, fibWidth2G_C, fibWidth2G_D,
         fibHeight2G_A, fibHeight2G_B, fibHeight2G_C, fibHeight2G_D,
         GoldenCoord.toReal_add, GoldenCoord.toReal_zero, GoldenCoord.toReal_one,
         GoldenCoord.toReal_phi, ↓reduceIte, Nat.one_ne_zero];
       ring)

private def omegaGridA : Proto24 → Proto24 × Proto24 × Proto24 × Proto24
  | .A1p => (.A4m, .B1p, .C1m, .D4p) | .A2p => (.A3p, .B1p, .C1p, .D3m)
  | .A3p => (.A2p, .B2p, .C2m, .D2m) | .A4p => (.A1m, .B2m, .C2m, .D1p)
  | .A1m => (.A4p, .B1m, .C1p, .D4m) | .A2m => (.A3m, .B1m, .C1m, .D3p)
  | .A3m => (.A2m, .B2m, .C2p, .D2p) | .A4m => (.A1p, .B2p, .C2p, .D1m)
  | _ => (.A1p, .B1p, .C1p, .D1p)

private def omegaGridB : Proto24 → Proto24 × Proto24
  | .B1p => (.A1p, .C2p) | .B2p => (.A3p, .C1p)
  | .B1m => (.A1m, .C2m) | .B2m => (.A3m, .C1m) | _ => (.A1p, .C1p)

private def omegaGridC : Proto24 → Proto24 × Proto24
  | .C1p => (.A2p, .B2p) | .C2p => (.A4m, .B1p)
  | .C1m => (.A2m, .B2m) | .C2m => (.A4p, .B1m) | _ => (.A1p, .B1p)

private def omegaGridD : Proto24 → Proto24
  | .D1p => .A1p | .D2p => .A2p | .D3p => .A3p | .D4p => .A4p
  | .D1m => .A1m | .D2m => .A2m | .D3m => .A3m | .D4m => .A4m | _ => .A1p

private lemma omegaGridA_colors (p : Proto24) (hp : psiColor p = .A) :
    psiColor (omegaGridA p).1 = .A ∧ psiColor (omegaGridA p).2.1 = .B ∧
      psiColor (omegaGridA p).2.2.1 = .C ∧ psiColor (omegaGridA p).2.2.2 = .D := by
  cases p <;> simp only [psiColor] at hp <;>
    first | contradiction | simp [omegaGridA, psiColor]

private lemma omegaGridB_colors (p : Proto24) (hp : psiColor p = .B) :
    psiColor (omegaGridB p).1 = .A ∧ psiColor (omegaGridB p).2 = .C := by
  cases p <;> simp only [psiColor] at hp <;>
    first | contradiction | simp [omegaGridB, psiColor]

private lemma omegaGridC_colors (p : Proto24) (hp : psiColor p = .C) :
    psiColor (omegaGridC p).1 = .A ∧ psiColor (omegaGridC p).2 = .B := by
  cases p <;> simp only [psiColor] at hp <;>
    first | contradiction | simp [omegaGridC, psiColor]

private lemma omegaGridD_color (p : Proto24) (hp : psiColor p = .D) :
    psiColor (omegaGridD p) = .A := by
  cases p <;> simp only [psiColor] at hp <;>
    first | contradiction | simp [omegaGridD, psiColor]

private lemma omegaGridA_mem_children (p : Proto24) (hp : psiColor p = .A) :
    ((omegaGridA p).1, 0, 0) ∈ omegaChildren p ∧
      ((omegaGridA p).2.1, 0, .phi) ∈ omegaChildren p ∧
      ((omegaGridA p).2.2.1, .phi, 0) ∈ omegaChildren p ∧
      ((omegaGridA p).2.2.2, .phi, .phi) ∈ omegaChildren p := by
  cases p <;> simp only [psiColor] at hp <;>
    first | contradiction | simp [omegaChildren, omegaGridA]

private lemma omegaGridB_mem_children (p : Proto24) (hp : psiColor p = .B) :
    ((omegaGridB p).1, 0, 0) ∈ omegaChildren p ∧
      ((omegaGridB p).2, .phi, 0) ∈ omegaChildren p := by
  cases p <;> simp only [psiColor] at hp <;>
    first | contradiction | simp [omegaChildren, omegaGridB]

private lemma omegaGridC_mem_children (p : Proto24) (hp : psiColor p = .C) :
    ((omegaGridC p).1, 0, 0) ∈ omegaChildren p ∧
      ((omegaGridC p).2, 0, .phi) ∈ omegaChildren p := by
  cases p <;> simp only [psiColor] at hp <;>
    first | contradiction | simp [omegaChildren, omegaGridC]

private lemma omegaGridD_mem_children (p : Proto24) (hp : psiColor p = .D) :
    (omegaGridD p, 0, 0) ∈ omegaChildren p := by
  cases p <;> simp only [psiColor] at hp <;>
    first | contradiction | simp [omegaChildren, omegaGridD]

private lemma protoTile_support_of_color (q : Proto24) {c : FibLabel2} (hc : psiColor q = c) :
    (protoTile q).support =
      boxSet (vec2 0 0) (vec2 (fibWidth2G c).toReal (fibHeight2G c).toReal) := by
  simp [support_protoTile, hc]

private lemma protoTile_translate_support_of_color (q : Proto24) {c : FibLabel2}
    (hc : psiColor q = c) (sx sy : ℝ) :
    ((protoTile q).translate (pt2 sx sy)).support =
      boxSet (vec2 sx sy)
        (vec2 (sx + (fibWidth2G c).toReal) (sy + (fibHeight2G c).toReal)) := by
  have h := protoTile_translate_support q sx sy
  simpa [hc] using h

/-- Patch `ω(p)` for a prototile `p : Proto24`. -/
noncomputable def omegaPatch (p : Proto24) : TilePatch 2 Proto24 :=
  if hA : psiColor p = .A then
    let q := omegaGridA p
    have hc := omegaGridA_colors p hA
    patch2x2 (protoTile q.1) ((protoTile q.2.1).translate (pt2 0 Real.goldenRatio))
      ((protoTile q.2.2.1).translate (pt2 Real.goldenRatio 0))
      ((protoTile q.2.2.2).translate (pt2 Real.goldenRatio Real.goldenRatio))
      Real.goldenRatio_pos zero_lt_one Real.goldenRatio_pos zero_lt_one
      (by simpa using protoTile_support_of_color _ hc.1)
      (by simpa [add_comm] using protoTile_translate_support_of_color _ hc.2.1 0 Real.goldenRatio)
      (by simpa [add_comm] using
        protoTile_translate_support_of_color _ hc.2.2.1 Real.goldenRatio 0)
      (by simpa [add_comm] using
        protoTile_translate_support_of_color _ hc.2.2.2 Real.goldenRatio Real.goldenRatio)
  else if hB : psiColor p = .B then
    let q := omegaGridB p
    have hc := omegaGridB_colors p hB
    patch2x1 (protoTile q.1) ((protoTile q.2).translate (pt2 Real.goldenRatio 0))
      Real.goldenRatio_pos zero_lt_one Real.goldenRatio_pos
      (by simpa using protoTile_support_of_color _ hc.1)
      (by simpa [add_comm] using protoTile_translate_support_of_color _ hc.2 Real.goldenRatio 0)
  else if hC : psiColor p = .C then
    let q := omegaGridC p
    have hc := omegaGridC_colors p hC
    patch1x2 (protoTile q.1) ((protoTile q.2).translate (pt2 0 Real.goldenRatio))
      Real.goldenRatio_pos Real.goldenRatio_pos zero_lt_one
      (by simpa using protoTile_support_of_color _ hc.1)
      (by simpa [add_comm] using protoTile_translate_support_of_color _ hc.2 0 Real.goldenRatio)
  else
    TilePatch.singleton (protoTile (omegaGridD p))

theorem support_omegaPatch (p : Proto24) :
    (omegaPatch p).support =
      boxSet (vec2 0 0)
        (vec2 (Real.goldenRatio * (fibWidth2G (psiColor p)).toReal)
          (Real.goldenRatio * (fibHeight2G (psiColor p)).toReal)) := by
  have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
    simpa only [sq] using Real.goldenRatio_sq
  cases hp : psiColor p
  · simp only [omegaPatch, hp, ↓reduceDIte]
    rw [support_patch2x2]; simp [hsq]
  · simp only [omegaPatch, hp, ↓reduceDIte, reduceCtorEq]
    rw [support_patch2x1]; simp [hsq]
  · simp only [omegaPatch, hp, ↓reduceDIte, reduceCtorEq]
    rw [support_patch1x2]; simp [hsq]
  · simp only [omegaPatch, hp, ↓reduceDIte, reduceCtorEq, TilePatch.support_singleton,
      support_protoTile, omegaGridD_color p hp]
    simp

/-- The decorated substitution `ω` on the 24 prototiles `{p₁, ..., p₂₄}` with factor `φ`. -/
noncomputable def omegaSub : TileSubstitution 2 Proto24 where
  protoset := Finset.univ.map ⟨protoTile, protoTile_injective⟩
  label_injOn := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at ha hb
    rcases ha with ⟨pa, rfl⟩
    rcases hb with ⟨pb, rfl⟩
    simp only [label_protoTile] at hab
    rw [hab]
  factor := Real.goldenRatio
  one_lt_factor := Real.one_lt_goldenRatio
  rule t := omegaPatch t.label
  support_rule p hp := by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hp
    rcases hp with ⟨q, rfl⟩
    simp only [label_protoTile, support_protoTile]
    rw [support_omegaPatch q, smul_boxSet_zero_two _ _ _ Real.goldenRatio_pos]
  tiles_mem p hp t ht := by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hp
    rcases hp with ⟨q, rfl⟩
    have hmem : ∀ r : Proto24, protoTile r ∈ Finset.univ.map ⟨protoTile, protoTile_injective⟩ :=
      fun r ↦ Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩
    simp only [label_protoTile] at ht
    cases hcol : psiColor q
    · simp only [omegaPatch, hcol, ↓reduceDIte, mem_patch2x2_tiles_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨protoTile (omegaGridA q).1, hmem _, 0, by simp⟩
      · exact ⟨protoTile (omegaGridA q).2.1, hmem _, pt2 0 Real.goldenRatio, rfl⟩
      · exact ⟨protoTile (omegaGridA q).2.2.1, hmem _, pt2 Real.goldenRatio 0, rfl⟩
      · exact ⟨protoTile (omegaGridA q).2.2.2, hmem _,
          pt2 Real.goldenRatio Real.goldenRatio, rfl⟩
    · simp only [omegaPatch, hcol, ↓reduceDIte, reduceCtorEq, mem_patch2x1_tiles_iff] at ht
      rcases ht with rfl | rfl
      · exact ⟨protoTile (omegaGridB q).1, hmem _, 0, by simp⟩
      · exact ⟨protoTile (omegaGridB q).2, hmem _, pt2 Real.goldenRatio 0, rfl⟩
    · simp only [omegaPatch, hcol, ↓reduceDIte, reduceCtorEq, mem_patch1x2_tiles_iff] at ht
      rcases ht with rfl | rfl
      · exact ⟨protoTile (omegaGridC q).1, hmem _, 0, by simp⟩
      · exact ⟨protoTile (omegaGridC q).2, hmem _, pt2 0 Real.goldenRatio, rfl⟩
    · simp only [omegaPatch, hcol, ↓reduceDIte, reduceCtorEq, TilePatch.tiles_singleton,
        Finset.mem_singleton] at ht
      exact ⟨protoTile (omegaGridD q), hmem _, 0, by simp [ht]⟩

@[simp]
theorem mem_omegaSub_protoset_iff (t : EuclideanTile 2 Proto24) :
    t ∈ omegaSub.protoset ↔ ∃ p : Proto24, protoTile p = t := by
  simp [omegaSub]

@[simp]
theorem omegaSub_factor : omegaSub.factor = Real.goldenRatio := by rfl

theorem mem_omegaPatch_tiles_iff (p : Proto24) (t : EuclideanTile 2 Proto24) :
    t ∈ (omegaSub.rule (protoTile p)).tiles ↔
      ∃ x ∈ omegaChildren p,
        t = (protoTile x.1).translate (pt2 x.2.1.toReal x.2.2.toReal) := by
  cases p <;>
    simp only [omegaSub, label_protoTile, omegaPatch, psiColor, ↓reduceDIte, reduceCtorEq,
      omegaGridA, omegaGridB, omegaGridC, omegaGridD, omegaChildren,
      mem_patch2x2_tiles_iff, mem_patch2x1_tiles_iff, mem_patch1x2_tiles_iff,
      TilePatch.tiles_singleton, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, GoldenCoord.toReal_zero, GoldenCoord.toReal_phi,
      pt2_zero_zero, EuclideanTile.translate_zero] <;>
    tauto

/-- Relabeling a Euclidean tile via `f : L₁ → L₂` while preserving its support. -/
def mapTileLabel {n : ℕ} {L₁ L₂ : Type*} (f : L₁ → L₂) (t : EuclideanTile n L₁) :
    EuclideanTile n L₂ where
  support := t.support
  label := f t.label
  homeomorphClosedBall := t.homeomorphClosedBall

@[simp]
theorem mapTileLabel_support {n : ℕ} {L₁ L₂ : Type*} (f : L₁ → L₂) (t : EuclideanTile n L₁) :
    (mapTileLabel f t).support = t.support := by rfl

@[simp]
theorem mapTileLabel_label {n : ℕ} {L₁ L₂ : Type*} (f : L₁ → L₂) (t : EuclideanTile n L₁) :
    (mapTileLabel f t).label = f t.label := by rfl

@[simp]
theorem mapTileLabel_translate {n : ℕ} {L₁ L₂ : Type*} (f : L₁ → L₂) (t : EuclideanTile n L₁)
    (x : EuclideanSpace ℝ (Fin n)) :
    mapTileLabel f (t.translate x) = (mapTileLabel f t).translate x := by
  ext z <;> simp [mapTileLabel]

@[simp]
theorem mapTileLabel_protoTile (p : Proto24) :
    mapTileLabel psiColor (protoTile p) = fibTile2 (psiColor p) := by
  ext x <;> simp [mapTileLabel]

private lemma mem_omegaSub_rule_of_mem_children {p q : Proto24} {ox oy : GoldenCoord}
    (h : (q, ox, oy) ∈ omegaChildren p) :
    (protoTile q).translate (pt2 ox.toReal oy.toReal) ∈ (omegaSub.rule (protoTile p)).tiles :=
  (mem_omegaPatch_tiles_iff p _).mpr ⟨(q, ox, oy), h, rfl⟩

private lemma mem_omegaSub_rule_zero_of_mem_children {p q : Proto24}
    (h : (q, 0, 0) ∈ omegaChildren p) :
    protoTile q ∈ (omegaSub.rule (protoTile p)).tiles := by
  simpa using mem_omegaSub_rule_of_mem_children h

/-- Forgetful projection law `ψ ∘ ω = μ₂` on every 1-supertile (`main.tex:2611-2618`). -/
theorem psi_comp_omega (p : Proto24) :
    (mapTileLabel psiColor) ''
        ((omegaSub.rule (protoTile p)).tiles : Set (EuclideanTile 2 Proto24)) =
      ((fibSub2.rule (fibTile2 (psiColor p))).tiles : Set (EuclideanTile 2 FibLabel2)) := by
  ext t
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [mem_omegaPatch_tiles_iff] at hs
    rcases hs with ⟨⟨q, ox, oy⟩, hq, rfl⟩
    rw [mapTileLabel_translate, mapTileLabel_protoTile]
    cases p <;> simp only [omegaChildren, List.mem_cons, List.not_mem_nil, or_false] at hq
    all_goals
      (first
      | (rcases hq with h1 | h2 | h3 | h4;
         · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [fibSub2_rule, mem_fibPatch2_tiles_iff, psiColor]
         · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [fibSub2_rule, mem_fibPatch2_tiles_iff, psiColor]
         · rcases h3 with ⟨rfl, rfl, rfl⟩; simp [fibSub2_rule, mem_fibPatch2_tiles_iff, psiColor]
         · rcases h4 with ⟨rfl, rfl, rfl⟩; simp [fibSub2_rule, mem_fibPatch2_tiles_iff, psiColor])
      | (rcases hq with h1 | h2;
         · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [fibSub2_rule, mem_fibPatch2_tiles_iff, psiColor]
         · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [fibSub2_rule, mem_fibPatch2_tiles_iff, psiColor])
      | (rcases hq with ⟨rfl, rfl, rfl⟩;
         simp [fibSub2_rule, mem_fibPatch2_tiles_iff, psiColor]))
  · intro ht
    simp only [fibSub2_rule, label_fibTile2, mem_fibPatch2_tiles_iff] at ht
    cases hp : psiColor p <;> simp only [hp] at ht
    · have hm := omegaGridA_mem_children p hp; have hc := omegaGridA_colors p hp
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨_, mem_omegaSub_rule_zero_of_mem_children hm.1, by simp [hc.1]⟩
      · refine ⟨(protoTile (omegaGridA p).2.1).translate (pt2 0 Real.goldenRatio), ?_,
          by simp [hc.2.1]⟩
        simpa using mem_omegaSub_rule_of_mem_children hm.2.1
      · refine ⟨(protoTile (omegaGridA p).2.2.1).translate (pt2 Real.goldenRatio 0), ?_,
          by simp [hc.2.2.1]⟩
        simpa using mem_omegaSub_rule_of_mem_children hm.2.2.1
      · refine ⟨(protoTile (omegaGridA p).2.2.2).translate
            (pt2 Real.goldenRatio Real.goldenRatio), ?_, by simp [hc.2.2.2]⟩
        simpa using mem_omegaSub_rule_of_mem_children hm.2.2.2
    · have hm := omegaGridB_mem_children p hp; have hc := omegaGridB_colors p hp
      rcases ht with rfl | rfl
      · exact ⟨_, mem_omegaSub_rule_zero_of_mem_children hm.1, by simp [hc.1]⟩
      · refine ⟨(protoTile (omegaGridB p).2).translate (pt2 Real.goldenRatio 0), ?_,
          by simp [hc.2]⟩
        simpa using mem_omegaSub_rule_of_mem_children hm.2
    · have hm := omegaGridC_mem_children p hp; have hc := omegaGridC_colors p hp
      rcases ht with rfl | rfl
      · exact ⟨_, mem_omegaSub_rule_zero_of_mem_children hm.1, by simp [hc.1]⟩
      · refine ⟨(protoTile (omegaGridC p).2).translate (pt2 0 Real.goldenRatio), ?_,
          by simp [hc.2]⟩
        simpa using mem_omegaSub_rule_of_mem_children hm.2
    · subst ht
      exact ⟨protoTile (omegaGridD p),
        mem_omegaSub_rule_zero_of_mem_children (omegaGridD_mem_children p hp),
        by simp [omegaGridD_color p hp]⟩

end Papers.arxiv_2406_05583
