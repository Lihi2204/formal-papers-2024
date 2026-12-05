module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha Du Preez, William Q. Erickson,
   Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski,
   Kyle Rosengartner, "Robinson-Schensted shapes arising from cycle decompositions",
   arXiv:2412.18058 (v1), https://arxiv.org/abs/2412.18058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18058.AdmissibleTableaux
public import Papers.arxiv_2412_18058.ColorTour

/-!
# $\alpha$-Colorings and Two-Color Helper API

Formalizes Definition 4.1 (`AlphaColoring`) and Lemma 4.2
(`IsAdmissible.mem_attainableShapes_of_alphaColoring`, `mem_attainableShapes_of_alphaColoring`) of
`arXiv:2412.18058v1`, together with the `BoxColor` / `redCellsColor` 2-color API, under standard
Lean axioms inside `namespace Papers.arxiv_2412_18058`.

## Main declarations

- `Papers.arxiv_2412_18058.BoxColor`: two-color enum (`.blue`, `.red`) with `opp` and `choose`.
- `Papers.arxiv_2412_18058.colorFiber`, `Papers.arxiv_2412_18058.colorCellsPerm`,
  `Papers.arxiv_2412_18058.colorPermutedTableau`: color fibers and per-color cyclic arrow
  permutations on `↥μ.cells`.
- `Papers.arxiv_2412_18058.AlphaColoring`, `Papers.arxiv_2412_18058.AlphaColoring.assocPerm`:
  $\alpha$-colorings of $Q^\uparrow$ and their associated permutations
  $\sigma \in \mathcal{C}_\alpha$.
- `Papers.arxiv_2412_18058.IsAdmissible.mem_attainableShapes_of_alphaColoring`,
  `Papers.arxiv_2412_18058.mem_attainableShapes_of_alphaColoring`: Lemma 4.2.
- `Papers.arxiv_2412_18058.redCellsColor`, `Papers.arxiv_2412_18058.AlphaColoring.ofBoxColor`,
  `Papers.arxiv_2412_18058.AlphaColoring.ofRedCells`: 2-color `AlphaColoring` constructors.

## Source correspondence

Formalizes Section 4.1 (`main.tex:707-790`) of `arXiv:2412.18058v1`:

- `\label{def: alpha coloring}` (`main.tex:711-728`): `AlphaColoring`, `AlphaColoring.assocPerm`.
- `\label{lemma:assoc perm}` (`main.tex:730-790`): `AlphaColoring.assocPerm_mem_conjClass`,
  `AlphaColoring.rsk_assocPerm`, `AlphaColoring.rskShape_assocPerm`,
  `IsAdmissible.mem_attainableShapes_of_alphaColoring`, `mem_attainableShapes_of_alphaColoring`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2412_18058
open TauCeti

/-! ### Definition 4.1 ($\alpha$-colorings) and Lemma 4.2 -/

/-- Two-color type (`blue` = $c_1$, `red` = $c_2$) for Section 4 colorings. -/
inductive BoxColor : Type
  | blue : BoxColor
  | red : BoxColor
  deriving DecidableEq, Repr

/-- Opposite color of a `BoxColor`. -/
def BoxColor.opp : BoxColor → BoxColor
  | .blue => .red
  | .red => .blue

/-- Selects `vBlue` on `.blue` and `vRed` on `.red`. -/
def BoxColor.choose {α : Type*} (c : BoxColor) (vBlue vRed : α) : α :=
  match c with | .blue => vBlue | .red => vRed

/-- `BoxColor.blue.opp = .red`. -/
@[simp, grind =] theorem BoxColor.opp_blue : BoxColor.blue.opp = .red := by rfl
/-- `BoxColor.red.opp = .blue`. -/
@[simp, grind =] theorem BoxColor.opp_red : BoxColor.red.opp = .blue := by rfl
/-- `c.opp.opp = c`. -/
@[simp, grind =] theorem BoxColor.opp_opp (c : BoxColor) : c.opp.opp = c := by cases c <;> rfl
/-- `BoxColor.blue.choose b r = b`. -/
@[simp, grind =] theorem BoxColor.choose_blue {α : Type*} (b r : α) :
    BoxColor.blue.choose b r = b := by rfl
/-- `BoxColor.red.choose b r = r`. -/
@[simp, grind =] theorem BoxColor.choose_red {α : Type*} (b r : α) :
    BoxColor.red.choose b r = r := by rfl
/-- `c.opp.choose r b = c.choose b r`. -/
@[simp, grind =] theorem BoxColor.opp_choose_swap {α : Type*} (c : BoxColor) (b r : α) :
    c.opp.choose r b = c.choose b r := by cases c <;> rfl
/-- `c.opp ≠ c`. -/
theorem BoxColor.opp_ne_self (c : BoxColor) : c.opp ≠ c := by cases c <;> decide

/-- Finite enumeration of `BoxColor`. -/
instance instFintypeBoxColor : Fintype BoxColor where
  elems := {.blue, .red}
  complete c := by cases c <;> simp

/-- Fiber of cells of `μ` assigned color `c` by `color : ↥μ.cells → ι`. -/
def colorFiber (μ : YoungDiagram) {ι : Type*} [DecidableEq ι] (color : ↥μ.cells → ι) (c : ι) :
    Finset ↥μ.cells := Finset.univ.filter (color · = c)

/-- Membership in `colorFiber μ color c`. -/
@[simp, grind =] theorem mem_colorFiber {μ : YoungDiagram} {ι : Type*} [DecidableEq ι]
    {color : ↥μ.cells → ι} {c : ι} {u : ↥μ.cells} :
    u ∈ colorFiber μ color c ↔ color u = c := by simp [colorFiber]

/-- Combined cell permutation applying `colorCellCycle` independently on each color fiber. -/
def colorCellsPerm (μ : YoungDiagram) {ι : Type*} [DecidableEq ι] (color : ↥μ.cells → ι) :
    Equiv.Perm ↥μ.cells where
  toFun u := colorCellCycle μ (colorFiber μ color (color u)) u
  invFun u := (colorCellCycle μ (colorFiber μ color (color u)))⁻¹ u
  left_inv u := by
    have hm : colorCellCycle μ (colorFiber μ color (color u)) u ∈ colorFiber μ color (color u) :=
      colorCellCycle_mem_iff.mpr (mem_colorFiber.mpr rfl)
    dsimp only; rw [mem_colorFiber.mp hm]; simp
  right_inv u := by
    have hm : (colorCellCycle μ (colorFiber μ color (color u)))⁻¹ u ∈
        colorFiber μ color (color u) := colorCellCycle_inv_mem_iff.mpr (mem_colorFiber.mpr rfl)
    dsimp only; rw [mem_colorFiber.mp hm]; simp

/-- Evaluating `colorCellsPerm`. -/
@[simp, grind =] theorem colorCellsPerm_apply (μ : YoungDiagram) {ι : Type*} [DecidableEq ι]
    (color : ↥μ.cells → ι) (u : ↥μ.cells) :
    colorCellsPerm μ color u = colorCellCycle μ (colorFiber μ color (color u)) u := by rfl

/-- Evaluating `(colorCellsPerm μ color)⁻¹`. -/
@[simp, grind =] theorem colorCellsPerm_inv_apply (μ : YoungDiagram) {ι : Type*} [DecidableEq ι]
    (color : ↥μ.cells → ι) (u : ↥μ.cells) :
    (colorCellsPerm μ color)⁻¹ u = (colorCellCycle μ (colorFiber μ color (color u)))⁻¹ u := by rfl

/-- Tableau obtained from `colReverse t` by moving entries along `colorCellsPerm μ color`. -/
def colorPermutedTableau {μ : YoungDiagram} (t : YoungTableau μ) {ι : Type*} [DecidableEq ι]
    (color : ↥μ.cells → ι) : YoungTableau μ :=
  (colorCellsPerm μ color).symm.trans (colReverse t)

/-- Evaluating `colorPermutedTableau` at cell `u`. -/
@[simp, grind =] theorem colorPermutedTableau_apply {μ : YoungDiagram} (t : YoungTableau μ)
    {ι : Type*} [DecidableEq ι] (color : ↥μ.cells → ι) (u : ↥μ.cells) :
    colorPermutedTableau t color u =
      colReverse t ((colorCellCycle μ (colorFiber μ color (color u)))⁻¹ u) := by rfl

private theorem color_colorCellsPerm (μ : YoungDiagram) {ι : Type*} [DecidableEq ι]
    (col : ↥μ.cells → ι) (u : ↥μ.cells) : col (colorCellsPerm μ col u) = col u := by
  rw [colorCellsPerm_apply]
  exact mem_colorFiber.mp (colorCellCycle_mem_iff.mpr (mem_colorFiber.mpr rfl))

private theorem color_colorCellsPerm_inv (μ : YoungDiagram) {ι : Type*} [DecidableEq ι]
    (col : ↥μ.cells → ι) (u : ↥μ.cells) : col ((colorCellsPerm μ col)⁻¹ u) = col u := by
  rw [colorCellsPerm_inv_apply]
  exact mem_colorFiber.mp (colorCellCycle_inv_mem_iff.mpr (mem_colorFiber.mpr rfl))

private theorem color_zpow_colorCellsPerm (μ : YoungDiagram) {ι : Type*} [DecidableEq ι]
    (col : ↥μ.cells → ι) (z : ℤ) (u : ↥μ.cells) :
    col (((colorCellsPerm μ col) ^ z) u) = col u := by
  induction z using Int.induction_on generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, color_colorCellsPerm μ col]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, color_colorCellsPerm_inv μ col]

private theorem pow_colorCellsPerm_eq_pow_colorCellCycle (μ : YoungDiagram) {ι : Type*}
    [DecidableEq ι] (col : ↥μ.cells → ι) (i : ι)
    (hlen : 0 < (colorTour μ (colorFiber μ col i)).length) (k : ℕ) :
    ((colorCellsPerm μ col) ^ k) ((colorTour μ (colorFiber μ col i))[0]'hlen) =
      (colorCellCycle μ (colorFiber μ col i) ^ k)
        ((colorTour μ (colorFiber μ col i))[0]'hlen) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hc : col (((colorCellsPerm μ col) ^ k)
        ((colorTour μ (colorFiber μ col i))[0]'hlen)) = i := by
      rw [← zpow_natCast, color_zpow_colorCellsPerm μ col]
      exact mem_colorFiber.mp (mem_colorTour.mp (List.getElem_mem hlen))
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      colorCellsPerm_apply, hc, ih]

private theorem fullCycleType_colorCellsPerm (μ : YoungDiagram) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (col : ↥μ.cells → ι) (hpos : ∀ i, 0 < (colorFiber μ col i).card) :
    (colorCellsPerm μ col).fullCycleType =
      Finset.univ.val.map fun i ↦ (colorFiber μ col i).card := by
  have hm : ∀ u v, (colorCellsPerm μ col).SameCycle u v ↔ col u = col v := fun u v ↦
    ⟨fun ⟨z, hz⟩ ↦ hz ▸ (color_zpow_colorCellsPerm μ col z u).symm, fun hcol ↦ by
      set i := col u
      have hlen : 0 < (colorTour μ (colorFiber μ col i)).length := by
        rw [length_colorTour]; exact hpos i
      have hsc : ∀ w : ↥μ.cells, col w = i →
          (colorCellsPerm μ col).SameCycle
            ((colorTour μ (colorFiber μ col i))[0]'hlen) w := fun w hw ↦ by
        obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem (mem_colorTour.mpr (mem_colorFiber.mpr hw))
        refine ⟨(k : ℤ), ?_⟩
        rw [zpow_natCast, pow_colorCellsPerm_eq_pow_colorCellCycle μ col i hlen k,
          colorCellCycle_def, List.formPerm_pow_apply_getElem _ (nodup_colorTour μ _) k 0 hlen]
        exact (congrArg (colorTour μ _).get
          (Fin.ext (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hk))).trans hwk
      exact (hsc u rfl).symm.trans (hsc v hcol.symm)⟩
  rw [Equiv.Perm.fullCycleType_eq_map_card_filter (colorCellsPerm μ col) col hm]
  refine Multiset.map_congr (congrArg Finset.val ?_) fun i _ ↦ congrArg Finset.card ?_
  · ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hpos i); exact ⟨u, mem_colorFiber.mp hu⟩
  · ext x; simp [colorFiber]

/-- An $\alpha$-coloring of $Q^\uparrow$ (Definition 4.1). -/
structure AlphaColoring {n : ℕ} (α lam : n.Partition)
    (Q : StandardYoungTableau (YoungDiagram.ofPartition lam)) where
  /-- Shape `lam` belongs to `boundingBox α`. -/
  mem_boundingBox : lam ∈ boundingBox α
  /-- Assignment of each cell to one of the `r` colors. -/
  color : ↥(YoungDiagram.ofPartition lam).cells → Fin α.parts.card
  /-- Color `i` has `(α.parts.sort (· ≥ ·))[i]` boxes. -/
  card_colorFiber : ∀ i : Fin α.parts.card,
    (colorFiber (YoungDiagram.ofPartition lam) color i).card =
      (α.parts.sort (· ≥ ·))[i.val]'(by simp)
  /-- Standard Young tableau $P \in \mathrm{SYT}(\lambda)$ obtained from the arrow tours. -/
  permutedSYT : StandardYoungTableau (YoungDiagram.ofPartition lam)
  /-- `permutedSYT` equals `colorPermutedTableau Q.toTableau color`. -/
  toTableau_permutedSYT : permutedSYT.toTableau = colorPermutedTableau Q.toTableau color

/-- The associated permutation $\sigma \in S_n$ of an `AlphaColoring` (`P = σ · Q^\uparrow`). -/
noncomputable def AlphaColoring.assocPerm {n : ℕ} {α lam : n.Partition}
    {Q : StandardYoungTableau (YoungDiagram.ofPartition lam)} (C : AlphaColoring α lam Q) :
    Equiv.Perm (Fin n) :=
  ((colReverse Q.toTableau).trans (finCongr (YoungDiagram.card_ofPartition lam))).permCongr
    (colorCellsPerm (YoungDiagram.ofPartition lam) C.color)⁻¹

/-- Defining equation for `AlphaColoring.assocPerm`. -/
theorem AlphaColoring.assocPerm_def {n : ℕ} {α lam : n.Partition}
    {Q : StandardYoungTableau (YoungDiagram.ofPartition lam)} (C : AlphaColoring α lam Q) :
    C.assocPerm =
      ((colReverse Q.toTableau).trans (finCongr (YoungDiagram.card_ofPartition lam))).permCongr
        (colorCellsPerm (YoungDiagram.ofPartition lam) C.color)⁻¹ := by rfl

/-- `C.permutedSYT.toTableau = relabelOfCard _ C.assocPerm (colReverse Q.toTableau)`. -/
theorem AlphaColoring.toTableau_permutedSYT_eq_relabelOfCard {n : ℕ} {α lam : n.Partition}
    {Q : StandardYoungTableau (YoungDiagram.ofPartition lam)} (C : AlphaColoring α lam Q) :
    C.permutedSYT.toTableau =
      relabelOfCard (YoungDiagram.card_ofPartition lam) C.assocPerm (colReverse Q.toTableau) := by
  rw [C.toTableau_permutedSYT, C.assocPerm_def]
  exact Equiv.ext fun u ↦ (relabelOfCard_permCongr_apply _ _ _ u).symm

/-- For every `AlphaColoring`, `C.assocPerm` belongs to `conjClass α` ($\mathcal{C}_\alpha$). -/
theorem AlphaColoring.assocPerm_mem_conjClass {n : ℕ} {α lam : n.Partition}
    {Q : StandardYoungTableau (YoungDiagram.ofPartition lam)} (C : AlphaColoring α lam Q) :
    C.assocPerm ∈ conjClass α := by
  rw [mem_conjClass_iff, C.assocPerm_def, Equiv.Perm.fullCycleType_permCongr,
    Equiv.Perm.fullCycleType_inv,
    fullCycleType_colorCellsPerm _ C.color fun i ↦ by
      rw [C.card_colorFiber i]
      exact α.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _))]
  set s := α.parts.sort (· ≥ ·)
  have hslen : s.length = α.parts.card := Multiset.length_sort _
  have hval : (Finset.univ : Finset (Fin α.parts.card)).val = ↑(List.finRange α.parts.card) := rfl
  rw [hval, Multiset.map_coe]
  have hlist : (List.finRange α.parts.card).map
      (fun i : Fin α.parts.card ↦ (colorFiber (YoungDiagram.ofPartition lam) C.color i).card) = s :=
    List.ext_getElem (by simp [hslen]) fun k hk₁ hk₂ ↦ by
      simp only [List.getElem_map, List.getElem_finRange]
      exact C.card_colorFiber ⟨k, by simpa using hk₁⟩
  rw [hlist]; exact α.parts.sort_eq (· ≥ ·)

/-- When `Q` is admissible, `TauCeti.rsk n C.assocPerm = ⟨lam, C.permutedSYT, Q⟩`. -/
theorem AlphaColoring.rsk_assocPerm {n : ℕ} {α lam : n.Partition}
    {Q : StandardYoungTableau (YoungDiagram.ofPartition lam)} (C : AlphaColoring α lam Q)
    (hQ : IsAdmissible Q) : TauCeti.rsk n C.assocPerm = ⟨lam, C.permutedSYT, Q⟩ :=
  hQ.rsk_eq_of_relabelOfCard C.toTableau_permutedSYT_eq_relabelOfCard

/-- When `Q` is admissible, `rskShape C.assocPerm = lam`. -/
theorem AlphaColoring.rskShape_assocPerm {n : ℕ} {α lam : n.Partition}
    {Q : StandardYoungTableau (YoungDiagram.ofPartition lam)} (C : AlphaColoring α lam Q)
    (hQ : IsAdmissible Q) : rskShape C.assocPerm = lam :=
  hQ.rskShape_eq_of_relabelOfCard C.toTableau_permutedSYT_eq_relabelOfCard

/-- Lemma 4.2: if `Q` is admissible and `Q^\uparrow` admits an
`AlphaColoring α lam Q`, then `lam ∈ attainableShapes α`. -/
theorem IsAdmissible.mem_attainableShapes_of_alphaColoring {n : ℕ} {α lam : n.Partition}
    {Q : StandardYoungTableau (YoungDiagram.ofPartition lam)} (hQ : IsAdmissible Q)
    (hcol : Nonempty (AlphaColoring α lam Q)) : lam ∈ attainableShapes α := by
  obtain ⟨C⟩ := hcol
  exact mem_attainableShapes_iff.mpr
    ⟨C.assocPerm, mem_conjClass_iff.mp C.assocPerm_mem_conjClass, C.rskShape_assocPerm hQ⟩

/-- Standalone form of Lemma 4.2. -/
theorem mem_attainableShapes_of_alphaColoring {n : ℕ} {α lam : n.Partition}
    {Q : StandardYoungTableau (YoungDiagram.ofPartition lam)} (hQ : IsAdmissible Q)
    (hcol : Nonempty (AlphaColoring α lam Q)) : lam ∈ attainableShapes α :=
  hQ.mem_attainableShapes_of_alphaColoring hcol

/-- Two-color assignment given a finset `redCells` of red boxes (`redCellsᶜ` is blue). -/
def redCellsColor {μ : YoungDiagram} (redCells : Finset ↥μ.cells) (c : ↥μ.cells) : BoxColor :=
  if c ∈ redCells then .red else .blue

/-- Unapplied defining equation for `redCellsColor`. -/
theorem redCellsColor_def {μ : YoungDiagram} (redCells : Finset ↥μ.cells) :
    redCellsColor redCells = fun c ↦ if c ∈ redCells then .red else .blue := by rfl

/-- Evaluation of `redCellsColor` at a cell `c`. -/
@[simp, grind =] theorem redCellsColor_apply {μ : YoungDiagram} (redCells : Finset ↥μ.cells)
    (c : ↥μ.cells) : redCellsColor redCells c = if c ∈ redCells then .red else .blue := by rfl

/-- Red fiber of `redCellsColor redCells`. -/
@[simp, grind =] theorem colorFiber_redCellsColor_red {μ : YoungDiagram}
    (redCells : Finset ↥μ.cells) : colorFiber μ (redCellsColor redCells) .red = redCells := by
  ext c; simp [redCellsColor]

/-- Blue fiber of `redCellsColor redCells`. -/
@[simp, grind =] theorem colorFiber_redCellsColor_blue {μ : YoungDiagram}
    (redCells : Finset ↥μ.cells) : colorFiber μ (redCellsColor redCells) .blue = redCellsᶜ := by
  ext c; simp [redCellsColor]

/-- Ergonomic 2-color constructor for `AlphaColoring` from `col : ↥μ.cells → BoxColor` when
`α.parts.sort (· ≥ ·) = [a₁, a₂]`. -/
def AlphaColoring.ofBoxColor {n a₁ a₂ : ℕ} {α lam : n.Partition}
    {Q : StandardYoungTableau (YoungDiagram.ofPartition lam)}
    (hBox : lam ∈ boundingBox α) (hα : α.parts.sort (· ≥ ·) = [a₁, a₂])
    (col : ↥(YoungDiagram.ofPartition lam).cells → BoxColor)
    (hRed : (colorFiber (YoungDiagram.ofPartition lam) col .red).card = a₂)
    (hrow : ∀ ⦃i j₁ j₂ : ℕ⦄ (hj : j₁ < j₂) (hc : (i, j₂) ∈ YoungDiagram.ofPartition lam),
      colorPermutedTableau Q.toTableau col
          ⟨(i, j₁), (YoungDiagram.ofPartition lam).up_left_mem le_rfl hj.le hc⟩ <
        colorPermutedTableau Q.toTableau col ⟨(i, j₂), hc⟩)
    (hcol : ∀ ⦃i₁ i₂ j : ℕ⦄ (hi : i₁ < i₂) (hc : (i₂, j) ∈ YoungDiagram.ofPartition lam),
      colorPermutedTableau Q.toTableau col
          ⟨(i₁, j), (YoungDiagram.ofPartition lam).up_left_mem hi.le le_rfl hc⟩ <
        colorPermutedTableau Q.toTableau col ⟨(i₂, j), hc⟩) :
    AlphaColoring α lam Q :=
  let hcard_α : α.parts.card = 2 := by have := congrArg List.length hα; simpa using this
  let color' : ↥(YoungDiagram.ofPartition lam).cells → Fin α.parts.card :=
    fun u ↦ Fin.cast hcard_α.symm ((col u).choose (0 : Fin 2) 1)
  have hfib : ∀ u, colorFiber (YoungDiagram.ofPartition lam) color' (color' u) =
      colorFiber (YoungDiagram.ofPartition lam) col (col u) := fun u ↦ by
    ext v; rw [mem_colorFiber, mem_colorFiber, Fin.ext_iff]; dsimp only [color']
    rw [Fin.val_cast, Fin.val_cast]; cases col v <;> cases col u <;> decide
  have htab_eq : colorPermutedTableau Q.toTableau color' = colorPermutedTableau Q.toTableau col :=
    Equiv.ext fun u ↦ by simp [hfib u]
  { mem_boundingBox := hBox
    color := color'
    card_colorFiber := fun ⟨i, hi⟩ ↦ by
      have hi2 : i < 2 := hcard_α ▸ hi
      have hsum_α : a₁ + a₂ = n := by
        have hs : (α.parts.sort (· ≥ ·)).sum = n := by
          rw [← Multiset.sum_coe, α.parts.sort_eq (· ≥ ·), α.parts_sum]
        rw [hα] at hs; simpa using hs
      have htot : (colorFiber (YoungDiagram.ofPartition lam) col .red).card +
          (colorFiber (YoungDiagram.ofPartition lam) col .blue).card = n := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun u : ↥(YoungDiagram.ofPartition lam).cells ↦ col u = .red)
        have hnot : (Finset.univ.filter fun u ↦ ¬ col u = .red) =
            colorFiber (YoungDiagram.ofPartition lam) col .blue := by
          ext u; cases hc : col u <;> simp [hc]
        rw [hnot, Finset.card_univ, Fintype.card_coe] at h1
        exact h1.trans (YoungDiagram.card_ofPartition lam)
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · have h0 : colorFiber (YoungDiagram.ofPartition lam) color' ⟨0, hi⟩ =
            colorFiber (YoungDiagram.ofPartition lam) col .blue := by
          ext u; rw [mem_colorFiber, mem_colorFiber, Fin.ext_iff]; dsimp only [color']
          rw [Fin.val_cast]; cases col u <;> decide
        simp [h0, hα]; omega
      · have h1 : colorFiber (YoungDiagram.ofPartition lam) color' ⟨1, hi⟩ =
            colorFiber (YoungDiagram.ofPartition lam) col .red := by
          ext u; rw [mem_colorFiber, mem_colorFiber, Fin.ext_iff]; dsimp only [color']
          rw [Fin.val_cast]; cases col u <;> decide
        simp [h1, hα, hRed]
    permutedSYT :=
      { toTableau := colorPermutedTableau Q.toTableau color'
        row_strict' := by rw [htab_eq]; exact @hrow
        col_strict' := by rw [htab_eq]; exact @hcol }
    toTableau_permutedSYT := rfl }

/-- Ergonomic 2-color constructor for `AlphaColoring` from `redCells : Finset ↥μ.cells` with
`redCells.card = a₂`. -/
def AlphaColoring.ofRedCells {n a₁ a₂ : ℕ} {α lam : n.Partition}
    {Q : StandardYoungTableau (YoungDiagram.ofPartition lam)}
    (hBox : lam ∈ boundingBox α) (hα : α.parts.sort (· ≥ ·) = [a₁, a₂])
    (redCells : Finset ↥(YoungDiagram.ofPartition lam).cells) (hRed : redCells.card = a₂)
    (hrow : ∀ ⦃i j₁ j₂ : ℕ⦄ (hj : j₁ < j₂) (hc : (i, j₂) ∈ YoungDiagram.ofPartition lam),
      colorPermutedTableau Q.toTableau (redCellsColor redCells)
          ⟨(i, j₁), (YoungDiagram.ofPartition lam).up_left_mem le_rfl hj.le hc⟩ <
        colorPermutedTableau Q.toTableau (redCellsColor redCells) ⟨(i, j₂), hc⟩)
    (hcol : ∀ ⦃i₁ i₂ j : ℕ⦄ (hi : i₁ < i₂) (hc : (i₂, j) ∈ YoungDiagram.ofPartition lam),
      colorPermutedTableau Q.toTableau (redCellsColor redCells)
          ⟨(i₁, j), (YoungDiagram.ofPartition lam).up_left_mem hi.le le_rfl hc⟩ <
        colorPermutedTableau Q.toTableau (redCellsColor redCells) ⟨(i₂, j), hc⟩) :
    AlphaColoring α lam Q :=
  AlphaColoring.ofBoxColor hBox hα (redCellsColor redCells) (by simpa using hRed) hrow hcol

end Papers.arxiv_2412_18058
