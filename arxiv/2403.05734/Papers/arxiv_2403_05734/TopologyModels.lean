module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Habib, Dylan Helliwell, "Cassini
   sets in taxicab geometry", arXiv:2403.05734, https://arxiv.org/abs/2403.05734. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Topology.JordanCurve.Basic
public import Papers.arxiv_2403_05734.RegionalDescription

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Square Models, Two-Graph Loops, and Supercritical Cassini Curves

This module develops the topological infrastructure for the global classification of taxicab
Cassini sets under standard Lean axioms:
* two-graph loop homeomorphisms from `Circle` onto compact graphs $x_2 \in \{f_-(x_1), f_+(x_1)\}$
  over $[a, b]$ meeting at their endpoints, together with compact closed-cover gluing for pairs of
  homeomorphisms;
* the canonical compact models `unitSquareRight`, `twoSquaresSharingEdge`, and
  `twoSquaresSharingVertex` in `TaxicabPlane`, with Jordan-curve and intersection theorems for
  their constituent square boundaries;
* vertical-slice monotonicity of the focal distance product in standard position and the proof that
  $K(p, q; r)$ is a Jordan curve whenever $r > r^* = \frac{1}{2} d(p, q)$.

## Main declarations

* `Papers.arxiv_2403_05734.unitSquareRight`,
  `Papers.arxiv_2403_05734.twoSquaresSharingEdge`,
  `Papers.arxiv_2403_05734.twoSquaresSharingVertex`: canonical compact topological models in
  `TaxicabPlane`.
* `Papers.arxiv_2403_05734.isJordanCurve_twoSquaresSharingEdge_parts`,
  `Papers.arxiv_2403_05734.isJordanCurve_twoSquaresSharingVertex_parts`: Jordan-curve and
  shared-interface properties of the two-square topological models.
* `Papers.arxiv_2403_05734.isJordanCurve_cassiniSet_of_gt`: for $r > r^*$, $K(p, q; r)$ is a
  Jordan curve.

## Source correspondence

* Section `\label{descriptionsec}` of `arXiv:2403.05734v1`.
-/

public section

namespace Papers.arxiv_2403_05734

/-! ### Coordinate continuity and compact box boundaries -/

/-- Projection onto the first coordinate of `TaxicabPlane` is continuous. -/
theorem continuous_fst_tp : Continuous (fun x : TaxicabPlane ↦ x.fst) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 1 ℝ ℝ)

/-- Projection onto the second coordinate of `TaxicabPlane` is continuous. -/
theorem continuous_snd_tp : Continuous (fun x : TaxicabPlane ↦ x.snd) :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 1 ℝ ℝ)

/-- Constructing a point `pt (f z) (g z)` in `TaxicabPlane` from continuous coordinates is
continuous. -/
theorem continuous_pt {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z ↦ pt (f z) (g z)) := by
  have heq : (fun z ↦ pt (f z) (g z)) = fun z ↦ WithLp.toLp 1 (f z, g z) :=
    funext fun z ↦ taxicabPlane_ext (by simp) (by simp)
  rw [heq]
  exact (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp (hf.prodMk hg)

/-- Antipodal negation `x ↦ -x` on `TaxicabPlane` as a homeomorphism. -/
def negHomeomorph : TaxicabPlane ≃ₜ TaxicabPlane where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

@[simp] theorem negHomeomorph_apply (x : TaxicabPlane) : negHomeomorph x = -x := by rfl

@[simp] theorem negHomeomorph_symm : negHomeomorph.symm = negHomeomorph := by rfl

private lemma isCompact_boxIcc (a b c d : ℝ) :
    IsCompact {x : TaxicabPlane | x.fst ∈ Set.Icc a b ∧ x.snd ∈ Set.Icc c d} := by
  change IsCompact ((WithLp.homeomorphProd 1 ℝ ℝ) ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d))
  exact (WithLp.homeomorphProd 1 ℝ ℝ).isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

private lemma isCompact_frontier_boxIcc (a b c d : ℝ) :
    IsCompact (frontier {x : TaxicabPlane | x.fst ∈ Set.Icc a b ∧ x.snd ∈ Set.Icc c d}) :=
  (isCompact_boxIcc a b c d).of_isClosed_subset isClosed_frontier
    (frontier_subset_iff_isClosed.mpr (isCompact_boxIcc a b c d).isClosed)

/-- Explicit description of the frontier of an axis-aligned closed rectangle in `TaxicabPlane`. -/
theorem frontier_boxIcc (a b c d : ℝ) :
    frontier {x : TaxicabPlane | x.fst ∈ Set.Icc a b ∧ x.snd ∈ Set.Icc c d} =
      {x : TaxicabPlane | x.fst ∈ Set.Icc a b ∧ x.snd ∈ Set.Icc c d ∧
        (x.fst = a ∨ x.fst = b ∨ x.snd = c ∨ x.snd = d)} := by
  let B : Set TaxicabPlane := {x | x.fst ∈ Set.Icc a b ∧ x.snd ∈ Set.Icc c d}
  have hcl : IsClosed B := (isCompact_boxIcc a b c d).isClosed
  have hint : interior B = {x : TaxicabPlane | x.fst ∈ Set.Ioo a b ∧ x.snd ∈ Set.Ioo c d} := by
    change interior ((WithLp.homeomorphProd 1 ℝ ℝ) ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d)) = _
    rw [← (WithLp.homeomorphProd 1 ℝ ℝ).preimage_interior, interior_prod_eq, interior_Icc,
      interior_Icc]
    rfl
  change frontier B = _
  rw [hcl.frontier_eq, hint]
  ext x
  simp only [B, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo]
  refine ⟨fun ⟨⟨⟨h1a, h1b⟩, ⟨h2c, h2d⟩⟩, hnot⟩ ↦ ⟨⟨h1a, h1b⟩, ⟨h2c, h2d⟩, ?_⟩,
    fun ⟨h1, h2, hor⟩ ↦ ⟨⟨h1, h2⟩, fun ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ ↦ ?_⟩⟩
  · by_contra hne
    push Not at hne
    exact hnot ⟨⟨lt_of_le_of_ne h1a hne.1.symm, lt_of_le_of_ne h1b hne.2.1⟩,
      ⟨lt_of_le_of_ne h2c hne.2.2.1.symm, lt_of_le_of_ne h2d hne.2.2.2⟩⟩
  · rcases hor with rfl | rfl | rfl | rfl <;> linarith

/-! ### Two-graph loop homeomorphisms and compact closed-cover gluing -/

/-- The subset of `TaxicabPlane` formed by two graphs $x_2 = f_L(x_1)$ and $x_2 = f_U(x_1)$ over
the closed interval $[a, b]$. -/
def twoGraphSet (a b : ℝ) (fL fU : ℝ → ℝ) : Set TaxicabPlane :=
  {x | x.fst ∈ Set.Icc a b ∧ (x.snd = fL x.fst ∨ x.snd = fU x.fst)}

theorem twoGraphSet_def (a b : ℝ) (fL fU : ℝ → ℝ) :
    twoGraphSet a b fL fU =
      {x | x.fst ∈ Set.Icc a b ∧ (x.snd = fL x.fst ∨ x.snd = fU x.fst)} := by rfl

@[simp, grind =] theorem mem_twoGraphSet_iff {a b : ℝ} {fL fU : ℝ → ℝ} {x : TaxicabPlane} :
    x ∈ twoGraphSet a b fL fU ↔
      x.fst ∈ Set.Icc a b ∧ (x.snd = fL x.fst ∨ x.snd = fU x.fst) := by rfl

private noncomputable def twoGraphX (a b : ℝ) (z : Circle) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * (z : ℂ).re

private noncomputable def twoGraphMap (a b : ℝ) (fL fU : ℝ → ℝ) (z : Circle) : TaxicabPlane :=
  if (z : ℂ).im ≤ 0 then pt (twoGraphX a b z) (fL (twoGraphX a b z))
  else pt (twoGraphX a b z) (fU (twoGraphX a b z))

private lemma twoGraphMap_fst (a b : ℝ) (fL fU : ℝ → ℝ) (z : Circle) :
    (twoGraphMap a b fL fU z).fst = twoGraphX a b z := by
  simp only [twoGraphMap]; split_ifs <;> simp

private lemma twoGraphMap_mem {a b : ℝ} (hab : a < b) (fL fU : ℝ → ℝ) (z : Circle) :
    twoGraphMap a b fL fU z ∈ twoGraphSet a b fL fU := by
  have hre_sq : (z : ℂ).re ^ 2 ≤ 1 := by
    nlinarith [Circle.re_sq_add_im_sq z, sq_nonneg (z : ℂ).im]
  have hre : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hx : twoGraphX a b z ∈ Set.Icc a b := by
    simp only [twoGraphX, Set.mem_Icc]; constructor <;> nlinarith [hre.1, hre.2]
  simp only [twoGraphSet, Set.mem_ofPred_eq, twoGraphMap]
  split_ifs <;> simp [hx]

/-- Homeomorphism from `Circle` onto `twoGraphSet a b fL fU` when $f_L, f_U$ are continuous, agree
at $a$ and $b$, and satisfy $f_L < f_U$ on $(a, b)$. -/
noncomputable def twoGraphLoopHomeomorph {a b : ℝ} (hab : a < b) {fL fU : ℝ → ℝ}
    (hfL : Continuous fL) (hfU : Continuous fU) (ha : fL a = fU a) (hb : fL b = fU b)
    (hlt : ∀ x ∈ Set.Ioo a b, fL x < fU x) : Circle ≃ₜ twoGraphSet a b fL fU := by
  have hx_cont : Continuous (twoGraphX a b) :=
    continuous_const.add (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val))
  have him_cont : Continuous (fun z : Circle ↦ (z : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  have hmap_cont : Continuous (twoGraphMap a b fL fU) := by
    refine Continuous.if_le (continuous_pt hx_cont (hfL.comp hx_cont))
      (continuous_pt hx_cont (hfU.comp hx_cont)) him_cont continuous_const fun z hz ↦ ?_
    have hre1 : (z : ℂ).re ^ 2 = 1 := by
      linear_combination Circle.re_sq_add_im_sq z - sq_eq_zero_iff.mpr hz
    rcases sq_eq_one_iff.mp hre1 with h1 | h1
    · have hxb : twoGraphX a b z = b := by simp only [twoGraphX, h1]; ring
      rw [hxb, hb]
    · have hxa : twoGraphX a b z = a := by simp only [twoGraphX, h1]; ring
      rw [hxa, ha]
  let g : Circle → twoGraphSet a b fL fU :=
    fun z ↦ ⟨twoGraphMap a b fL fU z, twoGraphMap_mem hab fL fU z⟩
  have hg_cont : Continuous g := hmap_cont.subtype_mk _
  have hg_bij : Function.Bijective g := by
    refine ⟨fun z₁ z₂ h ↦ ?_, fun ⟨y, hy_Icc, hy_or⟩ ↦ ?_⟩
    · have hval : twoGraphMap a b fL fU z₁ = twoGraphMap a b fL fU z₂ := congr_arg Subtype.val h
      have hfst : twoGraphX a b z₁ = twoGraphX a b z₂ := by
        simpa only [twoGraphMap_fst] using congr_arg WithLp.fst hval
      have hre : (z₁ : ℂ).re = (z₂ : ℂ).re := by
        simp only [twoGraphX] at hfst
        have hpos : (b - a) / 2 ≠ 0 := by linarith
        exact mul_left_cancel₀ hpos (by linarith)
      have him_sq : (z₁ : ℂ).im ^ 2 = (z₂ : ℂ).im ^ 2 := by
        linarith [Circle.re_sq_add_im_sq z₁, Circle.re_sq_add_im_sq z₂, congr_arg (· ^ 2) hre]
      by_cases him0 : (z₁ : ℂ).im = 0
      · have him2 : (z₂ : ℂ).im = 0 :=
          sq_eq_zero_iff.mp (by rw [← him_sq, him0, zero_pow two_ne_zero])
        exact Circle.ext (Complex.ext hre (him0.trans him2.symm))
      · have hre_lt : (z₁ : ℂ).re ^ 2 < 1 := by
          nlinarith [Circle.re_sq_add_im_sq z₁, sq_pos_of_ne_zero him0]
        have hre_Ioo : -1 < (z₁ : ℂ).re ∧ (z₁ : ℂ).re < 1 := ⟨by nlinarith, by nlinarith⟩
        have hx_Ioo : twoGraphX a b z₁ ∈ Set.Ioo a b := by
          simp only [twoGraphX, Set.mem_Ioo]; constructor <;> nlinarith [hre_Ioo.1, hre_Ioo.2]
        have hne_f : fL (twoGraphX a b z₁) ≠ fU (twoGraphX a b z₁) := (hlt _ hx_Ioo).ne
        have hsnd := congr_arg WithLp.snd hval
        simp only [twoGraphMap, ← hfst] at hsnd
        have him_iff : ((z₁ : ℂ).im ≤ 0) ↔ ((z₂ : ℂ).im ≤ 0) := by
          split_ifs at hsnd with h1 h2 h2 <;> simp only [pt_snd] at hsnd
          · tauto
          · exact (hne_f hsnd).elim
          · exact (hne_f hsnd.symm).elim
          · tauto
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with heq | hneg
        · exact Circle.ext (Complex.ext hre heq)
        · exfalso
          rcases lt_or_gt_of_ne him0 with hlt1 | hgt1
          · have h2 : (z₂ : ℂ).im ≤ 0 := him_iff.mp hlt1.le
            linarith
          · have h2 : ¬ (z₂ : ℂ).im ≤ 0 := fun hle ↦ (not_le.mpr hgt1) (him_iff.mpr hle)
            linarith
    · have hba : 0 < b - a := sub_pos.mpr hab
      let u : ℝ := (2 * y.fst - (a + b)) / (b - a)
      have hu : u ∈ Set.Icc (-1 : ℝ) 1 := by
        simp only [u, Set.mem_Icc]
        exact ⟨by rw [le_div_iff₀ hba]; linarith [hy_Icc.1],
          by rw [div_le_iff₀ hba]; linarith [hy_Icc.2]⟩
      have hxu : (a + b) / 2 + (b - a) / 2 * u = y.fst := by
        simp only [u]; field_simp [hba.ne']; ring
      let zU : Circle := Circle.upperSemicircle ⟨u, hu⟩
      rcases hy_or with hyL | hyU
      · refine ⟨zU⁻¹, Subtype.ext ?_⟩
        have hre : ((zU⁻¹ : Circle) : ℂ).re = u := by
          rw [Circle.coe_inv_eq_conj, Complex.conj_re]; simp [zU]
        have him : ((zU⁻¹ : Circle) : ℂ).im ≤ 0 := by
          rw [Circle.coe_inv_eq_conj, Complex.conj_im]; simp [zU, Real.sqrt_nonneg]
        have hx_eq : twoGraphX a b zU⁻¹ = y.fst := by
          change (a + b) / 2 + (b - a) / 2 * ((zU⁻¹ : Circle) : ℂ).re = y.fst
          rw [hre, hxu]
        have hmap_eq : twoGraphMap a b fL fU zU⁻¹ = pt y.fst (fL y.fst) := by
          dsimp only [twoGraphMap]
          split_ifs
          rw [hx_eq]
        simp only [g, hmap_eq, ← hyL, pt_fst_snd]
      · by_cases hsqrt0 : √(1 - u ^ 2) = 0
        · refine ⟨zU, Subtype.ext ?_⟩
          have hre : (zU : ℂ).re = u := by simp [zU]
          have him : (zU : ℂ).im = 0 := by simp [zU, hsqrt0]
          have hx_eq : twoGraphX a b zU = y.fst := by
            change (a + b) / 2 + (b - a) / 2 * (zU : ℂ).re = y.fst
            rw [hre, hxu]
          have hu1 : u ^ 2 = 1 := by
            have hle : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
            linarith [(Real.sqrt_eq_zero hle).mp hsqrt0]
          have hf_eq : fL y.fst = fU y.fst := by
            rcases sq_eq_one_iff.mp hu1 with h1 | h1
            · have hyb : y.fst = b := by rw [← hxu, h1]; ring
              rw [hyb, hb]
            · have hya : y.fst = a := by rw [← hxu, h1]; ring
              rw [hya, ha]
          simp only [g, twoGraphMap, him, le_refl, ↓reduceIte, hx_eq, hf_eq, ← hyU, pt_fst_snd]
        · refine ⟨zU, Subtype.ext ?_⟩
          have hre : (zU : ℂ).re = u := by simp [zU]
          have him_pos : 0 < (zU : ℂ).im := by
            simp only [zU, Circle.im_upperSemicircle]
            exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hsqrt0)
          have hx_eq : twoGraphX a b zU = y.fst := by
            change (a + b) / 2 + (b - a) / 2 * (zU : ℂ).re = y.fst
            rw [hre, hxu]
          simp only [g, twoGraphMap, not_le.mpr him_pos, ↓reduceIte, hx_eq, ← hyU, pt_fst_snd]
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij) hg_cont

/-- `twoGraphLoopHomeomorph` maps `-1 : Circle` to the left endpoint `(a, f_L(a))`. -/
theorem coe_twoGraphLoopHomeomorph_neg_one {a b : ℝ} (hab : a < b) {fL fU : ℝ → ℝ}
    (hfL : Continuous fL) (hfU : Continuous fU) (ha : fL a = fU a) (hb : fL b = fU b)
    (hlt : ∀ x ∈ Set.Ioo a b, fL x < fU x) :
    (twoGraphLoopHomeomorph hab hfL hfU ha hb hlt (-1) : TaxicabPlane) = pt a (fL a) := by
  change twoGraphMap a b fL fU (-1) = pt a (fL a)
  have hre : ((-1 : Circle) : ℂ).re = -1 := by simp
  have hx : twoGraphX a b (-1) = a := by simp only [twoGraphX, hre]; ring
  simp [twoGraphMap, hx]

/-- Under the hypotheses of `twoGraphLoopHomeomorph`, `twoGraphSet a b fL fU` is a Jordan curve. -/
theorem isJordanCurve_twoGraphSet {a b : ℝ} (hab : a < b) {fL fU : ℝ → ℝ}
    (hfL : Continuous fL) (hfU : Continuous fU) (ha : fL a = fU a) (hb : fL b = fU b)
    (hlt : ∀ x ∈ Set.Ioo a b, fL x < fU x) :
    TauCeti.IsJordanCurve (twoGraphSet a b fL fU) :=
  TauCeti.isJordanCurve_iff.mpr ⟨(twoGraphLoopHomeomorph hab hfL hfU ha hb hlt).symm⟩

/-- Homeomorphism from `Set.Icc (0 : ℝ) 1` onto its image under a continuous injection on
$[0, 1]$. -/
noncomputable def arcImageHomeomorph {γ : ℝ → TaxicabPlane}
    (hγ : Continuous γ) (hinj : Set.InjOn γ (Set.Icc (0 : ℝ) 1)) :
    Set.Icc (0 : ℝ) 1 ≃ₜ (γ '' Set.Icc (0 : ℝ) 1) :=
  Continuous.homeoOfEquivCompactToT2
    (f := hinj.bijOn_image.equiv γ)
    (hγ.continuousOn.mapsToRestrict hinj.bijOn_image.mapsTo)

@[simp] theorem coe_arcImageHomeomorph_apply {γ : ℝ → TaxicabPlane}
    (hγ : Continuous γ) (hinj : Set.InjOn γ (Set.Icc (0 : ℝ) 1))
    (t : Set.Icc (0 : ℝ) 1) :
    (arcImageHomeomorph hγ hinj t : TaxicabPlane) = γ t.1 := by rfl

/-- Gluing two homeomorphisms on compact subsets of `TaxicabPlane` that agree on their overlap and
whose target overlap is covered by the common domain overlap. -/
noncomputable def homeomorphOfCompactUnion2 {K₁ K₂ L₁ L₂ : Set TaxicabPlane}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (e₁ : K₁ ≃ₜ L₁) (e₂ : K₂ ≃ₜ L₂)
    (hagree : ∀ x, ∀ (hx₁ : x ∈ K₁) (hx₂ : x ∈ K₂),
      (e₁ ⟨x, hx₁⟩ : TaxicabPlane) = (e₂ ⟨x, hx₂⟩ : TaxicabPlane))
    (hinter : ∀ y ∈ L₁ ∩ L₂, ∃ x, ∃ hx₁ : x ∈ K₁,
      x ∈ K₂ ∧ (e₁ ⟨x, hx₁⟩ : TaxicabPlane) = y) :
    (K₁ ∪ K₂ : Set TaxicabPlane) ≃ₜ (L₁ ∪ L₂ : Set TaxicabPlane) := by
  classical
  have _ : CompactSpace (K₁ ∪ K₂ : Set TaxicabPlane) :=
    isCompact_iff_compactSpace.mp (hK₁.union hK₂)
  let g : (K₁ ∪ K₂ : Set TaxicabPlane) → (L₁ ∪ L₂ : Set TaxicabPlane) := fun z ↦
    if hz₁ : z.1 ∈ K₁ then ⟨(e₁ ⟨z.1, hz₁⟩ : TaxicabPlane), Or.inl (e₁ ⟨z.1, hz₁⟩).2⟩
    else ⟨(e₂ ⟨z.1, z.2.resolve_left hz₁⟩ : TaxicabPlane),
      Or.inr (e₂ ⟨z.1, z.2.resolve_left hz₁⟩).2⟩
  have hg_left : ∀ z : (K₁ ∪ K₂ : Set TaxicabPlane), ∀ hz₁ : z.1 ∈ K₁,
      (g z : TaxicabPlane) = (e₁ ⟨z.1, hz₁⟩ : TaxicabPlane) := fun z hz₁ ↦ by
    dsimp only [g]; split_ifs; rfl
  have hg_right : ∀ z : (K₁ ∪ K₂ : Set TaxicabPlane), ∀ hz₂ : z.1 ∈ K₂,
      (g z : TaxicabPlane) = (e₂ ⟨z.1, hz₂⟩ : TaxicabPlane) := fun z hz₂ ↦ by
    dsimp only [g]; split_ifs with h
    · exact hagree z.1 h hz₂
    · rfl
  let A₁ : Set (K₁ ∪ K₂ : Set TaxicabPlane) := {z | z.1 ∈ K₁}
  let A₂ : Set (K₁ ∪ K₂ : Set TaxicabPlane) := {z | z.1 ∈ K₂}
  have hA₁ : IsClosed A₁ := hK₁.isClosed.preimage continuous_subtype_val
  have hA₂ : IsClosed A₂ := hK₂.isClosed.preimage continuous_subtype_val
  have hA_univ : A₁ ∪ A₂ = Set.univ := by
    ext z; simp only [A₁, A₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact z.2
  have hgA₁ : ContinuousOn g A₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont1 : Continuous (fun w : A₁ ↦
        (⟨(e₁ ⟨w.1.1, w.2⟩ : TaxicabPlane), Or.inl (e₁ ⟨w.1.1, w.2⟩).2⟩ :
          (L₁ ∪ L₂ : Set TaxicabPlane))) :=
      (continuous_subtype_val.comp (e₁.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
    exact hcont1.congr fun w ↦ Subtype.ext (hg_left w.1 w.2).symm
  have hgA₂ : ContinuousOn g A₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont2 : Continuous (fun w : A₂ ↦
        (⟨(e₂ ⟨w.1.1, w.2⟩ : TaxicabPlane), Or.inr (e₂ ⟨w.1.1, w.2⟩).2⟩ :
          (L₁ ∪ L₂ : Set TaxicabPlane))) :=
      (continuous_subtype_val.comp (e₂.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
    exact hcont2.congr fun w ↦ Subtype.ext (hg_right w.1 w.2).symm
  have hg_cont : Continuous g := by
    rw [← continuousOn_univ, ← hA_univ]
    exact hgA₁.union_of_isClosed hgA₂ hA₁ hA₂
  have hg_bij : Function.Bijective g := by
    refine ⟨fun z₁ z₂ hz ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · have hval : (g z₁ : TaxicabPlane) = (g z₂ : TaxicabPlane) := congr_arg Subtype.val hz
      rcases z₁.2 with h1 | h1 <;> rcases z₂.2 with h2 | h2
      · rw [hg_left z₁ h1, hg_left z₂ h2] at hval
        change (⟨z₁.1, h1⟩ : K₁).1 = (⟨z₂.1, h2⟩ : K₁).1
        rw [e₁.injective (Subtype.ext hval)]
      · rw [hg_left z₁ h1, hg_right z₂ h2] at hval
        have hy : (e₁ ⟨z₁.1, h1⟩ : TaxicabPlane) ∈ L₁ ∩ L₂ :=
          ⟨(e₁ ⟨z₁.1, h1⟩).2, hval ▸ (e₂ ⟨z₂.1, h2⟩).2⟩
        obtain ⟨x, hx₁, hx₂, hxe⟩ := hinter _ hy
        have hx1 : z₁.1 = x := by
          change (⟨z₁.1, h1⟩ : K₁).1 = (⟨x, hx₁⟩ : K₁).1
          rw [e₁.injective (Subtype.ext hxe.symm)]
        have he₂_eq : (e₂ ⟨z₂.1, h2⟩ : TaxicabPlane) = (e₂ ⟨x, hx₂⟩ : TaxicabPlane) := by
          rw [← hval, ← hxe, hagree x hx₁ hx₂]
        have hx2 : z₂.1 = x := by
          change (⟨z₂.1, h2⟩ : K₂).1 = (⟨x, hx₂⟩ : K₂).1
          rw [e₂.injective (Subtype.ext he₂_eq)]
        exact hx1.trans hx2.symm
      · rw [hg_right z₁ h1, hg_left z₂ h2] at hval
        have hy : (e₁ ⟨z₂.1, h2⟩ : TaxicabPlane) ∈ L₁ ∩ L₂ :=
          ⟨(e₁ ⟨z₂.1, h2⟩).2, hval.symm ▸ (e₂ ⟨z₁.1, h1⟩).2⟩
        obtain ⟨x, hx₁, hx₂, hxe⟩ := hinter _ hy
        have hx2 : z₂.1 = x := by
          change (⟨z₂.1, h2⟩ : K₁).1 = (⟨x, hx₁⟩ : K₁).1
          rw [e₁.injective (Subtype.ext hxe.symm)]
        have he₂_eq : (e₂ ⟨z₁.1, h1⟩ : TaxicabPlane) = (e₂ ⟨x, hx₂⟩ : TaxicabPlane) := by
          rw [hval, ← hxe, hagree x hx₁ hx₂]
        have hx1 : z₁.1 = x := by
          change (⟨z₁.1, h1⟩ : K₂).1 = (⟨x, hx₂⟩ : K₂).1
          rw [e₂.injective (Subtype.ext he₂_eq)]
        exact hx1.trans hx2.symm
      · rw [hg_right z₁ h1, hg_right z₂ h2] at hval
        change (⟨z₁.1, h1⟩ : K₂).1 = (⟨z₂.1, h2⟩ : K₂).1
        rw [e₂.injective (Subtype.ext hval)]
    · rcases y.2 with hy₁ | hy₂
      · refine ⟨⟨(e₁.symm ⟨y.1, hy₁⟩).1, Or.inl (e₁.symm ⟨y.1, hy₁⟩).2⟩, Subtype.ext ?_⟩
        rw [hg_left _ (e₁.symm ⟨y.1, hy₁⟩).2]; simp
      · refine ⟨⟨(e₂.symm ⟨y.1, hy₂⟩).1, Or.inr (e₂.symm ⟨y.1, hy₂⟩).2⟩, Subtype.ext ?_⟩
        rw [hg_right _ (e₂.symm ⟨y.1, hy₂⟩).2]; simp
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij) hg_cont

/-- `homeomorphOfCompactUnion2` agrees with `e₁` on points of `K₁`. -/
theorem coe_homeomorphOfCompactUnion2_left {K₁ K₂ L₁ L₂ : Set TaxicabPlane}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (e₁ : K₁ ≃ₜ L₁) (e₂ : K₂ ≃ₜ L₂)
    (hagree : ∀ x, ∀ (hx₁ : x ∈ K₁) (hx₂ : x ∈ K₂),
      (e₁ ⟨x, hx₁⟩ : TaxicabPlane) = (e₂ ⟨x, hx₂⟩ : TaxicabPlane))
    (hinter : ∀ y ∈ L₁ ∩ L₂, ∃ x, ∃ hx₁ : x ∈ K₁,
      x ∈ K₂ ∧ (e₁ ⟨x, hx₁⟩ : TaxicabPlane) = y)
    {x : TaxicabPlane} (hx : x ∈ K₁ ∪ K₂) (hx₁ : x ∈ K₁) :
    (homeomorphOfCompactUnion2 hK₁ hK₂ e₁ e₂ hagree hinter ⟨x, hx⟩ : TaxicabPlane) =
      (e₁ ⟨x, hx₁⟩ : TaxicabPlane) := by
  classical
  change ((if hz₁ : x ∈ K₁ then
      ⟨(e₁ ⟨x, hz₁⟩ : TaxicabPlane), Set.mem_union_left L₂ (e₁ ⟨x, hz₁⟩).2⟩
    else ⟨(e₂ ⟨x, (Set.mem_union x K₁ K₂).mp hx |>.resolve_left hz₁⟩ : TaxicabPlane),
      Set.mem_union_right L₁
        (e₂ ⟨x, (Set.mem_union x K₁ K₂).mp hx |>.resolve_left hz₁⟩).2⟩ :
    (L₁ ∪ L₂ : Set TaxicabPlane)) : TaxicabPlane) = _
  split_ifs
  rfl

/-! ### Canonical topological models for two squares -/

/-- The closed unit square $[0, 1]^2$ in the taxicab plane. -/
def unitSquareRight : Set TaxicabPlane :=
  {x | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1}

theorem unitSquareRight_def :
    unitSquareRight = {x | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1} := by rfl

@[simp, grind =] theorem mem_unitSquareRight_iff {x : TaxicabPlane} :
    x ∈ unitSquareRight ↔ x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1 := by rfl

/-- The canonical topological model of two squares sharing an edge: the union of the boundaries
of $[0, 1] \times [0, 1]$ and $[-1, 0] \times [0, 1]$ in the taxicab plane. -/
def twoSquaresSharingEdge : Set TaxicabPlane :=
  frontier {x | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1} ∪
    frontier {x | x.fst ∈ Set.Icc (-1) 0 ∧ x.snd ∈ Set.Icc 0 1}

theorem twoSquaresSharingEdge_def :
    twoSquaresSharingEdge =
      frontier {x | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1} ∪
        frontier {x | x.fst ∈ Set.Icc (-1) 0 ∧ x.snd ∈ Set.Icc 0 1} := by rfl

@[simp, grind =] theorem mem_twoSquaresSharingEdge_iff {x : TaxicabPlane} :
    x ∈ twoSquaresSharingEdge ↔
      x ∈ frontier {y | y.fst ∈ Set.Icc 0 1 ∧ y.snd ∈ Set.Icc 0 1} ∨
        x ∈ frontier {y | y.fst ∈ Set.Icc (-1) 0 ∧ y.snd ∈ Set.Icc 0 1} := by rfl

/-- The model `twoSquaresSharingEdge` is compact. -/
theorem isCompact_twoSquaresSharingEdge : IsCompact twoSquaresSharingEdge :=
  (isCompact_frontier_boxIcc 0 1 0 1).union (isCompact_frontier_boxIcc (-1) 0 0 1)

/-- The canonical topological model of two squares sharing a vertex: the union of the boundaries
of $[0, 1] \times [0, 1]$ and $[-1, 0] \times [-1, 0]$ in the taxicab plane. -/
def twoSquaresSharingVertex : Set TaxicabPlane :=
  frontier {x | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1} ∪
    frontier {x | x.fst ∈ Set.Icc (-1) 0 ∧ x.snd ∈ Set.Icc (-1) 0}

theorem twoSquaresSharingVertex_def :
    twoSquaresSharingVertex =
      frontier {x | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1} ∪
        frontier {x | x.fst ∈ Set.Icc (-1) 0 ∧ x.snd ∈ Set.Icc (-1) 0} := by rfl

@[simp, grind =] theorem mem_twoSquaresSharingVertex_iff {x : TaxicabPlane} :
    x ∈ twoSquaresSharingVertex ↔
      x ∈ frontier {y | y.fst ∈ Set.Icc 0 1 ∧ y.snd ∈ Set.Icc 0 1} ∨
        x ∈ frontier {y | y.fst ∈ Set.Icc (-1) 0 ∧ y.snd ∈ Set.Icc (-1) 0} := by rfl

/-- The model `twoSquaresSharingVertex` is compact. -/
theorem isCompact_twoSquaresSharingVertex : IsCompact twoSquaresSharingVertex :=
  (isCompact_frontier_boxIcc 0 1 0 1).union (isCompact_frontier_boxIcc (-1) 0 (-1) 0)

private noncomputable def rotScaleHomeomorph : TaxicabPlane ≃ₜ TaxicabPlane where
  toFun w := pt ((w.fst - w.snd) / 2) ((w.fst + w.snd) / 2)
  invFun x := pt (x.fst + x.snd) (x.snd - x.fst)
  left_inv w := by ext <;> simp <;> ring
  right_inv x := by ext <;> simp <;> ring
  continuous_toFun := continuous_pt
    ((continuous_fst_tp.sub continuous_snd_tp).div_const 2)
    ((continuous_fst_tp.add continuous_snd_tp).div_const 2)
  continuous_invFun := continuous_pt
    (continuous_fst_tp.add continuous_snd_tp)
    (continuous_snd_tp.sub continuous_fst_tp)

private lemma image_rotScale_squareGraph :
    rotScaleHomeomorph ''
        twoGraphSet 0 2 (fun u ↦ -(1 - |u - 1|)) (fun u ↦ 1 - |u - 1|) =
      frontier {x : TaxicabPlane | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1} := by
  rw [frontier_boxIcc]
  ext x
  constructor
  · rintro ⟨w, ⟨⟨hw0, hw2⟩, hwsnd⟩, rfl⟩
    dsimp only at hwsnd
    simp only [rotScaleHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, pt_fst, pt_snd,
      Set.mem_ofPred_eq, Set.mem_Icc]
    rcases le_total w.fst 1 with hw1 | hw1
    · rw [abs_of_nonpos (by linarith)] at hwsnd
      rcases hwsnd with h | h <;> rw [h]
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          Or.inr (Or.inr (Or.inl (by ring)))⟩
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inl (by ring)⟩
    · rw [abs_of_nonneg (by linarith)] at hwsnd
      rcases hwsnd with h | h <;> rw [h]
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          Or.inr (Or.inl (by ring))⟩
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          Or.inr (Or.inr (Or.inr (by ring)))⟩
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hor⟩
    refine ⟨rotScaleHomeomorph.symm x, ⟨?_, ?_⟩, rotScaleHomeomorph.apply_symm_apply x⟩
    · simp only [rotScaleHomeomorph, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
        pt_fst, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · simp only [rotScaleHomeomorph, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
        pt_fst, pt_snd]
      rcases hor with h | h | h | h
      · right; rw [h, zero_add, sub_zero, abs_of_nonpos (by linarith)]; ring
      · left; rw [h, abs_of_nonneg (by linarith)]; ring
      · left; rw [h, add_zero, zero_sub, abs_of_nonpos (by linarith)]; ring
      · right; rw [h, abs_of_nonneg (by linarith)]; ring

/-- Explicit homeomorphism from `Circle` onto the boundary of $[0, 1]^2$, sending `-1` to `0`. -/
noncomputable def circleHomeomorphFrontierSquareRight :
    Circle ≃ₜ frontier {x : TaxicabPlane | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1} :=
  (twoGraphLoopHomeomorph (a := 0) (b := 2) (by norm_num)
    (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    (fun u ⟨hu0, hu2⟩ ↦ by
      have habs : |u - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith)).trans
    ((rotScaleHomeomorph.image _).trans (Homeomorph.setCongr image_rotScale_squareGraph))

/-- `circleHomeomorphFrontierSquareRight` sends `-1 : Circle` to the origin `0`. -/
theorem coe_circleHomeomorphFrontierSquareRight_neg_one :
    (circleHomeomorphFrontierSquareRight (-1) : TaxicabPlane) = 0 := by
  have h1 := coe_twoGraphLoopHomeomorph_neg_one (a := 0) (b := 2)
    (fL := fun u ↦ -(1 - |u - 1|)) (fU := fun u ↦ 1 - |u - 1|)
    (by norm_num) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
    (fun u ⟨hu0, hu2⟩ ↦ by
      have habs : |u - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith)
  change rotScaleHomeomorph (twoGraphLoopHomeomorph _ _ _ _ _ _ (-1) : TaxicabPlane) = 0
  rw [h1]
  ext <;> simp [rotScaleHomeomorph]

/-- Negation `negHomeomorph` maps the boundary of $[0, 1]^2$ onto the boundary of $[-1, 0]^2$. -/
theorem image_negHomeomorph_frontier_unitSquareRight :
    negHomeomorph '' frontier {x : TaxicabPlane | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1} =
      frontier {x : TaxicabPlane | x.fst ∈ Set.Icc (-1) 0 ∧ x.snd ∈ Set.Icc (-1) 0} := by
  rw [negHomeomorph.image_frontier]
  congr 1
  ext y
  rw [← negHomeomorph.preimage_symm]
  simp only [negHomeomorph_symm, Set.mem_preimage, negHomeomorph_apply, Set.mem_ofPred_eq,
    WithLp.neg_fst, WithLp.neg_snd, Set.mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- The boundary of the closed unit square $[0, 1]^2$ in the taxicab plane is a Jordan curve. -/
theorem isJordanCurve_frontier_unitSquareRight :
    TauCeti.IsJordanCurve
      (frontier {x : TaxicabPlane | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1}) :=
  TauCeti.isJordanCurve_iff.mpr ⟨circleHomeomorphFrontierSquareRight.symm⟩

private def shiftLeftHomeomorph : TaxicabPlane ≃ₜ TaxicabPlane where
  toFun x := x + pt (-1) 0
  invFun y := y + pt 1 0
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.add continuous_const

/-- Both constituent square boundaries of `twoSquaresSharingEdge` are Jordan curves, and their
intersection is the shared vertical unit segment from $(0, 0)$ to $(0, 1)$. -/
theorem isJordanCurve_twoSquaresSharingEdge_parts :
    TauCeti.IsJordanCurve
        (frontier {x : TaxicabPlane | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1}) ∧
      TauCeti.IsJordanCurve
        (frontier {x : TaxicabPlane | x.fst ∈ Set.Icc (-1) 0 ∧ x.snd ∈ Set.Icc 0 1}) ∧
      frontier {x : TaxicabPlane | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1} ∩
          frontier {x : TaxicabPlane | x.fst ∈ Set.Icc (-1) 0 ∧ x.snd ∈ Set.Icc 0 1} =
        segment ℝ (pt 0 0) (pt 0 1) := by
  refine ⟨isJordanCurve_frontier_unitSquareRight, ?_, ?_⟩
  · have himg : shiftLeftHomeomorph ''
        frontier {x : TaxicabPlane | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1} =
        frontier {x : TaxicabPlane | x.fst ∈ Set.Icc (-1) 0 ∧ x.snd ∈ Set.Icc 0 1} := by
      rw [shiftLeftHomeomorph.image_frontier]
      congr 1
      ext y
      rw [← shiftLeftHomeomorph.preimage_symm]
      simp only [shiftLeftHomeomorph, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
        Set.mem_preimage, Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd, pt_fst, pt_snd,
        add_zero, Set.mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩
    rw [← himg]
    exact isJordanCurve_frontier_unitSquareRight.image_homeomorph shiftLeftHomeomorph
  · rw [frontier_boxIcc, frontier_boxIcc, segment_eq_image]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_image]
    refine ⟨fun ⟨⟨⟨hx0, _⟩, ⟨hy0, hy1⟩, _⟩, ⟨⟨_, hx0'⟩, _, _⟩⟩ ↦ ?_, ?_⟩
    · refine ⟨x.snd, ⟨hy0, hy1⟩, ?_⟩
      ext
      · simp; linarith
      · simp
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, pt_fst, pt_snd,
        smul_eq_mul, mul_zero, add_zero, mul_one, zero_add]
      exact ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨hθ0, hθ1⟩, Or.inl trivial⟩,
        ⟨⟨by norm_num, le_rfl⟩, ⟨hθ0, hθ1⟩, Or.inr (Or.inl trivial)⟩⟩

/-- Both constituent square boundaries of `twoSquaresSharingVertex` are Jordan curves, and their
intersection is the singleton $\{0\}$. -/
theorem isJordanCurve_twoSquaresSharingVertex_parts :
    TauCeti.IsJordanCurve
        (frontier {x : TaxicabPlane | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1}) ∧
      TauCeti.IsJordanCurve
        (frontier {x : TaxicabPlane | x.fst ∈ Set.Icc (-1) 0 ∧ x.snd ∈ Set.Icc (-1) 0}) ∧
      frontier {x : TaxicabPlane | x.fst ∈ Set.Icc 0 1 ∧ x.snd ∈ Set.Icc 0 1} ∩
          frontier {x : TaxicabPlane | x.fst ∈ Set.Icc (-1) 0 ∧ x.snd ∈ Set.Icc (-1) 0} =
        {0} := by
  refine ⟨isJordanCurve_frontier_unitSquareRight, ?_, ?_⟩
  · rw [← image_negHomeomorph_frontier_unitSquareRight]
    exact isJordanCurve_frontier_unitSquareRight.image_homeomorph negHomeomorph
  · rw [frontier_boxIcc, frontier_boxIcc]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff,
      taxicabPlane_eq_iff, WithLp.zero_fst, WithLp.zero_snd]
    refine ⟨fun ⟨⟨⟨hx0, _⟩, ⟨hy0, _⟩, _⟩, ⟨⟨_, hx0'⟩, ⟨_, hy0'⟩, _⟩⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hx, hy⟩ ↦ ?_⟩
    rw [hx, hy]
    exact ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, Or.inl rfl⟩,
      ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, Or.inr (Or.inl rfl)⟩⟩

/-! ### Vertical-slice monotonicity engine in standard position -/

/-- Product of taxicab distances from $(x_1, y)$ to $p$ and $-p$. -/
def sliceProd (p : TaxicabPlane) (x₁ y : ℝ) : ℝ :=
  (|x₁ - p.fst| + |y - p.snd|) * (|x₁ + p.fst| + |y + p.snd|)

theorem sliceProd_def (p : TaxicabPlane) (x₁ y : ℝ) :
    sliceProd p x₁ y = (|x₁ - p.fst| + |y - p.snd|) * (|x₁ + p.fst| + |y + p.snd|) := by rfl

/-- Membership in $K(p, -p; r)$ in terms of `sliceProd`. -/
theorem mem_cassiniSet_neg_iff_sliceProd {p : TaxicabPlane} {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p (-p) r ↔ sliceProd p x.fst x.snd = r ^ 2 := by
  rw [mem_cassiniSet_iff, taxicab_dist_eq, taxicab_dist_eq]
  simp [sliceProd, sub_neg_eq_add]

/-- Antipodal invariance of `sliceProd`. -/
theorem sliceProd_neg_neg (p : TaxicabPlane) (x₁ y : ℝ) :
    sliceProd p (-x₁) (-y) = sliceProd p x₁ y := by
  simp only [sliceProd, show -x₁ - p.fst = -(x₁ + p.fst) by ring,
    show -y - p.snd = -(y + p.snd) by ring, show -x₁ + p.fst = -(x₁ - p.fst) by ring,
    show -y + p.snd = -(y - p.snd) by ring, abs_neg]
  ring

/-- Antipodal symmetry of $K(p, -p; r)$. -/
theorem neg_mem_cassiniSet_neg_iff {p : TaxicabPlane} {r : ℝ} {x : TaxicabPlane} :
    -x ∈ cassiniSet p (-p) r ↔ x ∈ cassiniSet p (-p) r := by
  rw [mem_cassiniSet_neg_iff_sliceProd, mem_cassiniSet_neg_iff_sliceProd,
    WithLp.neg_fst, WithLp.neg_snd, sliceProd_neg_neg]

/-- `sliceProd p x₁` is strictly increasing on $[p_2, \infty)$ when $p_2 \ge 0$. -/
theorem sliceProd_strictMonoOn_Ici {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (x₁ : ℝ) :
    StrictMonoOn (sliceProd p x₁) (Set.Ici p.snd) := by
  intro y₁ hy₁ y₂ hy₂ hy
  rw [Set.mem_Ici] at hy₁ hy₂
  simp only [sliceProd, abs_of_nonneg (show 0 ≤ y₁ - p.snd by linarith),
    abs_of_nonneg (show 0 ≤ y₁ + p.snd by linarith),
    abs_of_nonneg (show 0 ≤ y₂ - p.snd by linarith),
    abs_of_nonneg (show 0 ≤ y₂ + p.snd by linarith)]
  have hA : 0 ≤ |x₁ - p.fst| := abs_nonneg _
  have hB : 0 ≤ |x₁ + p.fst| := abs_nonneg _
  nlinarith

/-- `sliceProd p x₁` is strictly decreasing on $(-\infty, -p_2]$ when $p_2 \ge 0$. -/
theorem sliceProd_strictAntiOn_Iic_neg {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (x₁ : ℝ) :
    StrictAntiOn (sliceProd p x₁) (Set.Iic (-p.snd)) := by
  intro y₁ hy₁ y₂ hy₂ hy
  rw [Set.mem_Iic] at hy₁ hy₂
  rw [← sliceProd_neg_neg p x₁ y₁, ← sliceProd_neg_neg p x₁ y₂]
  exact sliceProd_strictMonoOn_Ici hp2 (-x₁) (show p.snd ≤ -y₂ by linarith)
    (show p.snd ≤ -y₁ by linarith) (by linarith)

/-- Quadratic formula for `sliceProd` in the right half-strip $x_1 \ge p_1$, $|y| \le p_2$. -/
theorem sliceProd_eq_right_band {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {x₁ y : ℝ} (hx₁ : p.fst ≤ x₁) (hy : y ∈ Set.Icc (-p.snd) p.snd) :
    sliceProd p x₁ y = (x₁ + p.snd) ^ 2 - (y + p.fst) ^ 2 := by
  simp only [sliceProd, abs_of_nonneg (sub_nonneg.mpr hx₁),
    abs_of_nonpos (sub_nonpos.mpr hy.2),
    abs_of_nonneg (add_nonneg (hp2.trans (hp12.trans hx₁)) (hp2.trans hp12)),
    abs_of_nonneg (show 0 ≤ y + p.snd by linarith [hy.1])]
  ring

/-- `sliceProd p x₁` is strictly decreasing on $(-\infty, p_2]$ whenever $x_1 \ge p_1$. -/
theorem sliceProd_strictAntiOn_Iic {p : TaxicabPlane} (hp2 : 0 ≤ p.snd)
    (hp12 : p.snd ≤ p.fst) {x₁ : ℝ} (hx₁ : p.fst ≤ x₁) :
    StrictAntiOn (sliceProd p x₁) (Set.Iic p.snd) := by
  have hband : StrictAntiOn (sliceProd p x₁) (Set.Icc (-p.snd) p.snd) := by
    intro y₁ hy₁ y₂ hy₂ hy
    rw [sliceProd_eq_right_band hp2 hp12 hx₁ hy₁, sliceProd_eq_right_band hp2 hp12 hx₁ hy₂]
    nlinarith [hy₁.1, hy₂.2]
  intro y₁ hy₁ y₂ hy₂ hy
  rw [Set.mem_Iic] at hy₁ hy₂
  by_cases h₂ : y₂ ≤ -p.snd
  · exact sliceProd_strictAntiOn_Iic_neg hp2 x₁ (show y₁ ≤ -p.snd by linarith) h₂ hy
  · by_cases h₁ : -p.snd ≤ y₁
    · exact hband ⟨h₁, hy₁⟩ ⟨by linarith, hy₂⟩ hy
    · push Not at h₁ h₂
      exact (hband ⟨le_rfl, by linarith⟩ ⟨h₂.le, hy₂⟩ h₂).trans
        (sliceProd_strictAntiOn_Iic_neg hp2 x₁ h₁.le le_rfl h₁)

/-- Quadratic formula for `sliceProd` in the central rectangle $|x_1| \le p_1$, $|y| \le p_2$. -/
theorem sliceProd_eq_mid_band {p : TaxicabPlane} {x₁ y : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (-p.fst) p.fst) (hy : y ∈ Set.Icc (-p.snd) p.snd) :
    sliceProd p x₁ y = (p.fst + p.snd) ^ 2 - (x₁ + y) ^ 2 := by
  simp only [sliceProd, abs_of_nonpos (show x₁ - p.fst ≤ 0 by linarith [hx₁.2]),
    abs_of_nonpos (show y - p.snd ≤ 0 by linarith [hy.2]),
    abs_of_nonneg (show 0 ≤ x₁ + p.fst by linarith [hx₁.1]),
    abs_of_nonneg (show 0 ≤ y + p.snd by linarith [hy.1])]
  ring

/-- `sliceProd p x₁` is strictly decreasing on $[-x_1, p_2]$ when $|x_1| \le p_1$. -/
theorem sliceProd_strictAntiOn_Icc_neg {p : TaxicabPlane} (hp2 : 0 ≤ p.snd)
    {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (-p.fst) p.fst) :
    StrictAntiOn (sliceProd p x₁) (Set.Icc (-x₁) p.snd) := by
  intro y₁ hy₁ y₂ hy₂ hy
  by_cases h₂ : y₂ ≤ -p.snd
  · exact sliceProd_strictAntiOn_Iic_neg hp2 x₁ (show y₁ ≤ -p.snd by linarith) h₂ hy
  · by_cases h₁ : -p.snd ≤ y₁
    · rw [sliceProd_eq_mid_band hx₁ ⟨h₁, hy₁.2⟩, sliceProd_eq_mid_band hx₁ ⟨by linarith, hy₂.2⟩]
      nlinarith [hy₁.1]
    · push Not at h₁ h₂
      have hm : sliceProd p x₁ y₂ < sliceProd p x₁ (-p.snd) := by
        rw [sliceProd_eq_mid_band hx₁ ⟨h₂.le, hy₂.2⟩,
          sliceProd_eq_mid_band hx₁ ⟨le_rfl, by linarith⟩]
        nlinarith [hy₁.1]
      exact hm.trans (sliceProd_strictAntiOn_Iic_neg hp2 x₁ h₁.le le_rfl h₁)

/-- A function strictly decreasing on $(-\infty, c]$ and strictly increasing on $[c, \infty)$
attains its global minimum at $c$. -/
theorem min_of_anti_mono {φ : ℝ → ℝ} {c : ℝ}
    (hanti : StrictAntiOn φ (Set.Iic c)) (hmono : StrictMonoOn φ (Set.Ici c)) (y : ℝ) :
    φ c ≤ φ y := by
  rcases lt_trichotomy y c with hlt | rfl | hgt
  · exact (hanti hlt.le le_rfl hlt).le
  · exact le_rfl
  · exact (hmono le_rfl hgt.le hgt).le

/-- Uniqueness of level-set solutions on $\mathbb{R}$ for a V-shaped function around $c$. -/
theorem eq_pair_of_anti_mono {φ : ℝ → ℝ} {c yL yU v : ℝ}
    (hanti : StrictAntiOn φ (Set.Iic c)) (hmono : StrictMonoOn φ (Set.Ici c))
    (hyL : yL ≤ c) (hyU : c ≤ yU) (hvL : φ yL = v) (hvU : φ yU = v) (y : ℝ) :
    φ y = v ↔ y = yL ∨ y = yU := by
  refine ⟨fun hy ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hvL) (fun h ↦ h ▸ hvU)⟩
  rcases le_total y c with hle | hge
  · exact Or.inl (hanti.injOn hle hyL (hy.trans hvL.symm))
  · exact Or.inr (hmono.injOn hge hyU (hy.trans hvU.symm))

/-- Uniqueness of level-set solutions on $[a, \infty)$ for a V-shaped function around $c$. -/
theorem eq_pair_of_anti_mono_Ici {φ : ℝ → ℝ} {a c yL yU v : ℝ}
    (hanti : StrictAntiOn φ (Set.Icc a c)) (hmono : StrictMonoOn φ (Set.Ici c))
    (hyL : yL ∈ Set.Icc a c) (hyU : c ≤ yU) (hvL : φ yL = v) (hvU : φ yU = v)
    {y : ℝ} (hya : a ≤ y) :
    φ y = v ↔ y = yL ∨ y = yU := by
  refine ⟨fun hy ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hvL) (fun h ↦ h ▸ hvU)⟩
  rcases le_total y c with hle | hge
  · exact Or.inl (hanti.injOn ⟨hya, hle⟩ hyL (hy.trans hvL.symm))
  · exact Or.inr (hmono.injOn hge hyU (hy.trans hvU.symm))

/-! ### Right-branch functions and supercritical Jordan curve theorem -/

/-- Upper-right quadrant intercept parameter $\sqrt{(p_1 + p_2)^2 + r^2}$. -/
noncomputable def sVal (p : TaxicabPlane) (r : ℝ) : ℝ :=
  √((p.fst + p.snd) ^ 2 + r ^ 2)

theorem sVal_def (p : TaxicabPlane) (r : ℝ) :
    sVal p r = √((p.fst + p.snd) ^ 2 + r ^ 2) := by rfl

@[simp] theorem sVal_nonneg (p : TaxicabPlane) (r : ℝ) : 0 ≤ sVal p r :=
  Real.sqrt_nonneg _

theorem sq_sVal (p : TaxicabPlane) (r : ℝ) : (sVal p r) ^ 2 = (p.fst + p.snd) ^ 2 + r ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Lower-right quadrant intercept parameter $\sqrt{(p_1 - p_2)^2 + r^2}$. -/
noncomputable def tVal (p : TaxicabPlane) (r : ℝ) : ℝ :=
  √((p.fst - p.snd) ^ 2 + r ^ 2)

theorem tVal_def (p : TaxicabPlane) (r : ℝ) :
    tVal p r = √((p.fst - p.snd) ^ 2 + r ^ 2) := by rfl

@[simp] theorem tVal_nonneg (p : TaxicabPlane) (r : ℝ) : 0 ≤ tVal p r :=
  Real.sqrt_nonneg _

theorem sq_tVal (p : TaxicabPlane) (r : ℝ) : (tVal p r) ^ 2 = (p.fst - p.snd) ^ 2 + r ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Rightmost horizontal coordinate $-p_2 + \sqrt{(p_1 + p_2)^2 + r^2}$ of $K(p, -p; r)$. -/
noncomputable def xMax (p : TaxicabPlane) (r : ℝ) : ℝ :=
  -p.snd + sVal p r

theorem xMax_def (p : TaxicabPlane) (r : ℝ) : xMax p r = -p.snd + sVal p r := by rfl

/-- When $r > 0$ and $0 \le p_2 \le p_1$, we have $p_1 < \mathrm{xMax}(p, r)$. -/
theorem xMax_gt_fst {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {r : ℝ} (hr : 0 < r) : p.fst < xMax p r := by
  have hs : p.fst + p.snd < sVal p r := by
    have hlt : √((p.fst + p.snd) ^ 2) < sVal p r :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hr])
    rwa [Real.sqrt_sq (by linarith)] at hlt
  rw [xMax_def]; linarith

private lemma tVal_le_sVal {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst) (r : ℝ) :
    tVal p r ≤ sVal p r :=
  Real.sqrt_le_sqrt (by nlinarith)

/-- Lower branch of $K(p, -p; r)$ on $[p_1, \mathrm{xMax}(p, r)]$. -/
noncomputable def lowerRight (p : TaxicabPlane) (r x₁ : ℝ) : ℝ :=
  if x₁ ≤ tVal p r - p.snd then x₁ - tVal p r else -p.fst + √((x₁ + p.snd) ^ 2 - r ^ 2)

theorem lowerRight_def (p : TaxicabPlane) (r x₁ : ℝ) :
    lowerRight p r x₁ =
      if x₁ ≤ tVal p r - p.snd then x₁ - tVal p r
      else -p.fst + √((x₁ + p.snd) ^ 2 - r ^ 2) := by rfl

/-- `lowerRight p r` is continuous on $\mathbb{R}$ when $p_2 \le p_1$. -/
theorem continuous_lowerRight {p : TaxicabPlane} (hp12 : p.snd ≤ p.fst) (r : ℝ) :
    Continuous (lowerRight p r) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const fun x₁ hx₁ ↦ ?_
  have hsum : x₁ + p.snd = tVal p r := by linarith
  have hsq : (tVal p r) ^ 2 - r ^ 2 = (p.fst - p.snd) ^ 2 := by rw [sq_tVal]; ring
  rw [hsum, hsq, Real.sqrt_sq (by linarith)]; linarith

/-- At the right endpoint `xMax p r`, `lowerRight` equals $p_2$. -/
theorem lowerRight_xMax {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    (r : ℝ) : lowerRight p r (xMax p r) = p.snd := by
  rw [lowerRight_def]
  split_ifs with hle
  · have hst : sVal p r = tVal p r := le_antisymm (by rw [xMax_def] at hle; linarith)
      (tVal_le_sVal hp2 hp12 r)
    have hsq : (p.fst + p.snd) ^ 2 + r ^ 2 = (p.fst - p.snd) ^ 2 + r ^ 2 := by
      rw [← sq_sVal, ← sq_tVal, hst]
    have hp0 : p.fst * p.snd = 0 := by linarith
    have hp20 : p.snd = 0 := by
      rcases mul_eq_zero.mp hp0 with h1 | h2
      · linarith
      · exact h2
    simp [xMax, hp20, hst]
  · have hsum : xMax p r + p.snd = sVal p r := by rw [xMax_def]; ring
    have hsq : (sVal p r) ^ 2 - r ^ 2 = (p.fst + p.snd) ^ 2 := by rw [sq_sVal]; ring
    rw [hsum, hsq, Real.sqrt_sq (by linarith)]; ring

/-- For $p_1 \le x_1 < \mathrm{xMax}(p, r)$, `lowerRight p r x₁ < p.snd`. -/
theorem lowerRight_lt_snd {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {x₁ r : ℝ} (hx_ge : p.fst ≤ x₁) (hx_lt : x₁ < xMax p r) :
    lowerRight p r x₁ < p.snd := by
  rw [lowerRight_def]
  split_ifs with hle
  · by_cases hp20 : p.snd = 0
    · have hst : sVal p r = tVal p r := by simp [sVal, tVal, hp20]
      rw [xMax_def, hp20, hst] at hx_lt
      linarith
    · have hp2_pos : 0 < p.snd := lt_of_le_of_ne hp2 (Ne.symm hp20)
      linarith
  · push Not at hle
    have hlt_s : x₁ + p.snd < sVal p r := by rw [xMax_def] at hx_lt; linarith
    have hs2 : (x₁ + p.snd) ^ 2 < (sVal p r) ^ 2 :=
      (sq_lt_sq₀ (by linarith) (sVal_nonneg p r)).mpr hlt_s
    rw [sq_sVal] at hs2
    have hsq : (x₁ + p.snd) ^ 2 - r ^ 2 < (p.fst + p.snd) ^ 2 := by linarith
    have hgt_t : (tVal p r) ^ 2 < (x₁ + p.snd) ^ 2 :=
      (sq_lt_sq₀ (tVal_nonneg p r) (by linarith)).mpr (by linarith)
    rw [sq_tVal] at hgt_t
    have hnn : 0 ≤ (x₁ + p.snd) ^ 2 - r ^ 2 := by nlinarith [sq_nonneg (p.fst - p.snd)]
    have hsqrt_lt : √((x₁ + p.snd) ^ 2 - r ^ 2) < p.fst + p.snd := by
      have h1 := Real.sqrt_lt_sqrt hnn hsq
      rwa [Real.sqrt_sq (by linarith)] at h1
    linarith

/-- `lowerRight p r x₁` solves `sliceProd p x₁ y = r ^ 2` on $[p_1, \mathrm{xMax}(p, r)]$. -/
theorem sliceProd_lowerRight {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {r x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc p.fst (xMax p r)) :
    sliceProd p x₁ (lowerRight p r x₁) = r ^ 2 := by
  rw [lowerRight_def]
  split_ifs with hle
  · have hy_le : x₁ - tVal p r ≤ -p.snd := by linarith
    have ht_ge : p.fst - p.snd ≤ tVal p r := by
      have h1 : √((p.fst - p.snd) ^ 2) ≤ tVal p r :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
      rwa [Real.sqrt_sq (by linarith)] at h1
    simp only [sliceProd, abs_of_nonneg (show 0 ≤ x₁ - p.fst by linarith [hx₁.1]),
      abs_of_nonpos (show x₁ - tVal p r - p.snd ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ x₁ + p.fst by linarith [hx₁.1]),
      abs_of_nonpos (show x₁ - tVal p r + p.snd ≤ 0 by linarith)]
    calc
      (x₁ - p.fst + -(x₁ - tVal p r - p.snd)) * (x₁ + p.fst + -(x₁ - tVal p r + p.snd)) =
          (tVal p r) ^ 2 - (p.fst - p.snd) ^ 2 := by ring
      _ = r ^ 2 := by rw [sq_tVal]; ring
  · push Not at hle
    have hgt_t : (tVal p r) ^ 2 < (x₁ + p.snd) ^ 2 :=
      (sq_lt_sq₀ (tVal_nonneg p r) (by linarith [hx₁.1])).mpr (by linarith)
    have hle_s : (x₁ + p.snd) ^ 2 ≤ (sVal p r) ^ 2 :=
      (sq_le_sq₀ (by linarith [hx₁.1]) (sVal_nonneg p r)).mpr
        (by have h2 := hx₁.2; rw [xMax_def] at h2; linarith)
    rw [sq_tVal] at hgt_t
    rw [sq_sVal] at hle_s
    have hnn : 0 ≤ (x₁ + p.snd) ^ 2 - r ^ 2 := by nlinarith [sq_nonneg (p.fst - p.snd)]
    have hlow : p.fst - p.snd ≤ √((x₁ + p.snd) ^ 2 - r ^ 2) := by
      have h1 : √((p.fst - p.snd) ^ 2) ≤ √((x₁ + p.snd) ^ 2 - r ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_sq (by linarith)] at h1
    have hhigh : √((x₁ + p.snd) ^ 2 - r ^ 2) ≤ p.fst + p.snd := by
      have h1 : √((x₁ + p.snd) ^ 2 - r ^ 2) ≤ √((p.fst + p.snd) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_sq (by linarith)] at h1
    have hy_Icc : -p.fst + √((x₁ + p.snd) ^ 2 - r ^ 2) ∈ Set.Icc (-p.snd) p.snd :=
      ⟨by linarith, by linarith⟩
    rw [sliceProd_eq_right_band hp2 hp12 hx₁.1 hy_Icc]
    calc
      (x₁ + p.snd) ^ 2 - (-p.fst + √((x₁ + p.snd) ^ 2 - r ^ 2) + p.fst) ^ 2 =
          (x₁ + p.snd) ^ 2 - √((x₁ + p.snd) ^ 2 - r ^ 2) ^ 2 := by ring
      _ = r ^ 2 := by rw [Real.sq_sqrt hnn]; ring

/-- `sVal p r - x₁` solves `sliceProd p x₁ y = r ^ 2` on $[p_1, \mathrm{xMax}(p, r)]$. -/
theorem sliceProd_sVal_sub {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {r x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc p.fst (xMax p r)) :
    sliceProd p x₁ (sVal p r - x₁) = r ^ 2 := by
  have hy_ge : p.snd ≤ sVal p r - x₁ := by have h2 := hx₁.2; rw [xMax_def] at h2; linarith
  simp only [sliceProd, abs_of_nonneg (sub_nonneg.mpr hx₁.1),
    abs_of_nonneg (show 0 ≤ sVal p r - x₁ - p.snd by linarith),
    abs_of_nonneg (add_nonneg (hp2.trans (hp12.trans hx₁.1)) (hp2.trans hp12)),
    abs_of_nonneg (show 0 ≤ sVal p r - x₁ + p.snd by linarith)]
  calc
    (x₁ - p.fst + (sVal p r - x₁ - p.snd)) * (x₁ + p.fst + (sVal p r - x₁ + p.snd)) =
        (sVal p r) ^ 2 - (p.fst + p.snd) ^ 2 := by ring
    _ = r ^ 2 := by rw [sq_sVal]; ring

/-- Upper half-strip formula solves `sliceProd p x₁ y = r ^ 2` when $|x_1| \le p_1$ and
$y \ge p_2$. -/
theorem sliceProd_top_mid {p : TaxicabPlane} (hp2 : 0 ≤ p.snd)
    {r x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (-p.fst) p.fst)
    (hy_ge : p.snd ≤ -p.fst + √(r ^ 2 + (x₁ + p.snd) ^ 2)) :
    sliceProd p x₁ (-p.fst + √(r ^ 2 + (x₁ + p.snd) ^ 2)) = r ^ 2 := by
  set y := -p.fst + √(r ^ 2 + (x₁ + p.snd) ^ 2)
  have hy_add : y + p.fst = √(r ^ 2 + (x₁ + p.snd) ^ 2) := by simp [y]
  simp only [sliceProd, abs_of_nonpos (show x₁ - p.fst ≤ 0 by linarith [hx₁.2]),
    abs_of_nonneg (show 0 ≤ y - p.snd by linarith),
    abs_of_nonneg (show 0 ≤ x₁ + p.fst by linarith [hx₁.1]),
    abs_of_nonneg (show 0 ≤ y + p.snd by linarith)]
  calc
    (-(x₁ - p.fst) + (y - p.snd)) * (x₁ + p.fst + (y + p.snd)) =
        (y + p.fst) ^ 2 - (x₁ + p.snd) ^ 2 := by ring
    _ = r ^ 2 := by rw [hy_add, Real.sq_sqrt (by positivity)]; ring

/-- Complete characterization of `sliceProd p x₁ y = r ^ 2` in the right half-plane
$x_1 \ge p_1$. -/
theorem right_sliceProd_iff {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    (r : ℝ) {x₁ : ℝ} (hx₁ : p.fst ≤ x₁) (y : ℝ) :
    sliceProd p x₁ y = r ^ 2 ↔
      x₁ ≤ xMax p r ∧ (y = lowerRight p r x₁ ∨ y = sVal p r - x₁) := by
  have hanti := sliceProd_strictAntiOn_Iic hp2 hp12 hx₁
  have hmono := sliceProd_strictMonoOn_Ici hp2 x₁
  by_cases hle : x₁ ≤ xMax p r
  · have hyL : lowerRight p r x₁ ≤ p.snd := by
      rcases hle.eq_or_lt with rfl | hlt
      · exact (lowerRight_xMax hp2 hp12 r).le
      · exact (lowerRight_lt_snd hp2 hp12 hx₁ hlt).le
    have hyU : p.snd ≤ sVal p r - x₁ := by rw [xMax_def] at hle; linarith
    rw [eq_pair_of_anti_mono hanti hmono hyL hyU (sliceProd_lowerRight hp2 hp12 ⟨hx₁, hle⟩)
      (sliceProd_sVal_sub hp2 hp12 ⟨hx₁, hle⟩)]
    exact ⟨fun h ↦ ⟨hle, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · push Not at hle
    have hmin_gt : r ^ 2 < sliceProd p x₁ p.snd := by
      rw [sliceProd_eq_right_band hp2 hp12 hx₁ ⟨by linarith, le_rfl⟩]
      have hgt : sVal p r < x₁ + p.snd := by rw [xMax_def] at hle; linarith
      have hs_lt : (sVal p r) ^ 2 < (x₁ + p.snd) ^ 2 :=
        (sq_lt_sq₀ (sVal_nonneg p r) (by linarith)).mpr hgt
      rw [sq_sVal] at hs_lt
      linarith
    refine ⟨fun hy ↦ absurd hy (ne_of_gt (hmin_gt.trans_le (min_of_anti_mono hanti hmono y))),
      fun ⟨hc, _⟩ ↦ absurd hc (not_le.mpr hle)⟩

private noncomputable def upperGt (p : TaxicabPlane) (r x₁ : ℝ) : ℝ :=
  if x₁ ≤ -p.fst then -lowerRight p r (-x₁)
  else if x₁ ≤ p.fst then -p.fst + √(r ^ 2 + (x₁ + p.snd) ^ 2)
  else sVal p r - x₁

private noncomputable def lowerGt (p : TaxicabPlane) (r x₁ : ℝ) : ℝ :=
  -upperGt p r (-x₁)

private lemma fst_le_tVal_sub_of_ge {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {r : ℝ} (hr : p.fst + p.snd ≤ r) : p.fst ≤ tVal p r - p.snd := by
  have hle : p.fst + p.snd ≤ tVal p r := by
    have hr2 : (p.fst + p.snd) ^ 2 ≤ r ^ 2 :=
      (sq_le_sq₀ (by linarith) (by linarith)).mpr hr
    have h1 : √((p.fst + p.snd) ^ 2) ≤ tVal p r :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.fst - p.snd)])
    rwa [Real.sqrt_sq (by linarith)] at h1
  linarith

private lemma continuous_upperGt {p : TaxicabPlane} (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst)
    {r : ℝ} (hr : p.fst + p.snd ≤ r) : Continuous (upperGt p r) := by
  have hcont_mid : Continuous (fun x₁ : ℝ ↦ if x₁ ≤ p.fst
      then -p.fst + √(r ^ 2 + (x₁ + p.snd) ^ 2) else sVal p r - x₁) := by
    refine Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_id continuous_const fun x₁ hx ↦ ?_
    rw [hx]; simp only [sVal]; rw [add_comm (r ^ 2)]; ring
  refine Continuous.if_le (((continuous_lowerRight hp12 r).comp continuous_neg).neg) hcont_mid
    continuous_id continuous_const fun x₁ hx ↦ ?_
  rw [hx, neg_neg]
  split_ifs with h
  · have hlr : lowerRight p r p.fst = p.fst - tVal p r := by
      simp [lowerRight, fst_le_tVal_sub_of_ge hp2 hp12 hr]
    rw [hlr]; simp only [tVal]
    have hsq : r ^ 2 + (-p.fst + p.snd) ^ 2 = (p.fst - p.snd) ^ 2 + r ^ 2 := by ring
    rw [hsq]; ring
  · exact (h (by linarith)).elim

private lemma isJordanCurve_cassiniSet_stdPos_gt {p : TaxicabPlane}
    (hp2 : 0 ≤ p.snd) (hp12 : p.snd ≤ p.fst) {r : ℝ} (hr : p.fst + p.snd < r) :
    TauCeti.IsJordanCurve (cassiniSet p (-p) r) := by
  have hr_pos : 0 < r := by linarith
  have hxmax : p.fst < xMax p r := xMax_gt_fst hp2 hp12 hr_pos
  have hab : -xMax p r < xMax p r := by linarith
  have hcontU : Continuous (upperGt p r) := continuous_upperGt hp2 hp12 hr.le
  have hcontL : Continuous (lowerGt p r) := (hcontU.comp continuous_neg).neg
  have h1_end : upperGt p r (-xMax p r) = -p.snd := by
    simp only [upperGt]
    split_ifs with hc1 hc2
    · rw [neg_neg, lowerRight_xMax hp2 hp12 r]
    · linarith
    · linarith
  have h2_end : upperGt p r (xMax p r) = p.snd := by
    simp only [upperGt]
    split_ifs with hc1 hc2
    · linarith
    · linarith
    · rw [xMax_def]; ring
  have ha_end : lowerGt p r (-xMax p r) = upperGt p r (-xMax p r) := by
    simp only [lowerGt, neg_neg, h1_end, h2_end]
  have hb_end : lowerGt p r (xMax p r) = upperGt p r (xMax p r) := by
    simp only [lowerGt, h1_end, h2_end, neg_neg]
  have hmid_gt_snd : ∀ x₁ ∈ Set.Icc (-p.fst) p.fst,
      p.snd < -p.fst + √(r ^ 2 + (x₁ + p.snd) ^ 2) := fun x₁ _ ↦ by
    have hr2 : (p.fst + p.snd) ^ 2 < r ^ 2 := (sq_lt_sq₀ (by linarith) hr_pos.le).mpr hr
    have hlt_sq : p.fst + p.snd < √(r ^ 2 + (x₁ + p.snd) ^ 2) := by
      have h1 : √((p.fst + p.snd) ^ 2) < √(r ^ 2 + (x₁ + p.snd) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_nonneg (x₁ + p.snd)])
      rwa [Real.sqrt_sq (by linarith)] at h1
    linarith
  have hlt_Ioo : ∀ x₁ ∈ Set.Ioo (-xMax p r) (xMax p r), lowerGt p r x₁ < upperGt p r x₁ := by
    intro x₁ ⟨hxl, hxu⟩
    by_cases h1 : x₁ ≤ -p.fst
    · have hnx : p.fst ≤ -x₁ ∧ -x₁ < xMax p r := ⟨by linarith, by linarith⟩
      have hu : -p.snd < upperGt p r x₁ := by
        simp only [upperGt, h1, ↓reduceIte]
        linarith [lowerRight_lt_snd hp2 hp12 hnx.1 hnx.2]
      have hl : lowerGt p r x₁ < -p.snd := by
        simp only [lowerGt, upperGt]
        split_ifs with hle1 hle2
        · have hp0 : p.fst = 0 := by linarith
          have hp20 : p.snd = 0 := by linarith
          have hx0 : x₁ = 0 := by linarith
          simp only [neg_neg, hx0, hp20, neg_zero]
          have hlt0 := lowerRight_lt_snd hp2 hp12 (by linarith : p.fst ≤ 0)
            (by linarith : 0 < xMax p r)
          rwa [hp20] at hlt0
        · linarith [hmid_gt_snd (-x₁) ⟨by linarith, hle2⟩]
        · have hnx2 := hnx.2; rw [xMax_def] at hnx2; linarith
      linarith
    · push Not at h1
      have hu_snd : p.snd < upperGt p r x₁ := by
        simp only [upperGt, not_le.mpr h1, ↓reduceIte]
        split_ifs with h2
        · exact hmid_gt_snd x₁ ⟨h1.le, h2⟩
        · rw [xMax_def] at hxu; linarith
      have hl_snd : lowerGt p r x₁ < p.snd := by
        simp only [lowerGt, upperGt]
        split_ifs with h2 h3
        · simp only [neg_neg]; exact lowerRight_lt_snd hp2 hp12 (by linarith) hxu
        · linarith [hmid_gt_snd (-x₁) ⟨by linarith, h3⟩]
        · linarith
      linarith
  have hset_eq : cassiniSet p (-p) r =
      twoGraphSet (-xMax p r) (xMax p r) (lowerGt p r) (upperGt p r) := by
    ext x
    rw [mem_cassiniSet_neg_iff_sliceProd, mem_twoGraphSet_iff, Set.mem_Icc]
    by_cases hx_left : x.fst ≤ -p.fst
    · rw [← sliceProd_neg_neg p x.fst x.snd,
        right_sliceProd_iff hp2 hp12 r (by linarith) (-x.snd)]
      have hU : upperGt p r x.fst = -lowerRight p r (-x.fst) := by simp [upperGt, hx_left]
      have hL : lowerGt p r x.fst = -(sVal p r + x.fst) := by
        simp only [lowerGt, upperGt]
        split_ifs with hc1 hc2
        · have hp0 : p.fst = 0 := by linarith
          have hp20 : p.snd = 0 := by linarith
          have hx0 : x.fst = 0 := by linarith
          simp [hp0, hp20, hx0, lowerRight, sVal, tVal]
        · have hxp : x.fst = -p.fst := by linarith
          rw [hxp, neg_neg]; simp only [sVal]; rw [add_comm (r ^ 2)]; ring
        · ring
      rw [hU, hL]
      refine ⟨fun ⟨hle, hor⟩ ↦ ⟨⟨by linarith, by linarith⟩, ?_⟩,
        fun ⟨⟨hle, _⟩, hor⟩ ↦ ⟨by linarith, ?_⟩⟩
      · rcases hor with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rcases hor with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    · push Not at hx_left
      by_cases hx_mid : x.fst ≤ p.fst
      · have hx_Icc : x.fst ∈ Set.Icc (-p.fst) p.fst := ⟨hx_left.le, hx_mid⟩
        have hnx_Icc : -x.fst ∈ Set.Icc (-p.fst) p.fst := ⟨by linarith, by linarith⟩
        have hU : upperGt p r x.fst = -p.fst + √(r ^ 2 + (x.fst + p.snd) ^ 2) := by
          simp [upperGt, not_le.mpr hx_left, hx_mid]
        have hL : lowerGt p r x.fst = p.fst - √(r ^ 2 + (-x.fst + p.snd) ^ 2) := by
          simp only [lowerGt, upperGt]
          split_ifs with hc1 hc2
          · have hxp : x.fst = p.fst := by linarith
            simp only [hxp, neg_neg]
            have hlr : lowerRight p r p.fst = p.fst - tVal p r := by
              simp [lowerRight, fst_le_tVal_sub_of_ge hp2 hp12 hr.le]
            rw [hlr]; simp only [tVal]
            have hsq : r ^ 2 + (-p.fst + p.snd) ^ 2 = (p.fst - p.snd) ^ 2 + r ^ 2 := by ring
            rw [hsq]
          · ring
          · linarith
        rw [hU, hL]
        have hyU_gt : p.snd < -p.fst + √(r ^ 2 + (x.fst + p.snd) ^ 2) := hmid_gt_snd x.fst hx_Icc
        have hyL_lt : p.fst - √(r ^ 2 + (-x.fst + p.snd) ^ 2) < -p.snd := by
          linarith [hmid_gt_snd (-x.fst) hnx_Icc]
        have hvU : sliceProd p x.fst (-p.fst + √(r ^ 2 + (x.fst + p.snd) ^ 2)) = r ^ 2 :=
          sliceProd_top_mid hp2 hx_Icc hyU_gt.le
        have hvL : sliceProd p x.fst (p.fst - √(r ^ 2 + (-x.fst + p.snd) ^ 2)) = r ^ 2 := by
          rw [← sliceProd_neg_neg p x.fst, show -(p.fst - √(r ^ 2 + (-x.fst + p.snd) ^ 2)) =
            -p.fst + √(r ^ 2 + (-x.fst + p.snd) ^ 2) by ring]
          exact sliceProd_top_mid hp2 hnx_Icc (hmid_gt_snd (-x.fst) hnx_Icc).le
        refine ⟨fun hsol ↦ ⟨⟨by linarith, by linarith⟩, ?_⟩,
          fun ⟨_, hor⟩ ↦ hor.elim (fun h ↦ h ▸ hvL) (fun h ↦ h ▸ hvU)⟩
        by_cases h1 : x.snd ≤ -p.snd
        · exact Or.inl ((sliceProd_strictAntiOn_Iic_neg hp2 x.fst).injOn h1 hyL_lt.le
            (hsol.trans hvL.symm))
        · by_cases h2 : p.snd ≤ x.snd
          · exact Or.inr ((sliceProd_strictMonoOn_Ici hp2 x.fst).injOn h2 hyU_gt.le
              (hsol.trans hvU.symm))
          · exfalso
            push Not at h1 h2
            rw [sliceProd_eq_mid_band hx_Icc ⟨h1.le, h2.le⟩] at hsol
            have hr2 : (p.fst + p.snd) ^ 2 < r ^ 2 := (sq_lt_sq₀ (by linarith) hr_pos.le).mpr hr
            nlinarith [sq_nonneg (x.fst + x.snd)]
      · push Not at hx_mid
        rw [right_sliceProd_iff hp2 hp12 r hx_mid.le x.snd]
        have hU : upperGt p r x.fst = sVal p r - x.fst := by
          simp [upperGt, not_le.mpr hx_left, not_le.mpr hx_mid]
        have hL : lowerGt p r x.fst = lowerRight p r x.fst := by
          simp [lowerGt, upperGt, show -x.fst ≤ -p.fst by linarith]
        rw [hU, hL]
        exact ⟨fun ⟨hle, hor⟩ ↦ ⟨⟨by linarith, hle⟩, hor⟩, fun ⟨⟨_, hle⟩, hor⟩ ↦ ⟨hle, hor⟩⟩
  rw [hset_eq]
  exact isJordanCurve_twoGraphSet hab hcontL hcontU ha_end hb_end hlt_Ioo

/-- When $r > r^* = \frac{1}{2} d(p, q)$, the taxicab Cassini set $K(p, q; r)$ is a Jordan curve
(homeomorphic to `Circle`). -/
theorem isJordanCurve_cassiniSet_of_gt {p q : TaxicabPlane} {r : ℝ}
    (hr : criticalRadius p q < r) : TauCeti.IsJordanCurve (cassiniSet p q r) := by
  obtain ⟨φ, hstd, hq⟩ := exists_isometryEquiv_midpoint_inStandardPosition p q
  obtain ⟨hp2, hp12, -, -, -, -⟩ := stdPos_min_max hstd
  have hcrit : criticalRadius p q = (φ p).fst + (φ p).snd := by
    rw [criticalRadius_def, ← φ.dist_eq p q, ← criticalRadius_def, criticalRadius_of_stdPos hstd]
  rw [hcrit] at hr
  have himg : φ.toHomeomorph '' cassiniSet p q r = cassiniSet (φ p) (-φ p) r := by
    change φ '' cassiniSet p q r = _
    rw [image_isometryEquiv_cassiniSet, hq]
  rw [← TauCeti.isJordanCurve_image_homeomorph_iff φ.toHomeomorph, himg]
  exact isJordanCurve_cassiniSet_stdPos_gt hp2 hp12 hr

/-! ### Three-arc parametrization of `twoSquaresSharingEdge` -/

/-- Parametrization $t \mapsto (0, 1 - t)$ of the shared vertical edge of
`twoSquaresSharingEdge`. -/
noncomputable def sqMidParam (t : ℝ) : TaxicabPlane :=
  pt 0 (1 - t)

/-- Parametrization of the right three-edge outer arc of `twoSquaresSharingEdge` on $[0, 1]$. -/
noncomputable def sqOuterRightParam (t : ℝ) : TaxicabPlane :=
  if t ≤ 1 / 3 then pt (3 * t) 1
  else if t ≤ 2 / 3 then pt 1 (2 - 3 * t)
  else pt (3 - 3 * t) 0

/-- Parametrization of the left three-edge outer arc of `twoSquaresSharingEdge` on $[0, 1]$. -/
noncomputable def sqOuterLeftParam (t : ℝ) : TaxicabPlane :=
  pt (-(sqOuterRightParam t).fst) (sqOuterRightParam t).snd

/-- Continuity of `sqMidParam`. -/
theorem continuous_sqMidParam : Continuous sqMidParam :=
  continuous_pt continuous_const (by fun_prop)

/-- Injectivity of `sqMidParam` on $[0, 1]$. -/
theorem injOn_sqMidParam : Set.InjOn sqMidParam (Set.Icc (0 : ℝ) 1) := fun t₁ _ t₂ _ h ↦ by
  have hs := congr_arg WithLp.snd h; simp only [sqMidParam, pt_snd] at hs; linarith

/-- Continuity of `sqOuterRightParam`. -/
theorem continuous_sqOuterRightParam : Continuous sqOuterRightParam := by
  have hc2 : Continuous (fun t : ℝ ↦
      if t ≤ 2 / 3 then pt 1 (2 - 3 * t) else pt (3 - 3 * t) 0) := by
    refine Continuous.if_le (continuous_pt continuous_const (by fun_prop))
      (continuous_pt (by fun_prop) continuous_const) continuous_id continuous_const fun t ht ↦ ?_
    rw [ht]; ext <;> norm_num
  refine Continuous.if_le (continuous_pt (by fun_prop) continuous_const) hc2
    continuous_id continuous_const fun t ht ↦ ?_
  rw [ht]
  split_ifs with h
  · ext <;> norm_num
  · norm_num at h

/-- Injectivity of `sqOuterRightParam` on $[0, 1]$. -/
theorem injOn_sqOuterRightParam : Set.InjOn sqOuterRightParam (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hf := congr_arg WithLp.fst heq
  have hs := congr_arg WithLp.snd heq
  by_cases h1 : t₁ ≤ 1 / 3 <;> by_cases h2 : t₁ ≤ 2 / 3 <;>
    by_cases h3 : t₂ ≤ 1 / 3 <;> by_cases h4 : t₂ ≤ 2 / 3 <;>
    simp only [sqOuterRightParam, h1, h2, h3, h4, ↓reduceIte, pt_fst, pt_snd] at hf hs <;>
    linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]

/-- Continuity of `sqOuterLeftParam`. -/
theorem continuous_sqOuterLeftParam : Continuous sqOuterLeftParam :=
  continuous_pt (continuous_fst_tp.comp continuous_sqOuterRightParam).neg
    (continuous_snd_tp.comp continuous_sqOuterRightParam)

/-- Injectivity of `sqOuterLeftParam` on $[0, 1]$. -/
theorem injOn_sqOuterLeftParam : Set.InjOn sqOuterLeftParam (Set.Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ h
  apply injOn_sqOuterRightParam ht₁ ht₂
  ext
  · have hf := congr_arg WithLp.fst h; simp only [sqOuterLeftParam, pt_fst] at hf; linarith
  · have hs := congr_arg WithLp.snd h; simp only [sqOuterLeftParam, pt_snd] at hs; exact hs

/-- Endpoint values of the three arcs of `twoSquaresSharingEdge`. -/
theorem sqArc_endpoints :
    sqMidParam 0 = pt 0 1 ∧ sqMidParam 1 = pt 0 0 ∧
      sqOuterRightParam 0 = pt 0 1 ∧ sqOuterRightParam 1 = pt 0 0 ∧
      sqOuterLeftParam 0 = pt 0 1 ∧ sqOuterLeftParam 1 = pt 0 0 := by
  have hr0 : sqOuterRightParam 0 = pt 0 1 := by
    simp only [sqOuterRightParam]
    split_ifs with h1 h2
    · ext <;> norm_num
    · norm_num at h1
    · norm_num at h1
  have hr1 : sqOuterRightParam 1 = pt 0 0 := by
    simp only [sqOuterRightParam]
    split_ifs with h1 h2
    · norm_num at h1
    · norm_num at h2
    · ext <;> norm_num
  refine ⟨by simp [sqMidParam], by simp [sqMidParam], hr0, hr1, ?_, ?_⟩
  · simp [sqOuterLeftParam, hr0]
  · simp [sqOuterLeftParam, hr1]

/-- First-coordinate sign characterization of the three arcs of `twoSquaresSharingEdge`. -/
theorem sqArc_fst_signs :
    (∀ y ∈ sqMidParam '' Set.Icc (0 : ℝ) 1, y.fst = 0) ∧
      (∀ y ∈ sqOuterRightParam '' Set.Icc (0 : ℝ) 1,
        0 ≤ y.fst ∧ (y.fst = 0 → y = pt 0 1 ∨ y = pt 0 0)) ∧
      (∀ y ∈ sqOuterLeftParam '' Set.Icc (0 : ℝ) 1,
        y.fst ≤ 0 ∧ (y.fst = 0 → y = pt 0 1 ∨ y = pt 0 0)) := by
  obtain ⟨_, _, hr0, hr1, _, _⟩ := sqArc_endpoints
  have hB₁ : ∀ y ∈ sqOuterRightParam '' Set.Icc (0 : ℝ) 1,
      0 ≤ y.fst ∧ (y.fst = 0 → y = pt 0 1 ∨ y = pt 0 0) := by
    rintro _ ⟨t, ⟨ht_ge, ht_le⟩, rfl⟩
    rcases ht_ge.eq_or_lt with rfl | ht_pos
    · rw [hr0]; simp
    · rcases ht_le.eq_or_lt with rfl | ht_lt
      · rw [hr1]; simp
      · have hpos : 0 < (sqOuterRightParam t).fst := by
          simp only [sqOuterRightParam]
          split_ifs with h1 h2 <;> simp <;> linarith
        exact ⟨hpos.le, fun h0 ↦ absurd h0 hpos.ne'⟩
  refine ⟨?_, hB₁, ?_⟩
  · rintro _ ⟨t, _, rfl⟩; simp [sqMidParam]
  · rintro _ ⟨t, ht, rfl⟩
    have h := hB₁ (sqOuterRightParam t) ⟨t, ht, rfl⟩
    simp only [sqOuterLeftParam, pt_fst]
    refine ⟨by linarith [h.1], fun h0 ↦ ?_⟩
    rcases h.2 (by linarith) with h1 | h1
    · left; rw [h1]; simp
    · right; rw [h1]; simp

/-- The union of the three parametrized arcs on $[0, 1]$ equals `twoSquaresSharingEdge`. -/
theorem sqParts_union_eq :
    ((sqMidParam '' Set.Icc (0 : ℝ) 1) ∪ (sqOuterRightParam '' Set.Icc (0 : ℝ) 1)) ∪
        (sqOuterLeftParam '' Set.Icc (0 : ℝ) 1) = twoSquaresSharingEdge := by
  rw [twoSquaresSharingEdge_def, frontier_boxIcc, frontier_boxIcc]
  ext y
  refine ⟨?_, ?_⟩
  · rintro ((⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩) | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    · left; simp only [sqMidParam, pt_fst, pt_snd, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩, by simp⟩
    · left; simp only [sqOuterRightParam, Set.mem_ofPred_eq, Set.mem_Icc]
      split_ifs with h1 h2 <;> simp only [pt_fst, pt_snd]
      · exact ⟨⟨by linarith, by linarith⟩, ⟨zero_le_one, le_rfl⟩, by simp⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith, by linarith⟩, by simp⟩
      · exact ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · right; simp only [sqOuterLeftParam, sqOuterRightParam, Set.mem_ofPred_eq, Set.mem_Icc]
      split_ifs with h1 h2 <;> simp only [pt_fst, pt_snd]
      · exact ⟨⟨by linarith, by linarith⟩, ⟨zero_le_one, le_rfl⟩, by simp⟩
      · exact ⟨⟨le_rfl, by norm_num⟩, ⟨by linarith, by linarith⟩, by simp⟩
      · exact ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · rintro (⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hor⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hor⟩)
    · rcases hor with h | h | h | h
      · left; left; refine ⟨1 - y.snd, ⟨by linarith, by linarith⟩, ?_⟩
        ext <;> simp [sqMidParam, h]
      · left; right; refine ⟨(2 - y.snd) / 3, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [sqOuterRightParam]
        split_ifs with c1 c2
        · have hy1' : y.snd = 1 := by linarith
          (ext <;> simp [h, hy1']); ring
        · (ext <;> simp [h]); ring
        · linarith
      · left; right; refine ⟨(3 - y.fst) / 3, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [sqOuterRightParam]
        split_ifs with c1 c2
        · linarith
        · have hx1' : y.fst = 1 := by linarith
          (ext <;> simp [h, hx1']); ring
        · (ext <;> simp [h]); ring
      · left; right; refine ⟨y.fst / 3, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [sqOuterRightParam]
        split_ifs with c1 c2
        · (ext <;> simp [h]); ring
        · linarith
        · linarith
    · rcases hor with h | h | h | h
      · right; refine ⟨(2 - y.snd) / 3, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [sqOuterLeftParam, sqOuterRightParam]
        split_ifs with c1 c2
        · have hy1' : y.snd = 1 := by linarith
          (ext <;> simp [h, hy1']); ring
        · (ext <;> simp [h]); ring
        · linarith
      · left; left; refine ⟨1 - y.snd, ⟨by linarith, by linarith⟩, ?_⟩
        ext <;> simp [sqMidParam, h]
      · right; refine ⟨(3 + y.fst) / 3, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [sqOuterLeftParam, sqOuterRightParam]
        split_ifs with c1 c2
        · linarith
        · have hx1' : y.fst = -1 := by linarith
          (ext <;> simp [h, hx1']); ring
        · (ext <;> simp [h]); ring
      · right; refine ⟨-y.fst / 3, ⟨by linarith, by linarith⟩, ?_⟩
        simp only [sqOuterLeftParam, sqOuterRightParam]
        split_ifs with c1 c2
        · (ext <;> simp [h]); ring
        · linarith
        · linarith

end Papers.arxiv_2403_05734
