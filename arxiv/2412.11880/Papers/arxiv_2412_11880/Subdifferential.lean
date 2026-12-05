module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heinz H. Bauschke, Walaa M. Moursi, and Shambhavi Singh,
"Eckstein-Ferris-Pennanen-Robinson duality revisited: paramonotonicity, total Fenchel-Rockafellar
duality, and the Chambolle-Pock operator", arXiv:2412.11880v2 (arxivFinal.tex, Oct 28, 2025;
Optimization, 1-23 (2025), DOI 10.1080/02331934.2025.2577413), https://arxiv.org/abs/2412.11880.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 and
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11880.Paramonotone
public import PaperLib.Analysis.Convex.FenchelRockafellar

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Analysis.Convex.LegendreDuality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Subdifferential Setting, Total Fenchel–Rockafellar Duality, and Unconstrained LASSO

Formalization of Section 6 of `arXiv:2412.11880v2` (`arxivFinal.tex`, October 28, 2025):
specialization of EFPR duality to $A = \partial f$ and $B = \partial g$ for proper, lower
semicontinuous, convex functionals $f : X \to (-\infty, \infty]$ and $g : Y \to (-\infty, \infty]$,
including Fermat/subdifferential inclusions, equality of optimal-solution sets when
$Z \neq \varnothing$, equivalence between $Z \neq \varnothing$ and total Fenchel–Rockafellar
duality, the zero-gap unattained $\exp/\exp^*$ counterexample on $\mathbb{R}^2$, and the
unconstrained LASSO problem.

## Main declarations

All declarations live in `Papers.arxiv_2412_11880`:

- **Extended-real argmin, optimal values, and subdifferential inclusions**:
  `erealArgmin`, `primalVal`, `dualVal`, `weak_duality`, `primalSol_subset_zeroSet_sum_subdiff`,
  `zeroSet_sum_subdiff_subset_zeroSet_subdiff`, `zeroSet_subdiff_eq_erealArgmin`,
  `primalSol_subset_erealArgmin`.
- **Traversal image inclusion and collapse**:
  `adjoint_image_traverseK_subset_of_mem_erealArgmin`, `erealArgmin_eq_primalSol_of_nonempty`,
  `subdifferential_chains_eq_of_primalSol_nonempty`.
- **Total Fenchel–Rockafellar duality**:
  `TotalDuality`, `nonempty_primalSol_iff_totalDuality`,
  `nonempty_primalSol_iff_totalDuality_and_eq_erealArgmin`.
- **Zero-gap unattained $\exp/\exp^*$ counterexample**:
  `expConj`, `fenchelConjugate_exp_eq_expConj`, `expPairF`, `expPairG`,
  `expPair_zero_duality_gap_unattained`.
- **Unconstrained LASSO problem**:
  `lassoF`, `lassoG`, `lassoObj`, `subdifferential_lassoF_eq`, `subdifferential_lassoG_eq`,
  `fenchelConjugate_lassoF`, `fenchelConjugate_lassoG`, `lasso_totalDuality`,
  `lasso_dualSol_eq_singleton`, `lasso_primalSol_eq`, `lasso_primalSol_singleton_of_injective`,
  `lasso_primalSol_eq_singleton_zero_of_interior`.

## Source correspondence

Formalizes Section 6 of `arXiv:2412.11880v2` (`arxivFinal.tex`,
October 28, 2025):
- `\label{p:fgincl}`: `primalSol_subset_zeroSet_sum_subdiff`,
  `zeroSet_sum_subdiff_subset_zeroSet_subdiff`, `zeroSet_subdiff_eq_erealArgmin`,
  `primalSol_subset_erealArgmin`.
- `\label{t:fg}`: `adjoint_image_traverseK_subset_of_mem_erealArgmin`.
- `\label{c:fg}`: `erealArgmin_eq_primalSol_of_nonempty`,
  `subdifferential_chains_eq_of_primalSol_nonempty`.
- `\label{e:mumu*}` & `\label{t:td}`: `primalVal`, `dualVal`, `weak_duality`, `TotalDuality`,
  `nonempty_primalSol_iff_totalDuality`,
  `nonempty_primalSol_iff_totalDuality_and_eq_erealArgmin`.
- Zero-gap unattained example: `expConj`, `fenchelConjugate_exp_eq_expConj`, `expPairF`,
  `expPairG`, `expPair_zero_duality_gap_unattained`.
- Unconstrained LASSO: `lassoF`, `lassoG`, `lassoObj`,
  `subdifferential_lassoF_eq`, `subdifferential_lassoG_eq`, `fenchelConjugate_lassoF`,
  `fenchelConjugate_lassoG`, `lasso_totalDuality`, `lasso_dualSol_eq_singleton`,
  `lasso_primalSol_eq`, `lasso_primalSol_singleton_of_injective`,
  `lasso_primalSol_eq_singleton_zero_of_interior`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11880

open MonotoneOperator Set
open scoped InnerProductSpace Pointwise

/-! ### Extended-Real Argmin, Optimal Values, and Subdifferential Inclusions -/

section SubdifferentialDuality

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Global minimizers of an extended-real function $\varphi : X \to [-\infty, \infty]$ whose
minimum value is finite (`≠ ⊥` and `≠ ⊤`). -/
def erealArgmin (φ : X → EReal) : Set X :=
  {x : X | φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ ∀ z : X, φ x ≤ φ z}

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- Definitional unfolding of `erealArgmin`. -/
theorem erealArgmin_def (φ : X → EReal) :
    erealArgmin φ = {x : X | φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ ∀ z : X, φ x ≤ φ z} := rfl

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
@[simp, grind =]
theorem mem_erealArgmin_iff {φ : X → EReal} {x : X} :
    x ∈ erealArgmin φ ↔ φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ ∀ z : X, φ x ≤ φ z := Iff.rfl

/-- Primal Fenchel–Rockafellar optimal value $\mu := \inf_{x \in X} (f(x) + g(L x))$. -/
noncomputable def primalVal (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal) : EReal :=
  ⨅ x : X, (f x + g (L x))

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Definitional unfolding of `primalVal`. -/
theorem primalVal_def (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal) :
    primalVal f L g = ⨅ x : X, (f x + g (L x)) := rfl

/-- Dual Fenchel–Rockafellar optimal value $\mu^* := \inf_{y \in Y} (g^*(y) + f^*(-L^* y))$. -/
noncomputable def dualVal (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal) : EReal :=
  ⨅ y : Y, (TauCeti.fenchelConjugate (innerₗ Y) g y +
    TauCeti.fenchelConjugate (innerₗ X) f (-L.adjoint y))

/-- Definitional unfolding of `dualVal`. -/
theorem dualVal_def (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal) :
    dualVal f L g = ⨅ y : Y, (TauCeti.fenchelConjugate (innerₗ Y) g y +
      TauCeti.fenchelConjugate (innerₗ X) f (-L.adjoint y)) := rfl

private lemma weak_duality_pointwise {f : X → EReal} {L : X →L[ℝ] Y} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥) (x : X) (y : Y) :
    -(TauCeti.fenchelConjugate (innerₗ Y) g y +
        TauCeti.fenchelConjugate (innerₗ X) f (-L.adjoint y)) ≤ f x + g (L x) := by
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_add_of_ne_bot (hg_bot (L x))]; exact le_top
  rcases eq_or_ne (g (L x)) ⊤ with hgLx | hgLx
  · rw [hgLx, EReal.add_top_of_ne_bot (hf_bot x)]; exact le_top
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hgy | hgy
  · have hbot := TauCeti.fenchelConjugate_ne_bot (innerₗ X) hfx (-L.adjoint y)
    rw [hgy, EReal.top_add_of_ne_bot hbot, EReal.neg_top]; exact bot_le
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ X) f (-L.adjoint y)) ⊤ with hfy | hfy
  · have hbot := TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hgLx y
    rw [hfy, EReal.add_top_of_ne_bot hbot, EReal.neg_top]; exact bot_le
  have hfy1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ X) hfx hfy
  have hfy2 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ Y) hgLx hgy
  rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at hfy1
  rw [innerₗ_apply_apply] at hfy2
  have hfb := TauCeti.fenchelConjugate_ne_bot (innerₗ X) hfx (-L.adjoint y)
  have hgb := TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hgLx y
  rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_toReal hgLx (hg_bot (L x)),
    ← EReal.coe_toReal hgy hgb, ← EReal.coe_toReal hfy hfb, ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith

/-- **Weak Fenchel–Rockafellar duality**: for any $f : X \to \overline{\mathbb{R}}$ and
$g : Y \to \overline{\mathbb{R}}$ never taking $\bot$, $-\mu^* \le \mu$. -/
theorem weak_duality {f : X → EReal} {L : X →L[ℝ] Y} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥) :
    -dualVal f L g ≤ primalVal f L g := by
  rw [primalVal_def]
  refine le_iInf fun x ↦ ?_
  rw [← neg_neg (f x + g (L x))]
  refine (EReal.negOrderIso.map_rel_iff).mpr ?_
  rw [dualVal_def]
  refine le_iInf fun y ↦ ?_
  rw [← neg_neg (TauCeti.fenchelConjugate _ g y + TauCeti.fenchelConjugate _ f (-L.adjoint y))]
  exact (EReal.negOrderIso.map_rel_iff).mpr (weak_duality_pointwise hf_bot hg_bot x y)

/-- Chain-rule zero-set inclusion:
$Z = \mathrm{zer}(\partial f + L^* \circ \partial g \circ L) \subseteq
\mathrm{zer}(\partial f + \partial(g \circ L))$. -/
theorem primalSol_subset_zeroSet_sum_subdiff (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal) :
    primalSol (TauCeti.subdifferential (innerₗ X) f) L
        (TauCeti.subdifferential (innerₗ Y) g) ⊆
      zeroSet (opAdd (TauCeti.subdifferential (innerₗ X) f)
        (TauCeti.subdifferential (innerₗ X) (fun x ↦ g (L x)))) := by
  intro x hx
  rw [mem_primalSol_iff] at hx
  obtain ⟨y, hyg, hyf⟩ := hx
  rw [mem_zeroSet_iff, mem_opAdd_iff]
  refine ⟨-L.adjoint y, hyf, L.adjoint y, ?_, neg_add_cancel _⟩
  exact TauCeti.image_subdifferential_comp_subset (innerₗ X) (innerₗ Y) L.toLinearMap
    L.adjoint.toLinearMap (fun u v ↦ ContinuousLinearMap.adjoint_inner_right L u v) g x
    ⟨y, hyg, rfl⟩

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Sum-rule zero-set inclusion:
$\mathrm{zer}(\partial f + \partial(g \circ L)) \subseteq \mathrm{zer}\,\partial(f + g \circ L)$. -/
theorem zeroSet_sum_subdiff_subset_zeroSet_subdiff (f : X → EReal) (L : X →L[ℝ] Y)
    (g : Y → EReal) :
    zeroSet (opAdd (TauCeti.subdifferential (innerₗ X) f)
        (TauCeti.subdifferential (innerₗ X) (fun x ↦ g (L x)))) ⊆
      zeroSet (TauCeti.subdifferential (innerₗ X) (fun x ↦ f x + g (L x))) := by
  intro x hx
  rw [mem_zeroSet_iff, mem_opAdd_iff] at hx
  obtain ⟨u, hu, v, hv, huv⟩ := hx
  rw [mem_zeroSet_iff, ← huv]
  exact TauCeti.subdifferential_add_subset (innerₗ X) f (fun z ↦ g (L z)) x ⟨u, hu, v, hv, rfl⟩

omit [CompleteSpace X] in
/-- Fermat's rule for extended-real functionals:
$\mathrm{zer}(\partial \varphi) = \mathrm{argmin}\,\varphi$. -/
theorem zeroSet_subdiff_eq_erealArgmin (φ : X → EReal) :
    zeroSet (TauCeti.subdifferential (innerₗ X) φ) = erealArgmin φ := by
  ext x
  simp only [mem_zeroSet_iff, TauCeti.mem_subdifferential_iff, innerₗ_apply_apply, inner_zero_right,
    EReal.coe_zero, add_zero, mem_erealArgmin_iff]

/-- Every primal EFPR subdifferential solution globally minimizes $f + g \circ L$:
$Z \subseteq \mathrm{argmin}(f + g \circ L)$. -/
theorem primalSol_subset_erealArgmin (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal) :
    primalSol (TauCeti.subdifferential (innerₗ X) f) L
        (TauCeti.subdifferential (innerₗ Y) g) ⊆
      erealArgmin (fun x ↦ f x + g (L x)) := by
  rw [← zeroSet_subdiff_eq_erealArgmin]
  exact (primalSol_subset_zeroSet_sum_subdiff f L g).trans
    (zeroSet_sum_subdiff_subset_zeroSet_subdiff f L g)

/-- For any $f$ and $g$ never taking $\bot$, if $z \in Z$ and
$x \in \mathrm{argmin}(f + g \circ L)$, then $L^*(K_z) \subseteq L^*(K_x)$. -/
theorem adjoint_image_traverseK_subset_of_mem_erealArgmin
    (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    {z x : X} (hz : z ∈ primalSol (TauCeti.subdifferential (innerₗ X) f) L
      (TauCeti.subdifferential (innerₗ Y) g))
    (hx : x ∈ erealArgmin (fun w ↦ f w + g (L w))) :
    L.adjoint '' traverseK (TauCeti.subdifferential (innerₗ X) f) L
        (TauCeti.subdifferential (innerₗ Y) g) z ⊆
      L.adjoint '' traverseK (TauCeti.subdifferential (innerₗ X) f) L
        (TauCeti.subdifferential (innerₗ Y) g) x := by
  have hz_min := primalSol_subset_erealArgmin f L g hz
  obtain ⟨_, hz_top, hmin_z⟩ := mem_erealArgmin_iff.mp hz_min
  obtain ⟨_, hx_top, hmin_x⟩ := mem_erealArgmin_iff.mp hx
  have heq_fg : f z + g (L z) = f x + g (L x) := le_antisymm (hmin_z x) (hmin_x z)
  have hfz_top : f z ≠ ⊤ := fun ht ↦ hz_top (ht ▸ EReal.top_add_of_ne_bot (hg_bot (L z)))
  have hgLz_top : g (L z) ≠ ⊤ := fun ht ↦ hz_top (ht ▸ EReal.add_top_of_ne_bot (hf_bot z))
  have hfx_top : f x ≠ ⊤ := fun ht ↦ hx_top (ht ▸ EReal.top_add_of_ne_bot (hg_bot (L x)))
  have hgLx_top : g (L x) ≠ ⊤ := fun ht ↦ hx_top (ht ▸ EReal.add_top_of_ne_bot (hf_bot x))
  have hfg_real : (f z).toReal - (f x).toReal = (g (L x)).toReal - (g (L z)).toReal := by
    rw [← EReal.coe_toReal hfz_top (hf_bot z), ← EReal.coe_toReal hgLz_top (hg_bot (L z)),
      ← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hgLx_top (hg_bot (L x)),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq_fg
    linarith
  rintro u ⟨v, hvK, rfl⟩
  obtain ⟨hv_f, hv_g⟩ := mem_traverseK_iff.mp hvK
  have h1 : (f z).toReal - (f x).toReal ≤ ⟪x - z, L.adjoint v⟫_ℝ := by
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hv_f hfx_top
    rw [innerₗ_apply_apply, inner_neg_right] at hsub
    linarith
  have h2 : ⟪x - z, L.adjoint v⟫_ℝ ≤ (g (L x)).toReal - (g (L z)).toReal := by
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hv_g hgLx_top
    rw [innerₗ_apply_apply] at hsub
    rw [ContinuousLinearMap.adjoint_inner_right, map_sub]
    linarith
  have hmid : (f z).toReal - (f x).toReal = ⟪x - z, L.adjoint v⟫_ℝ :=
    le_antisymm h1 (h2.trans_eq hfg_real.symm)
  have hmid_g : ⟪L x - L z, v⟫_ℝ = (g (L x)).toReal - (g (L z)).toReal := by
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right, ← hmid, hfg_real]
  have hfy_f : -L.adjoint v ∈ TauCeti.subdifferential (innerₗ X) f x := by
    have hfy_z := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
      (innerₗ X) hv_f
    rw [innerₗ_apply_apply] at hfy_z
    have hconj_top := TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ X) hv_f
    have hconj_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ X) hfz_top (-L.adjoint v)
    rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply,
      ← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hconj_top hconj_bot,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]
    rw [inner_neg_right] at hfy_z ⊢
    rw [inner_sub_left] at hmid
    linarith
  have hfy_g : v ∈ TauCeti.subdifferential (innerₗ Y) g (L x) := by
    have hfy_z := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
      (innerₗ Y) hv_g
    rw [innerₗ_apply_apply] at hfy_z
    have hconj_top := TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ Y) hv_g
    have hconj_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hgLz_top v
    rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply,
      ← EReal.coe_toReal hgLx_top (hg_bot (L x)), ← EReal.coe_toReal hconj_top hconj_bot,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]
    rw [inner_sub_left] at hmid_g
    linarith
  exact ⟨v, mem_traverseK_iff.mpr ⟨hfy_f, hfy_g⟩, rfl⟩

/-- For any $f$ and $g$ never taking $\bot$, if $Z = \mathrm{zer}(\partial f + L^* \circ \partial g
\circ L)$ is nonempty, then $Z = \mathrm{argmin}(f + g \circ L)$. -/
theorem erealArgmin_eq_primalSol_of_nonempty (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hne : (primalSol (TauCeti.subdifferential (innerₗ X) f) L
      (TauCeti.subdifferential (innerₗ Y) g)).Nonempty) :
    primalSol (TauCeti.subdifferential (innerₗ X) f) L (TauCeti.subdifferential (innerₗ Y) g) =
      erealArgmin (fun x ↦ f x + g (L x)) := by
  refine Subset.antisymm (primalSol_subset_erealArgmin f L g) fun x hx ↦ ?_
  obtain ⟨z, hz⟩ := hne
  obtain ⟨v, hvK⟩ := nonempty_traverseK_iff.mpr hz
  obtain ⟨w, hwKx, _⟩ :=
    adjoint_image_traverseK_subset_of_mem_erealArgmin f L g hf_bot hg_bot hz hx ⟨v, hvK, rfl⟩
  exact nonempty_traverseK_iff.mp ⟨w, hwKx⟩

/-- When $f$ and $g$ never take $\bot$ and $Z \neq \varnothing$, all four optimal-solution sets
$Z$, $\mathrm{zer}(\partial f + \partial(g \circ L))$, $\mathrm{zer}\,\partial(f + g \circ L)$,
and $\mathrm{argmin}(f + g \circ L)$ coincide. -/
theorem subdifferential_chains_eq_of_primalSol_nonempty (f : X → EReal) (L : X →L[ℝ] Y)
    (g : Y → EReal) (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hne : (primalSol (TauCeti.subdifferential (innerₗ X) f) L
      (TauCeti.subdifferential (innerₗ Y) g)).Nonempty) :
    primalSol (TauCeti.subdifferential (innerₗ X) f) L (TauCeti.subdifferential (innerₗ Y) g) =
        zeroSet (opAdd (TauCeti.subdifferential (innerₗ X) f)
          (TauCeti.subdifferential (innerₗ X) (fun x ↦ g (L x)))) ∧
      zeroSet (opAdd (TauCeti.subdifferential (innerₗ X) f)
          (TauCeti.subdifferential (innerₗ X) (fun x ↦ g (L x)))) =
        zeroSet (TauCeti.subdifferential (innerₗ X) (fun x ↦ f x + g (L x))) ∧
      zeroSet (TauCeti.subdifferential (innerₗ X) (fun x ↦ f x + g (L x))) =
        erealArgmin (fun x ↦ f x + g (L x)) := by
  have h1 := primalSol_subset_zeroSet_sum_subdiff f L g
  have h2 := zeroSet_sum_subdiff_subset_zeroSet_subdiff f L g
  have h3 := zeroSet_subdiff_eq_erealArgmin (fun x ↦ f x + g (L x))
  have h4 := erealArgmin_eq_primalSol_of_nonempty f L g hf_bot hg_bot hne
  refine ⟨Subset.antisymm h1 ?_, Subset.antisymm h2 ?_, h3⟩
  · intro x hx; rw [h4]; exact h3 ▸ h2 hx
  · intro x hx; rw [h3, ← h4] at hx; exact h1 hx

/-- **Total Fenchel–Rockafellar duality predicate**: $\mu^* = -\mu \in \mathbb{R}$ and both
the primal infimum defining $\mu$ and the dual infimum defining $\mu^*$ are attained. -/
def TotalDuality (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal) : Prop :=
  ∃ (r : ℝ) (x : X) (y : Y),
    primalVal f L g = (r : EReal) ∧ dualVal f L g = (-r : EReal) ∧
      f x + g (L x) = (r : EReal) ∧
      TauCeti.fenchelConjugate (innerₗ Y) g y +
        TauCeti.fenchelConjugate (innerₗ X) f (-L.adjoint y) = (-r : EReal)

/-- Definitional unfolding of `TotalDuality`. -/
theorem totalDuality_def (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal) :
    TotalDuality f L g = ∃ (r : ℝ) (x : X) (y : Y),
      primalVal f L g = (r : EReal) ∧ dualVal f L g = (-r : EReal) ∧
        f x + g (L x) = (r : EReal) ∧
        TauCeti.fenchelConjugate (innerₗ Y) g y +
          TauCeti.fenchelConjugate (innerₗ X) f (-L.adjoint y) = (-r : EReal) := rfl

/-- **Total Fenchel–Rockafellar duality equivalence**: for any $f$ and $g$ never taking $\bot$,
$Z \neq \varnothing$ if and only if total Fenchel–Rockafellar duality holds ($\mu^* = -\mu \in
\mathbb{R}$ with both infima attained). -/
theorem nonempty_primalSol_iff_totalDuality (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥) :
    (primalSol (TauCeti.subdifferential (innerₗ X) f) L
        (TauCeti.subdifferential (innerₗ Y) g)).Nonempty ↔
      TotalDuality f L g := by
  have hadj (x : X) (y : Y) : innerₗ X x (L.adjoint.toLinearMap y) =
      innerₗ Y (L.toLinearMap x) y := ContinuousLinearMap.adjoint_inner_right L x y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hyK⟩ := nonempty_traverseK_iff.mpr hx
    obtain ⟨hy_f, hy_g⟩ := mem_traverseK_iff.mp hyK
    have hfx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hy_f
    have hgLx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hy_g
    have hkt := (TauCeti.kuhn_tucker_fenchel_iff (innerₗ X) (innerₗ Y)
      L.toLinearMap L.adjoint.toLinearMap hadj hf_bot hg_bot x (-y)).mpr
      ⟨by simpa using hy_f, by simpa using hy_g⟩
    obtain ⟨_, _, hfy_top, hgy_top, hgap⟩ := hkt
    simp only [neg_neg, ContinuousLinearMap.coe_coe, map_neg] at hfy_top hgy_top hgap
    have hfg_bot : f x + g (L x) ≠ ⊥ := fun h ↦
      (EReal.add_eq_bot_iff.mp h).elim (hf_bot x) (hg_bot (L x))
    have hfg_top : f x + g (L x) ≠ ⊤ := EReal.add_ne_top hfx_top hgLx_top
    set r : ℝ := (f x + g (L x)).toReal
    have hr : f x + g (L x) = (r : EReal) := (EReal.coe_toReal hfg_top hfg_bot).symm
    have hprimal_le : primalVal f L g ≤ (r : EReal) := hr ▸ iInf_le _ x
    have hy_conj_bot : TauCeti.fenchelConjugate (innerₗ Y) g y ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hgLx_top y
    have hf_conj_bot : TauCeti.fenchelConjugate (innerₗ X) f (-L.adjoint y) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ X) hfx_top (-L.adjoint y)
    have hy_sum : TauCeti.fenchelConjugate (innerₗ Y) g y +
        TauCeti.fenchelConjugate (innerₗ X) f (-L.adjoint y) = (-r : EReal) := by
      rw [hr] at hgap
      rw [← EReal.coe_toReal hgy_top hy_conj_bot, ← EReal.coe_toReal hfy_top hf_conj_bot]
        at hgap ⊢
      norm_cast at hgap ⊢
      linarith
    have hdual_le : dualVal f L g ≤ (-r : EReal) := hy_sum ▸ iInf_le _ y
    have hweak := weak_duality hf_bot hg_bot (f := f) (L := L) (g := g)
    have hprimal_eq : primalVal f L g = (r : EReal) := by
      refine le_antisymm hprimal_le ?_
      have h1 : (-(-r : EReal)) ≤ -dualVal f L g :=
        (EReal.negOrderIso.map_rel_iff).mpr hdual_le
      simpa using h1.trans hweak
    have hdual_eq : dualVal f L g = (-r : EReal) := by
      refine le_antisymm hdual_le ?_
      rw [← neg_neg (dualVal f L g)]
      exact (EReal.negOrderIso.map_rel_iff).mpr (hprimal_eq ▸ hweak)
    exact ⟨r, x, y, hprimal_eq, hdual_eq, hr, hy_sum⟩
  · rintro ⟨r, x, y, -, -, hfx, hgy⟩
    have hfx_top : f x ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_add_of_ne_bot (hg_bot (L x))] at hfx; exact EReal.coe_ne_top r hfx.symm
    have hgLx_top : g (L x) ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.add_top_of_ne_bot (hf_bot x)] at hfx; exact EReal.coe_ne_top r hfx.symm
    have hy_conj_bot : TauCeti.fenchelConjugate (innerₗ Y) g y ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hgLx_top y
    have hf_conj_bot : TauCeti.fenchelConjugate (innerₗ X) f (-L.adjoint y) ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ X) hfx_top (-L.adjoint y)
    have hgy_top : TauCeti.fenchelConjugate (innerₗ Y) g y ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_add_of_ne_bot hf_conj_bot] at hgy; exact EReal.coe_ne_top (-r) hgy.symm
    have hfy_top : TauCeti.fenchelConjugate (innerₗ X) f (-L.adjoint y) ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.add_top_of_ne_bot hy_conj_bot] at hgy; exact EReal.coe_ne_top (-r) hgy.symm
    have hgap : f x + g (L x) = -TauCeti.fenchelConjugate (innerₗ X) f (-L.adjoint y) -
        TauCeti.fenchelConjugate (innerₗ Y) g y := by
      rw [hfx, ← EReal.coe_toReal hgy_top hy_conj_bot, ← EReal.coe_toReal hfy_top hf_conj_bot]
      rw [← EReal.coe_toReal hgy_top hy_conj_bot, ← EReal.coe_toReal hfy_top hf_conj_bot] at hgy
      norm_cast at hgy ⊢
      linarith
    have hkt := (TauCeti.kuhn_tucker_fenchel_iff (innerₗ X) (innerₗ Y)
      L.toLinearMap L.adjoint.toLinearMap hadj hf_bot hg_bot x (-y)).mp
      ⟨hfx_top, hgLx_top, by simpa, by simpa, by simpa using hgap⟩
    exact ⟨x, mem_primalSol_iff.mpr ⟨y, by simpa using hkt.2, by simpa using hkt.1⟩⟩

/-- For any $f$ and $g$ never taking $\bot$, $Z \neq \varnothing$ if and only if total
Fenchel–Rockafellar duality holds and $Z = \mathrm{argmin}(f + g \circ L)$. -/
theorem nonempty_primalSol_iff_totalDuality_and_eq_erealArgmin
    (f : X → EReal) (L : X →L[ℝ] Y) (g : Y → EReal)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥) :
    (primalSol (TauCeti.subdifferential (innerₗ X) f) L
        (TauCeti.subdifferential (innerₗ Y) g)).Nonempty ↔
      TotalDuality f L g ∧
        primalSol (TauCeti.subdifferential (innerₗ X) f) L
            (TauCeti.subdifferential (innerₗ Y) g) =
          erealArgmin (fun x ↦ f x + g (L x)) :=
  ⟨fun h ↦ ⟨(nonempty_primalSol_iff_totalDuality f L g hf_bot hg_bot).mp h,
    erealArgmin_eq_primalSol_of_nonempty f L g hf_bot hg_bot h⟩,
   fun ⟨htd, _⟩ ↦ (nonempty_primalSol_iff_totalDuality f L g hf_bot hg_bot).mpr htd⟩

end SubdifferentialDuality

/-! ### Zero-Gap Unattained Example on `ℝ²` (`exp` and `exp*`) -/

section ExpZeroGapExample

open Filter Topology

/-- Legendre–Fenchel conjugate of $\exp$ on $\mathbb{R}$: $\infty$ for $\xi < 0$, $0$ at
$\xi = 0$, and $\xi \ln \xi - \xi$ for $\xi > 0$. -/
noncomputable def expConj (ξ : ℝ) : EReal :=
  if ξ < 0 then ⊤ else if ξ = 0 then 0 else ((ξ * Real.log ξ - ξ : ℝ) : EReal)

/-- Definitional unfolding of `expConj`. -/
theorem expConj_def (ξ : ℝ) :
    expConj ξ = if ξ < 0 then ⊤ else if ξ = 0 then 0 else ((ξ * Real.log ξ - ξ : ℝ) : EReal) :=
  rfl

@[simp, grind =]
theorem expConj_of_neg {ξ : ℝ} (hξ : ξ < 0) : expConj ξ = ⊤ := by
  simp [expConj_def, hξ]

@[simp, grind =]
theorem expConj_zero : expConj 0 = 0 := by
  simp [expConj_def]

@[simp, grind =]
theorem expConj_of_pos {ξ : ℝ} (hξ : 0 < ξ) :
    expConj ξ = ((ξ * Real.log ξ - ξ : ℝ) : EReal) := by
  simp [expConj_def, not_lt.mpr hξ.le, hξ.ne']

@[simp]
theorem expConj_ne_bot (ξ : ℝ) : expConj ξ ≠ ⊥ := by
  rw [expConj_def]
  split_ifs
  · exact top_ne_bot
  · exact EReal.zero_ne_bot
  · exact EReal.coe_ne_bot _

/-- Exact formula for `TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (Real.exp z : EReal))`. -/
theorem fenchelConjugate_exp_eq_expConj (ξ : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z : ℝ ↦ (Real.exp z : EReal)) ξ = expConj ξ := by
  rw [TauCeti.fenchelConjugate_apply]
  rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
  · rw [expConj_of_neg hξ, eq_top_iff]
    refine le_of_forall_lt fun a ha ↦ ?_
    induction a with
    | bot =>
      refine lt_iSup_iff.mpr ⟨0, ?_⟩
      simpa using EReal.bot_lt_coe (-1)
    | top => exact False.elim (lt_irrefl _ ha)
    | coe t =>
      have htend : Tendsto (fun x : ℝ ↦ x * ξ - Real.exp x) atBot atTop := by
        have hexp : Tendsto (fun x : ℝ ↦ Real.exp x) atBot (𝓝 0) := Real.tendsto_exp_atBot
        have hmul : Tendsto (fun x : ℝ ↦ x * ξ) atBot atTop :=
          Filter.Tendsto.atBot_mul_const_of_neg hξ tendsto_id
        exact hmul.atTop_add hexp.neg
      obtain ⟨x, hx⟩ := (htend.eventually (Filter.eventually_gt_atTop t)).exists
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hx) ?_
      exact (le_iSup (fun z : ℝ ↦ ((innerₗ ℝ z ξ : EReal) - (Real.exp z : EReal))) x).trans_eq'
        (by simp [mul_comm])
  · rw [expConj_zero]
    refine le_antisymm (iSup_le fun x ↦ ?_) (le_of_forall_lt fun a ha ↦ ?_)
    · simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub]
      rw [← EReal.coe_neg, EReal.coe_nonpos]
      exact neg_nonpos.mpr (Real.exp_pos x).le
    · induction a with
      | bot =>
        refine lt_of_le_of_lt bot_le (lt_of_lt_of_le (EReal.bot_lt_coe (-Real.exp 0)) ?_)
        exact (le_iSup (fun z : ℝ ↦ ((innerₗ ℝ z (0 : ℝ) : EReal) - (Real.exp z : EReal)))
          0).trans_eq' (by simp)
      | top => exact False.elim (not_lt_of_ge le_top ha)
      | coe t =>
        have htneg : t < 0 := EReal.coe_lt_coe_iff.mp ha
        obtain ⟨x, hx⟩ :=
          ((Real.tendsto_exp_atBot).eventually (Iio_mem_nhds (neg_pos.mpr htneg))).exists
        have hlt : (t : EReal) < ((-Real.exp x : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.mpr (by linarith)
        exact lt_of_lt_of_le hlt
          ((le_iSup (fun z : ℝ ↦ ((innerₗ ℝ z (0 : ℝ) : EReal) - (Real.exp z : EReal))) x).trans_eq'
            (by simp))
  · rw [expConj_of_pos hξ]
    have hval := TauCeti.fenchelConjugate_exp_toReal_apply hξ
    have hbot := TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ)
      (f := fun z : ℝ ↦ (Real.exp z : EReal)) (EReal.coe_ne_top (Real.exp 0)) ξ
    have htop : (⨆ x : ℝ, ((innerₗ ℝ x ξ : EReal) - (Real.exp x : EReal))) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (EReal.coe_ne_top (ξ * Real.log ξ - ξ)) (iSup_le fun x ↦ ?_)
      rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have h := Real.add_one_le_exp (x - Real.log ξ)
      have hex : Real.exp (x - Real.log ξ) = Real.exp x / ξ := by
        rw [Real.exp_sub, Real.exp_log hξ]
      have hmul : ξ * (x - Real.log ξ + 1) ≤ ξ * (Real.exp x / ξ) :=
        mul_le_mul_of_nonneg_left (hex ▸ h) hξ.le
      rw [mul_div_cancel₀ _ hξ.ne'] at hmul
      linarith
    rw [TauCeti.fenchelConjugate_apply] at hbot hval
    rw [← hval]
    exact (EReal.coe_toReal htop hbot).symm

/-- Function $f(x_1, x_2) = \exp(x_1) + \exp^*(x_2)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def expPairF (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (Real.exp (x.ofLp 0) : EReal) + expConj (x.ofLp 1)

/-- Function $g(x_1, x_2) = \exp(x_1) + \exp^*(-x_2)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def expPairG (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (Real.exp (x.ofLp 0) : EReal) + expConj (-x.ofLp 1)

/-- Definitional unfolding of `expPairF`. -/
theorem expPairF_def (x : EuclideanSpace ℝ (Fin 2)) :
    expPairF x = (Real.exp (x.ofLp 0) : EReal) + expConj (x.ofLp 1) := rfl

/-- Definitional unfolding of `expPairG`. -/
theorem expPairG_def (x : EuclideanSpace ℝ (Fin 2)) :
    expPairG x = (Real.exp (x.ofLp 0) : EReal) + expConj (-x.ofLp 1) := rfl

@[simp]
theorem expPairF_ne_bot (x : EuclideanSpace ℝ (Fin 2)) : expPairF x ≠ ⊥ := by
  rw [expPairF_def, ne_eq, EReal.add_eq_bot_iff]
  rintro (h | h) <;> simp at h

@[simp]
theorem expPairG_ne_bot (x : EuclideanSpace ℝ (Fin 2)) : expPairG x ≠ ⊥ := by
  rw [expPairG_def, ne_eq, EReal.add_eq_bot_iff]
  rintro (h | h) <;> simp at h

private lemma inner_fin2_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma fenchelConjugate_expConj_eq_exp (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) expConj y = (Real.exp y : EReal) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | (Real.exp p.1 : EReal) ≤ p.2} := by
    have heq : {p : ℝ × ℝ | (Real.exp p.1 : EReal) ≤ p.2} =
        {p : ℝ × ℝ | p.1 ∈ univ ∧ Real.exp p.1 ≤ p.2} := by
      ext p; simp [EReal.coe_le_coe_iff]
    rw [heq]
    exact convexOn_exp.convex_epigraph
  have hlsc : LowerSemicontinuous (fun z : ℝ ↦ (Real.exp z : EReal)) :=
    continuous_coe_real_ereal.comp Real.continuous_exp |>.lowerSemicontinuous
  have h1 := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ (G := ℝ)
    (f := fun z : ℝ ↦ (Real.exp z : EReal)) hconv hlsc (fun z ↦ EReal.coe_ne_bot _)
  have heq : TauCeti.fenchelConjugate (innerₗ ℝ) (fun z : ℝ ↦ (Real.exp z : EReal)) = expConj :=
    funext fenchelConjugate_exp_eq_expConj
  rw [heq] at h1
  exact congrFun h1 y

/-- **Zero-duality-gap unattained counterexample**: for $X = Y = \mathbb{R}^2$,
$L = \mathrm{Id}$, $f(x_1, x_2) = \exp(x_1) + \exp^*(x_2)$, and
$g(x_1, x_2) = \exp(x_1) + \exp^*(-x_2)$, we have $\mu = \mu^* = 0$ (no duality gap),
yet neither the primal nor the dual Fenchel–Rockafellar problem attains its infimum
(and hence $Z = \varnothing$). -/
theorem expPair_zero_duality_gap_unattained :
    primalVal expPairF (.id ℝ (EuclideanSpace ℝ (Fin 2))) expPairG = 0 ∧
      dualVal expPairF (.id ℝ (EuclideanSpace ℝ (Fin 2))) expPairG = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (0 : EReal) < expPairF x + expPairG (ContinuousLinearMap.id ℝ _ x)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        (0 : EReal) < TauCeti.fenchelConjugate (innerₗ _) expPairG y +
          TauCeti.fenchelConjugate (innerₗ _) expPairF
            (-ContinuousLinearMap.adjoint (.id ℝ _) y)) := by
  have hfg_pos : ∀ x : EuclideanSpace ℝ (Fin 2),
      (0 : EReal) < expPairF x + expPairG x := fun x ↦ by
    rw [expPairF_def, expPairG_def]
    rcases lt_trichotomy (x.ofLp 1) 0 with hx1 | hx1 | hx1
    · rw [expConj_of_neg hx1, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (by
          rw [ne_eq, EReal.add_eq_bot_iff]; rintro (h | h) <;> simp at h)]
      simp
    · rw [hx1, neg_zero, expConj_zero, add_zero, ← EReal.coe_add, EReal.coe_pos]
      linarith [Real.exp_pos (x.ofLp 0)]
    · rw [expConj_of_neg (neg_lt_zero.mpr hx1), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.add_top_of_ne_bot (by
          rw [ne_eq, EReal.add_eq_bot_iff]; rintro (h | h) <;> simp at h)]
      simp
  have hprimal : primalVal expPairF (.id ℝ _) expPairG = 0 := by
    refine le_antisymm ?_ (by rw [primalVal_def]; exact le_iInf fun x ↦ (hfg_pos x).le)
    by_contra hlt
    push Not at hlt
    rcases eq_or_ne (primalVal expPairF (.id ℝ _) expPairG) ⊤ with htop | hne_top
    · have h0 : primalVal expPairF (.id ℝ _) expPairG ≤ expPairF 0 + expPairG 0 :=
        iInf_le (fun x ↦ expPairF x + expPairG (ContinuousLinearMap.id ℝ _ x)) 0
      have h0_eq : expPairF 0 + expPairG 0 = ((2 : ℝ) : EReal) := by
        have hof0 : (0 : EuclideanSpace ℝ (Fin 2)).ofLp = 0 := rfl
        rw [expPairF_def, expPairG_def, hof0, Pi.zero_apply, Pi.zero_apply, Real.exp_zero,
          neg_zero, expConj_zero, add_zero, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        norm_num
      rw [htop, h0_eq, top_le_iff] at h0
      exact EReal.coe_ne_top 2 h0
    rcases eq_or_ne (primalVal expPairF (.id ℝ _) expPairG) ⊥ with hbot | hne_bot
    · have h0 : (0 : EReal) ≤ primalVal expPairF (.id ℝ _) expPairG := by
        rw [primalVal_def]; exact le_iInf fun x ↦ (hfg_pos x).le
      rw [hbot] at h0; simp at h0
    set μr : ℝ := (primalVal expPairF (.id ℝ _) expPairG).toReal
    have hμ_pos : 0 < μr := by
      have h0 : (0 : EReal) < (μr : EReal) := by
        rw [EReal.coe_toReal hne_top hne_bot]; exact hlt
      exact EReal.coe_pos.mp h0
    obtain ⟨t, ht⟩ :=
      (Real.tendsto_exp_atBot.eventually (Iio_mem_nhds (by linarith : μr / 2 > 0))).exists
    have hval : primalVal expPairF (.id ℝ _) expPairG ≤
        expPairF (WithLp.toLp 2 ![t, 0]) + expPairG (WithLp.toLp 2 ![t, 0]) :=
      iInf_le (fun x ↦ expPairF x + expPairG (ContinuousLinearMap.id ℝ _ x))
        (WithLp.toLp 2 ![t, 0])
    have heq : expPairF (WithLp.toLp 2 ![t, 0]) + expPairG (WithLp.toLp 2 ![t, 0]) =
        ((2 * Real.exp t : ℝ) : EReal) := by
      simp [expPairF_def, expPairG_def, two_mul]
    rw [heq] at hval
    have hval' : (μr : EReal) ≤ ((2 * Real.exp t : ℝ) : EReal) := by
      rw [EReal.coe_toReal hne_top hne_bot]
      exact hval
    rw [EReal.coe_le_coe_iff] at hval'
    linarith
  have hconjF : ∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.fenchelConjugate (innerₗ _) expPairF y =
        expConj (y.ofLp 0) + (Real.exp (y.ofLp 1) : EReal) := fun y ↦ by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · rw [innerₗ_apply_apply, inner_fin2_eq, expPairF_def]
      rcases eq_or_ne (expConj (x.ofLp 1)) ⊤ with htop | hne_top
      · rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]; exact bot_le
      have h1 : ((x.ofLp 0 * y.ofLp 0 : ℝ) : EReal) - (Real.exp (x.ofLp 0) : EReal) ≤
          expConj (y.ofLp 0) := by
        rw [← fenchelConjugate_exp_eq_expConj]
        refine (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun z : ℝ ↦ (Real.exp z : EReal))
          (x.ofLp 0) (y.ofLp 0)).trans_eq' ?_
        simp [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      have h2 : ((x.ofLp 1 * y.ofLp 1 : ℝ) : EReal) - expConj (x.ofLp 1) ≤
          (Real.exp (y.ofLp 1) : EReal) := by
        rw [← fenchelConjugate_expConj_eq_exp]
        refine (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) expConj
          (x.ofLp 1) (y.ofLp 1)).trans_eq' ?_
        simp [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      have hadd := add_le_add h1 h2
      have hrew : ((x.ofLp 0 * y.ofLp 0 : ℝ) : EReal) - (Real.exp (x.ofLp 0) : EReal) +
          (((x.ofLp 1 * y.ofLp 1 : ℝ) : EReal) - expConj (x.ofLp 1)) =
          ((x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 : ℝ) : EReal) -
            ((Real.exp (x.ofLp 0) : EReal) + expConj (x.ofLp 1)) := by
        rw [← EReal.coe_toReal hne_top (expConj_ne_bot _)]
        norm_cast; ring
      rwa [hrew] at hadd
    · have hsep1 : expConj (y.ofLp 0) =
          ⨆ x₀ : ℝ, ((x₀ * y.ofLp 0 : ℝ) : EReal) - (Real.exp x₀ : EReal) := by
        rw [← fenchelConjugate_exp_eq_expConj, TauCeti.fenchelConjugate_apply]
        exact iSup_congr fun x₀ ↦ by
          simp [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      have hsep2 : (Real.exp (y.ofLp 1) : EReal) =
          ⨆ x₁ : ℝ, ((x₁ * y.ofLp 1 : ℝ) : EReal) - expConj x₁ := by
        rw [← fenchelConjugate_expConj_eq_exp, TauCeti.fenchelConjugate_apply]
        exact iSup_congr fun x₁ ↦ by
          simp [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hsep1, hsep2]
      refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
      obtain ⟨x₀, hx₀⟩ := lt_iSup_iff.mp ha
      obtain ⟨x₁, hx₁⟩ := lt_iSup_iff.mp hb
      have hx1_top : expConj x₁ ≠ ⊤ := by
        intro htop
        rw [htop, EReal.sub_top] at hx₁
        exact not_le_of_gt hx₁ bot_le
      have hmem := le_iSup (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((innerₗ _ x y : EReal) - expPairF x)) (WithLp.toLp 2 ![x₀, x₁])
      have hrew : ((innerₗ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![x₀, x₁]) y : EReal) -
          expPairF (WithLp.toLp 2 ![x₀, x₁])) =
          (((x₀ * y.ofLp 0 : ℝ) : EReal) - (Real.exp x₀ : EReal)) +
            (((x₁ * y.ofLp 1 : ℝ) : EReal) - expConj x₁) := by
        rw [innerₗ_apply_apply, inner_fin2_eq, expPairF_def]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← EReal.coe_toReal hx1_top (expConj_ne_bot _)]
        norm_cast; ring
      exact (add_le_add hx₀.le hx₁.le).trans (hrew ▸ hmem)
  have hconjG : ∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.fenchelConjugate (innerₗ _) expPairG y =
        expConj (y.ofLp 0) + (Real.exp (-y.ofLp 1) : EReal) := fun y ↦ by
    let swapNeg : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 0, -x.ofLp 1]
        invFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 0, -x.ofLp 1]
        left_inv := fun x ↦ by ext i; fin_cases i <;> simp
        right_inv := fun x ↦ by ext i; fin_cases i <;> simp
        map_add' := fun x z ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp
        norm_map' := fun x ↦ by
          have hsq : ‖WithLp.toLp 2 ![x.ofLp 0, -x.ofLp 1]‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_fin2_eq,
              inner_fin2_eq]
            simp
          exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq }
    have heqG : expPairG = fun x ↦ expPairF (swapNeg x) := by
      funext x; simp [expPairG_def, expPairF_def, swapNeg]
    rw [heqG, TauCeti.fenchelConjugate_apply]
    have hsup : (⨆ x, ((innerₗ _ x y : EReal) - expPairF (swapNeg x))) =
        TauCeti.fenchelConjugate (innerₗ _) expPairF (swapNeg y) := by
      rw [TauCeti.fenchelConjugate_apply, ← swapNeg.toEquiv.iSup_comp]
      refine iSup_congr fun x ↦ ?_
      have hinv : swapNeg (swapNeg.toEquiv x) = x := swapNeg.left_inv x
      have hinn : innerₗ (EuclideanSpace ℝ (Fin 2)) (swapNeg.toEquiv x) y =
          innerₗ (EuclideanSpace ℝ (Fin 2)) x (swapNeg y) := by
        rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_fin2_eq, inner_fin2_eq]
        simp [swapNeg]
      rw [hinv, hinn]
    rw [hsup, hconjF]
    simp [swapNeg]
  have hdual_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      TauCeti.fenchelConjugate (innerₗ _) expPairG y +
          TauCeti.fenchelConjugate (innerₗ _) expPairF (-ContinuousLinearMap.adjoint (.id ℝ _) y) =
        expPairF (WithLp.toLp 2 ![-y.ofLp 1, -y.ofLp 0]) +
          expPairG (WithLp.toLp 2 ![-y.ofLp 1, -y.ofLp 0]) := fun y ↦ by
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hconjG y, hconjF (-y)]
    simp only [expPairF_def, expPairG_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hneg0 : (-y).ofLp 0 = -y.ofLp 0 := rfl
    have hneg1 : (-y).ofLp 1 = -y.ofLp 1 := rfl
    rw [hneg0, hneg1, neg_neg, add_add_add_comm,
      add_comm (expConj (y.ofLp 0)) (expConj (-y.ofLp 0))]
    abel
  refine ⟨hprimal, ?_, fun x ↦ hfg_pos x, fun y ↦ ?_⟩
  · rw [dualVal_def]
    simp_rw [hdual_eq]
    let e : EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun y ↦ WithLp.toLp 2 ![-y.ofLp 1, -y.ofLp 0]
        invFun := fun x ↦ WithLp.toLp 2 ![-x.ofLp 1, -x.ofLp 0]
        left_inv := fun y ↦ by ext i; fin_cases i <;> simp
        right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
    have hbij : (⨅ y, (expPairF (e y) + expPairG (e y))) =
        ⨅ x, (expPairF x + expPairG x) :=
      le_antisymm
        (le_iInf fun x ↦ (iInf_le (fun y ↦ expPairF (e y) + expPairG (e y))
          (e.symm x)).trans_eq (by rw [e.apply_symm_apply]))
        (le_iInf fun y ↦ iInf_le (fun x ↦ expPairF x + expPairG x) (e y))
    change (⨅ y, (expPairF (e y) + expPairG (e y))) = 0
    rw [hbij]
    simpa [primalVal_def] using hprimal
  · rw [hdual_eq]; exact hfg_pos _

end ExpZeroGapExample

/-! ### Unconstrained LASSO Problem -/

section LassoExample

private lemma lassoF_convex_epigraph {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      ((lam * ∑ i : Fin n, |p.1.ofLp i| - ⟪p.1, L.adjoint b⟫_ℝ : ℝ) : EReal) ≤ p.2} := by
  have hfun : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦
      lam * ∑ i : Fin n, |z.ofLp i| - ⟪z, L.adjoint b⟫_ℝ) := by
    refine ⟨convex_univ, fun x _ y _ a b' ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsum : ∑ i : Fin n, |(a • x + b' • y).ofLp i| ≤
        a * ∑ i : Fin n, |x.ofLp i| + b' * ∑ i : Fin n, |y.ofLp i| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change |a * x.ofLp i + b' * y.ofLp i| ≤ a * |x.ofLp i| + b' * |y.ofLp i|
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hlin : ⟪a • x + b' • y, L.adjoint b⟫_ℝ =
        a * ⟪x, L.adjoint b⟫_ℝ + b' * ⟪y, L.adjoint b⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left hsum hlam.le
    linarith
  have heq : {p : EuclideanSpace ℝ (Fin n) × ℝ |
      ((lam * ∑ i : Fin n, |p.1.ofLp i| - ⟪p.1, L.adjoint b⟫_ℝ : ℝ) : EReal) ≤ p.2} =
      {p | p.1 ∈ Set.univ ∧ lam * ∑ i : Fin n, |p.1.ofLp i| - ⟪p.1, L.adjoint b⟫_ℝ ≤ p.2} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
  rw [heq]
  exact hfun.convex_epigraph

/-- Primal LASSO regularizer $f(x) = \lambda \|x\|_1 - \langle x, L^* b \rangle$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lassoF {m n : ℕ} (lam : ℝ) (L : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((lam * ∑ i : Fin n, |x.ofLp i| - ⟪x, L.adjoint b⟫_ℝ : ℝ) : EReal)

/-- Primal LASSO data-fidelity term $g(y) = \frac{1}{2} \|y\|^2 + \frac{1}{2} \|b\|^2$ on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def lassoG {m : ℕ} (b : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  (((1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `lassoF`. -/
theorem lassoF_def {m n : ℕ} (lam : ℝ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    lassoF lam L b x =
      ((lam * ∑ i : Fin n, |x.ofLp i| - ⟪x, L.adjoint b⟫_ℝ : ℝ) : EReal) := rfl

/-- Definitional unfolding of `lassoG`. -/
theorem lassoG_def {m : ℕ} (b y : EuclideanSpace ℝ (Fin m)) :
    lassoG b y = (((1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2 : ℝ) : EReal) := rfl

/-- Primal LASSO objective identity $f(x) + g(L x) = \frac{1}{2} \|L x - b\|^2 + \lambda \|x\|_1$.
-/
theorem lassoObj {m n : ℕ} (lam : ℝ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    lassoF lam L b x + lassoG b (L x) =
      (((1 / 2 : ℝ) * ‖L x - b‖ ^ 2 + lam * ∑ i : Fin n, |x.ofLp i| : ℝ) : EReal) := by
  rw [lassoF_def, lassoG_def, ← EReal.coe_add, EReal.coe_eq_coe_iff, norm_sub_sq_real,
    ContinuousLinearMap.adjoint_inner_right]
  ring

/-- The subdifferential of `lassoG b` is the identity operator `ofFun id`. -/
theorem subdifferential_lassoG_eq {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (lassoG b) =
      ofFun (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) := by
  funext y; ext w
  rw [mem_ofFun_iff, id_eq]
  have hconv : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2) :=
    (TauCeti.convexOn_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin m)) zero_le_one).add
      (convexOn_const _ convex_univ)
  have hgrad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦
      (1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2) (innerSL ℝ y) y := by
    have hnsq := ((TauCeti.hasLipschitzGrad_half_mul_norm_sq
      (H := EuclideanSpace ℝ (Fin m)) zero_le_one).hasFDerivAt y)
    simpa only [one_smul] using hnsq.add_const ((1 / 2 : ℝ) * ‖b‖ ^ 2)
  have hmem := TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
    (f := fun z : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2)
    (g := id) hconv hgrad (y := w)
  simpa [lassoG_def] using hmem

/-- Fenchel conjugate of `lassoG b`: $g^*(y) = \frac{1}{2}\|y\|^2 - \frac{1}{2}\|b\|^2$. -/
theorem fenchelConjugate_lassoG {m : ℕ} (b y : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) (lassoG b) y =
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖b‖ ^ 2 : ℝ) : EReal) := by
  have hbase := TauCeti.fenchelConjugate_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin m)) one_pos y
  rw [TauCeti.fenchelConjugate_apply] at hbase ⊢
  calc ⨆ x, ((innerₗ _ x y : EReal) - lassoG b x)
      = ⨆ x, (((innerₗ _ x y : EReal) - (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) -
          (((1 / 2 : ℝ) * ‖b‖ ^ 2 : ℝ) : EReal)) := by
        refine iSup_congr fun x ↦ ?_
        rw [lassoG_def, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
        ring
    _ = (⨆ x, ((innerₗ _ x y : EReal) - (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))) -
          (((1 / 2 : ℝ) * ‖b‖ ^ 2 : ℝ) : EReal) := by
        rw [EReal.iSup_sub_coe]
    _ = (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) - (((1 / 2 : ℝ) * ‖b‖ ^ 2 : ℝ) : EReal) := by
        rw [hbase]; simp
    _ = (((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖b‖ ^ 2 : ℝ) : EReal) := by
        rw [← EReal.coe_sub]

/-- Fenchel conjugate of `lassoF lam L b`: indicator of the $\ell^\infty$ box
$C_\lambda := \{w \mid \|(w + L^* b)/\lambda\|_\infty \le 1\}$. -/
theorem fenchelConjugate_lassoF {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (lassoF lam L b) v =
      TauCeti.erealIndicator {u : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, |(u.ofLp i + (L.adjoint b).ofLp i) / lam| ≤ 1} v := by
  rw [TauCeti.fenchelConjugate_apply]
  have hterm (x : EuclideanSpace ℝ (Fin n)) :
      ((innerₗ _ x v : EReal) - lassoF lam L b x) =
        ((∑ i : Fin n, x.ofLp i * (v.ofLp i + (L.adjoint b).ofLp i) -
          lam * ∑ i : Fin n, |x.ofLp i| : ℝ) : EReal) := by
    rw [innerₗ_apply_apply, lassoF_def, PiLp.inner_apply, PiLp.inner_apply, ← EReal.coe_sub,
      EReal.coe_eq_coe_iff]
    simp only [RCLike.inner_apply, conj_trivial, mul_add, Finset.sum_add_distrib]
    have hvx : (∑ i : Fin n, v.ofLp i * x.ofLp i) = ∑ i : Fin n, x.ofLp i * v.ofLp i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hbx : (∑ i : Fin n, (L.adjoint b).ofLp i * x.ofLp i) =
        ∑ i : Fin n, x.ofLp i * (L.adjoint b).ofLp i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hvx, hbx]
    ring
  simp_rw [hterm]
  by_cases hv : ∀ i : Fin n, |(v.ofLp i + (L.adjoint b).ofLp i) / lam| ≤ 1
  · rw [TauCeti.erealIndicator_of_mem hv]
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hbd : ∑ i : Fin n, x.ofLp i * (v.ofLp i + (L.adjoint b).ofLp i) ≤
          lam * ∑ i : Fin n, |x.ofLp i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := (abs_div (v.ofLp i + (L.adjoint b).ofLp i) lam).symm.le.trans (hv i)
        rw [abs_of_pos hlam, div_le_one hlam] at hi
        calc x.ofLp i * (v.ofLp i + (L.adjoint b).ofLp i)
            ≤ |x.ofLp i| * |v.ofLp i + (L.adjoint b).ofLp i| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ |x.ofLp i| * lam := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
          _ = lam * |x.ofLp i| := mul_comm _ _
      linarith
    · exact (le_iSup _ 0).trans_eq' (by simp)
  · rw [TauCeti.erealIndicator_of_notMem hv, eq_top_iff]
    push Not at hv
    obtain ⟨i₀, hi₀⟩ := hv
    have hi₀' : lam < |v.ofLp i₀ + (L.adjoint b).ofLp i₀| := by
      rwa [abs_div, abs_of_pos hlam, one_lt_div hlam] at hi₀
    let d : ℝ := v.ofLp i₀ + (L.adjoint b).ofLp i₀
    let sgn : ℝ := if 0 ≤ d then 1 else -1
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_mul : sgn * d = |d| := by
      dsimp [sgn]; split_ifs with hd
      · simp [abs_of_nonneg hd]
      · simp [abs_of_neg (lt_of_not_ge hd)]
    refine le_of_forall_lt fun a ha ↦ ?_
    induction a with
    | bot =>
      refine lt_of_le_of_lt bot_le (lt_of_lt_of_le (EReal.bot_lt_coe 0) ?_)
      exact (le_iSup _ 0).trans_eq' (by simp)
    | top => exact False.elim (lt_irrefl _ ha)
    | coe t =>
      classical
      let R : ℝ := max 0 ((t + 1) / (|d| - lam))
      have hR_nn : 0 ≤ R := le_max_left 0 _
      let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i = i₀ then R * sgn else 0
      have hsum1 : ∑ i : Fin n, x.ofLp i * (v.ofLp i + (L.adjoint b).ofLp i) = R * |d| := by
        simp only [x, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          mul_assoc, hsgn_mul, d]
      have hsum2 : lam * ∑ i : Fin n, |x.ofLp i| = lam * R := by
        have hfx : ∀ i : Fin n, |if i = i₀ then R * sgn else 0| = if i = i₀ then R else 0 :=
          fun i ↦ by split_ifs <;> simp [abs_mul, hsgn_abs, abs_of_nonneg hR_nn]
        simp [x, hfx]
      have hdiff : t < R * |d| - lam * R := by
        have hpos : 0 < |d| - lam := sub_pos.mpr hi₀'
        have hle : (t + 1) / (|d| - lam) ≤ R := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_right hle hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at hmul
        linarith
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hdiff) ?_
      exact (le_iSup _ x).trans_eq' (by rw [hsum1, hsum2])

/-- Subdifferential characterization of `lassoF`:
$u \in \partial(\mathrm{lassoF}\,\lambda\,L\,b)(x) \iff
\|(u + L^* b)/\lambda\|_\infty \le 1 \land x \in N_C((u + L^* b)/\lambda)$
where $C = [-1, 1]^n$ (`x i ∈ N_{[-1, 1]}((u_i + (L^* b)_i) / \lambda)` for each `i`). -/
theorem subdifferential_lassoF_eq {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x u : EuclideanSpace ℝ (Fin n)) :
    u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (lassoF lam L b) x ↔
      (∀ i : Fin n, |(u.ofLp i + (L.adjoint b).ofLp i) / lam| ≤ 1) ∧
        ∀ i : Fin n, ∀ ξ : ℝ, |ξ| ≤ 1 →
          x.ofLp i * (ξ - (u.ofLp i + (L.adjoint b).ofLp i) / lam) ≤ 0 := by
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | lassoF lam L b p.1 ≤ p.2} := by
    simpa only [lassoF_def] using lassoF_convex_epigraph hlam L b
  have hlsc : LowerSemicontinuous (lassoF lam L b) := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
        lam * ∑ i : Fin n, |z.ofLp i| - ⟪z, L.adjoint b⟫_ℝ) :=
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_abs.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))))).sub
        (continuous_id.inner continuous_const)
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc
    (fun z ↦ EReal.coe_ne_bot _)
  have hflip : (innerₗ (EuclideanSpace ℝ (Fin n))).flip = innerₗ (EuclideanSpace ℝ (Fin n)) := by
    ext a b'; simp [innerₗ_apply_apply]
  rw [← TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ _)
    (by simpa [hflip] using congrFun hbiconj x), hflip]
  have hconj_eq : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (lassoF lam L b) =
      TauCeti.erealIndicator {v : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, |(v.ofLp i + (L.adjoint b).ofLp i) / lam| ≤ 1} := by
    funext v; exact fenchelConjugate_lassoF hlam L b v
  have hbox_eq : TauCeti.erealIndicator {v : EuclideanSpace ℝ (Fin n) |
      ∀ i : Fin n, |(v.ofLp i + (L.adjoint b).ofLp i) / lam| ≤ 1} =
      MonotoneOperator.indicatorEReal {v : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, |(v.ofLp i + (L.adjoint b).ofLp i) / lam| ≤ 1} := by
    funext v; by_cases hv : ∀ i : Fin n, |(v.ofLp i + (L.adjoint b).ofLp i) / lam| ≤ 1 <;>
      simp [hv]
  rw [hconj_eq, hbox_eq, MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone,
    VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hu_mem ↦ ⟨fun h i ξ hξ ↦ ?_, fun h y hy ↦ ?_⟩
  · classical
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦
      if j = i then lam * ξ - (L.adjoint b).ofLp j else u.ofLp j
    have hyC : ∀ j : Fin n, |(y.ofLp j + (L.adjoint b).ofLp j) / lam| ≤ 1 := fun j ↦ by
      dsimp [y]
      split_ifs with hj
      · rw [sub_add_cancel, mul_div_cancel_left₀ _ hlam.ne']; exact hξ
      · exact hu_mem j
    have hinner := h y hyC
    rw [PiLp.inner_apply, Finset.sum_eq_single i] at hinner
    · simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, y,
        ↓reduceIte] at hinner
      have hrew : (lam * ξ - (L.adjoint b).ofLp i - u.ofLp i) * x.ofLp i =
          lam * (x.ofLp i * (ξ - (u.ofLp i + (L.adjoint b).ofLp i) / lam)) := by
        field_simp [hlam.ne']; ring
      rw [hrew] at hinner
      exact nonpos_of_mul_nonpos_right hinner hlam
    · intro j _ hj
      simp [y, hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    have hri := h i ((y.ofLp i + (L.adjoint b).ofLp i) / lam) (by simpa using hy i)
    have hrew : (y.ofLp i - u.ofLp i) * x.ofLp i =
        lam * (x.ofLp i * ((y.ofLp i + (L.adjoint b).ofLp i) / lam -
          (u.ofLp i + (L.adjoint b).ofLp i) / lam)) := by
      field_simp [hlam.ne']; ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos hlam.le hri

/-- Existence of primal and dual minimizers, uniqueness of the dual solution $K = \{k\}$, and
total duality for the unconstrained LASSO problem. -/
theorem lasso_totalDuality {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    TotalDuality (lassoF lam L b) L (lassoG b) ∧
      (primalSol (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
        (TauCeti.subdifferential (innerₗ _) (lassoG b))).Nonempty ∧
      ∃! k : EuclideanSpace ℝ (Fin m),
        k ∈ dualSol (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
          (TauCeti.subdifferential (innerₗ _) (lassoG b)) := by
  let obj : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 / 2 : ℝ) * ‖L x - b‖ ^ 2 + lam * ∑ i : Fin n, |x.ofLp i|
  have hobj_cont : Continuous obj :=
    ((continuous_const.mul (((L.continuous.sub continuous_const).norm).pow 2)).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_abs.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))))
  let R : ℝ := ((1 / 2 : ℝ) * ‖b‖ ^ 2 + 1) / lam
  have hR : 0 ≤ R := by positivity
  have hnorm_sum_le : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ∑ i : Fin n, |x.ofLp i| := fun x ↦ by
    have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin n, |x.ofLp i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖x.ofLp i‖ ^ 2
          = ∑ i : Fin n, |x.ofLp i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp
        _ ≤ (∑ i : Fin n, |x.ofLp i|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ abs_nonneg _)
    nlinarith [norm_nonneg x,
      Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (x.ofLp i))]
  obtain ⟨x₀, -, hx₀_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR) hobj_cont.continuousOn
  have hx₀_global : ∀ x : EuclideanSpace ℝ (Fin n), obj x₀ ≤ obj x := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · exact hx₀_min hx
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 R :=
        Metric.mem_closedBall_self hR
      have hle0 : obj x₀ ≤ obj 0 := hx₀_min h0_mem
      have h0_val : obj 0 = (1 / 2 : ℝ) * ‖b‖ ^ 2 := by simp [obj]
      have hx_gt : obj 0 < obj x := by
        have h1 : (1 / 2 : ℝ) * ‖b‖ ^ 2 + 1 < lam * ‖x‖ := by
          have := (div_lt_iff₀ hlam).mp hx
          nlinarith
        have h2 : lam * ‖x‖ ≤ obj x := by
          have hnn : 0 ≤ (1 / 2 : ℝ) * ‖L x - b‖ ^ 2 := by positivity
          have hl : lam * ‖x‖ ≤ lam * ∑ i : Fin n, |x.ofLp i| :=
            mul_le_mul_of_nonneg_left (hnorm_sum_le x) hlam.le
          dsimp [obj]; linarith
        linarith
      exact hle0.trans hx_gt.le
  have hconvF : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | lassoF lam L b p.1 ≤ p.2} := by
    simpa only [lassoF_def] using lassoF_convex_epigraph hlam L b
  have hconvG : Convex ℝ {q : EuclideanSpace ℝ (Fin m) × ℝ | lassoG b q.1 ≤ q.2} := by
    have hfun : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2) :=
      (TauCeti.convexOn_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin m)) zero_le_one).add
        (convexOn_const _ convex_univ)
    have heq : {q : EuclideanSpace ℝ (Fin m) × ℝ | lassoG b q.1 ≤ q.2} =
        {q | q.1 ∈ Set.univ ∧ (1 / 2 : ℝ) * ‖q.1‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2 ≤ q.2} := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, lassoG_def, EReal.coe_le_coe_iff]
    rw [heq]; exact hfun.convex_epigraph
  have hqual : ∃ x : EuclideanSpace ℝ (Fin n), lassoF lam L b x ≠ ⊤ ∧ lassoG b (L x) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in nhds (L x), lassoG b w ≤ M := by
    refine ⟨0, by rw [lassoF_def]; exact EReal.coe_ne_top _,
      by rw [lassoG_def]; exact EReal.coe_ne_top _,
      (1 / 2 : ℝ) * (‖b‖ + 1) ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (L 0) zero_lt_one] with w hw
    rw [Metric.mem_ball, map_zero, dist_zero_right] at hw
    rw [lassoG_def, EReal.coe_le_coe_iff]
    nlinarith [norm_nonneg w, norm_nonneg b]
  have hμ_bot : (⨅ x : EuclideanSpace ℝ (Fin n), (lassoF lam L b x + lassoG b (L x))) ≠ ⊥ := by
    have hle : ((obj x₀ : ℝ) : EReal) ≤
        ⨅ x : EuclideanSpace ℝ (Fin n), (lassoF lam L b x + lassoG b (L x)) := by
      refine le_iInf fun x ↦ ?_
      rw [lassoObj, EReal.coe_le_coe_iff]
      exact hx₀_global x
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
  obtain ⟨_, ⟨y₀, hy₀f, hy₀g, hgap⟩, -⟩ :=
    TauCeti.fenchel_rockafellar_duality_innerₗ L hconvF hconvG (fun _ ↦ EReal.coe_ne_bot _)
      (fun _ ↦ EReal.coe_ne_bot _) hqual hμ_bot
  have hinf_eq : (⨅ x, (lassoF lam L b x + lassoG b (L x))) = (obj x₀ : EReal) := by
    refine le_antisymm ((iInf_le _ x₀).trans_eq (lassoObj lam L b x₀)) (le_iInf fun x ↦ ?_)
    rw [lassoObj, EReal.coe_le_coe_iff]; exact hx₀_global x
  have hgap' : lassoF lam L b x₀ + lassoG b (L x₀) =
      -TauCeti.fenchelConjugate (innerₗ _) (lassoF lam L b) (L.adjoint y₀) -
        TauCeti.fenchelConjugate (innerₗ _) (lassoG b) (-y₀) := by
    rw [lassoObj, ← hinf_eq]; exact hgap
  have hx₀F_top : lassoF lam L b x₀ ≠ ⊤ := by rw [lassoF_def]; exact EReal.coe_ne_top _
  have hx₀G_top : lassoG b (L x₀) ≠ ⊤ := by rw [lassoG_def]; exact EReal.coe_ne_top _
  have hkt := (TauCeti.kuhn_tucker_fenchel_iff (innerₗ _) (innerₗ _) L.toLinearMap
    L.adjoint.toLinearMap (fun u v ↦ ContinuousLinearMap.adjoint_inner_right L u v)
    (f := lassoF lam L b) (g := lassoG b)
    (fun _ ↦ by rw [lassoF_def]; exact EReal.coe_ne_bot _)
    (fun _ ↦ by rw [lassoG_def]; exact EReal.coe_ne_bot _) x₀ y₀).mp
    ⟨hx₀F_top, hx₀G_top, hy₀f, hy₀g, hgap'⟩
  have hkt1 : -L.adjoint (-y₀) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (lassoF lam L b) x₀ := by
    simpa [map_neg, neg_neg] using hkt.1
  have hkt2 : -y₀ ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m))) (lassoG b) (L x₀) :=
    hkt.2
  have hx₀Z : x₀ ∈ primalSol (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
      (TauCeti.subdifferential (innerₗ _) (lassoG b)) :=
    mem_primalSol_iff.mpr ⟨-y₀, hkt2, hkt1⟩
  have htd := (nonempty_primalSol_iff_totalDuality (lassoF lam L b) L (lassoG b)
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)).mp ⟨x₀, hx₀Z⟩
  refine ⟨htd, ⟨x₀, hx₀Z⟩, ?_⟩
  obtain ⟨k₀, hk₀⟩ := nonempty_traverseK_iff.mpr hx₀Z
  have hk₀K : k₀ ∈ dualSol (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
      (TauCeti.subdifferential (innerₗ _) (lassoG b)) :=
    traverseK_subset_dualSol _ _ _ x₀ hk₀
  refine ⟨k₀, hk₀K, fun k hk ↦ ?_⟩
  obtain ⟨z, hz⟩ := nonempty_traverseZ_iff.mpr hk
  have hzZ := traverseZ_subset_primalSol _ _ _ k hz
  have hz' := mem_traverseZ_iff.mp hz
  have hk0_eq : k = L z := by
    have := hz'.1; rw [subdifferential_lassoG_eq b, mem_ofFun_iff, id_eq] at this; exact this
  have hzk0 : k₀ ∈ traverseK (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
      (TauCeti.subdifferential (innerₗ _) (lassoG b)) z := by
    rwa [traverseK_eq_dualSol (isParamonotone_subdifferential _) (isParamonotone_subdifferential _)
      hzZ]
  have hk₀_eq : k₀ = L z := by
    have := (mem_traverseK_iff.mp hzk0).2
    rw [subdifferential_lassoG_eq b, mem_ofFun_iff, id_eq] at this
    exact this
  exact hk0_eq.trans hk₀_eq.symm

/-- For the unconstrained LASSO problem, the dual solution set $K = \{k\}$ is a singleton. -/
theorem lasso_dualSol_eq_singleton {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    ∃ k : EuclideanSpace ℝ (Fin m),
      dualSol (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
        (TauCeti.subdifferential (innerₗ _) (lassoG b)) = {k} := by
  obtain ⟨_, _, k, hk, huniq⟩ := lasso_totalDuality hlam L b
  exact ⟨k, eq_singleton_iff_unique_mem.mpr ⟨hk, huniq⟩⟩

/-- **LASSO primal solution formula**: for any dual solution $k \in K$,
$Z = L^{-1}(\{k\}) \cap \{x \mid \forall i,\, |u_i| \le 1 \land x_i \in N_{[-1,1]}(u_i)\}$
where $u = \frac{1}{\lambda} L^*(b - k)$. -/
theorem lasso_primalSol_eq {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b k : EuclideanSpace ℝ (Fin m))
    (hk : k ∈ dualSol (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
      (TauCeti.subdifferential (innerₗ _) (lassoG b))) :
    primalSol (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
        (TauCeti.subdifferential (innerₗ _) (lassoG b)) =
      L ⁻¹' {k} ∩ {x : EuclideanSpace ℝ (Fin n) |
        (∀ i : Fin n, |(L.adjoint (b - k)).ofLp i / lam| ≤ 1) ∧
        ∀ i : Fin n, ∀ ξ : ℝ, |ξ| ≤ 1 →
          x.ofLp i * (ξ - (L.adjoint (b - k)).ofLp i / lam) ≤ 0} := by
  rw [primalSol_eq_preimage_inter_of_mem_dualSol
    (isParamonotone_subdifferential _) (isParamonotone_subdifferential _) hk]
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_opInv_iff, subdifferential_lassoG_eq b, mem_ofFun_iff,
    id_eq, mem_singleton_iff, Set.mem_ofPred_eq, subdifferential_lassoF_eq hlam L b]
  refine and_congr eq_comm ?_
  have hcomp : ∀ i : Fin n, (-L.adjoint k).ofLp i + (L.adjoint b).ofLp i =
      (L.adjoint (b - k)).ofLp i := fun i ↦ by
    have hneg : (-L.adjoint k).ofLp i = -(L.adjoint k).ofLp i := rfl
    have hsub : (L.adjoint (b - k)).ofLp i = (L.adjoint b).ofLp i - (L.adjoint k).ofLp i := by
      rw [map_sub]; rfl
    rw [hneg, hsub]; ring
  simp_rw [hcomp]

/-- If $L$ is injective in the LASSO problem, then $Z$ is a singleton. -/
theorem lasso_primalSol_singleton_of_injective {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (hinj : Function.Injective L) :
    ∃ z : EuclideanSpace ℝ (Fin n),
      primalSol (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
        (TauCeti.subdifferential (innerₗ _) (lassoG b)) = {z} := by
  obtain ⟨_, ⟨z, hz⟩, k, hk, _⟩ := lasso_totalDuality hlam L b
  refine ⟨z, eq_singleton_iff_unique_mem.mpr ⟨hz, fun x hx ↦ ?_⟩⟩
  rw [lasso_primalSol_eq hlam L b k hk] at hx hz
  exact hinj (hx.1.trans hz.1.symm)

/-- If every coordinate of $L^*(b - k)$ lies strictly inside $(-\lambda, \lambda)$, then
$Z = \{0\}$. -/
theorem lasso_primalSol_eq_singleton_zero_of_interior {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b k : EuclideanSpace ℝ (Fin m))
    (hk : k ∈ dualSol (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
      (TauCeti.subdifferential (innerₗ _) (lassoG b)))
    (hint : ∀ i : Fin n, |(L.adjoint (b - k)).ofLp i| < lam) :
    primalSol (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
        (TauCeti.subdifferential (innerₗ _) (lassoG b)) = {0} := by
  obtain ⟨_, ⟨z₀, hz₀⟩, _⟩ := lasso_totalDuality hlam L b
  have hzero : ∀ x ∈ primalSol (TauCeti.subdifferential (innerₗ _) (lassoF lam L b)) L
      (TauCeti.subdifferential (innerₗ _) (lassoG b)), x = 0 := fun x hx ↦ by
    rw [lasso_primalSol_eq hlam L b k hk] at hx
    ext i
    set u := (L.adjoint (b - k)).ofLp i / lam
    have hu_lt : |u| < 1 := by
      rw [abs_div, abs_of_pos hlam, div_lt_one hlam]; exact hint i
    have h1 := hx.2.2 i 1 (by norm_num)
    have h2 := hx.2.2 i (-1) (by norm_num)
    have hlt₁ : 0 < 1 - u := sub_pos.mpr ((le_abs_self u).trans_lt hu_lt)
    have hlt₂ : -1 - u < 0 := sub_neg.mpr (by linarith [neg_le_abs u, hu_lt])
    have hle : x.ofLp i ≤ 0 := nonpos_of_mul_nonpos_left h1 hlt₁
    have hge : 0 ≤ x.ofLp i :=
      nonneg_of_mul_nonneg_left (by linarith : 0 ≤ x.ofLp i * -(-1 - u)) (neg_pos.mpr hlt₂)
    exact le_antisymm hle hge
  exact eq_singleton_iff_unique_mem.mpr ⟨hzero z₀ hz₀ ▸ hz₀, hzero⟩

end LassoExample

end Papers.arxiv_2412_11880
