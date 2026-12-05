module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadaf ul Zuhra, Samir M. Perlaza, H.
   Vincent Poor, Mikael Skoglund, "Simultaneous Information and Energy Transmission with Short
   Packets and Finite Constellations", arXiv:2408.07807 (v1), https://arxiv.org/abs/2408.07807.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2408_07807.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Layered PSK Constellations, Circular Decoding Regions, and Packing Bounds

Multi-ring PSK constellations, uniform intra-layer code types, circular product decoding regions,
complex AWGN disk and block integrals, equal-radius minimum decoding radius bounds, and intra-layer
packing bounds (`arXiv:2408.07807v1`).

## Source correspondence

- `achievability.tex`: `\label{EqLayerCircle}`, `\label{EqFamily}`.
- `lemmas_achievability.tex`: `\label{LemmaRadius}`, `\label{Eq138b}`–`\label{Eq95}`,
  `\label{Eq100}`.
- `misc_lemmas_dep.tex`, `construction_fig.tex`: `\label{Eq105}`,
  `\label{Eq159n}`.
- Errata: `LayeredFamilyParams.radial_sep` repairs `\label{EqAmplitudesDifference}`
  (`not_literal_eqAmplitudesDifference`); `layer_symbol_count_le` includes $r_c \le 2 A_c$ and
  `HasDisjointLayerDisks` (`exists_layeredCode_gt_packing_floor`).
-/

public section
noncomputable section
namespace Papers.arxiv_2408_07807

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

/-! ### Multi-Ring Phase-Shift Keying Constellations -/

/-- The $\ell$-th PSK symbol on a ring of amplitude $A$ with $L_c$ phases and offset $\alpha$. -/
def layerSymbol (A : ℝ) (Lc : ℕ) (α : ℝ) (ℓ : Fin Lc) : ℂ :=
  (A : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (ℓ : ℝ) / (Lc : ℝ) + α : ℝ) : ℂ))
lemma layerSymbol_def (A : ℝ) (Lc : ℕ) (α : ℝ) (ℓ : Fin Lc) : layerSymbol A Lc α ℓ =
    (A : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (ℓ : ℝ) / (Lc : ℝ) + α : ℝ) : ℂ)) := by rfl

/-- Every symbol on a PSK ring of nonnegative amplitude $A$ has complex modulus $A$. -/
theorem norm_layerSymbol {A : ℝ} (hA : 0 ≤ A) (Lc : ℕ) (α : ℝ) (ℓ : Fin Lc) :
    ‖layerSymbol A Lc α ℓ‖ = A := by
  rw [layerSymbol, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For positive amplitude $A > 0$, the $L_c$ symbols on a PSK ring are pairwise distinct. -/
theorem layerSymbol_injective {A : ℝ} (hA : 0 < A) {Lc : ℕ} (α : ℝ) :
    Function.Injective (layerSymbol A Lc α) := by
  intro ℓ₁ ℓ₂ hEq
  have hLc : (0 : ℝ) < Lc := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ ℓ₁))
  rcases Complex.exp_eq_exp_iff_exists_int.mp
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hA.ne') hEq) with ⟨k, hk⟩
  have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hreal : ((ℓ₁ : ℝ) - (ℓ₂ : ℝ)) / (Lc : ℝ) - (k : ℝ) = 0 := Complex.ofReal_eq_zero.mp
    (mul_left_cancel₀ h2piI (by push_cast at hk ⊢; linear_combination hk))
  have hdiff : (ℓ₁.1 : ℤ) - (ℓ₂.1 : ℤ) = k * (Lc : ℤ) := by
    exact_mod_cast (div_eq_iff hLc.ne').mp (sub_eq_zero.mp hreal)
  rcases lt_trichotomy k 0 with hklt | rfl | hkgt <;>
    [nlinarith [ℓ₁.isLt, ℓ₂.isLt]; exact Fin.ext (by omega); nlinarith [ℓ₁.isLt, ℓ₂.isLt]]

/-- Finite set $\mathcal{U}(A, L_c, \alpha)$ of the $L_c$ symbols on a single PSK ring. -/
def layerSet (A : ℝ) (Lc : ℕ) (α : ℝ) : Finset ℂ := Finset.univ.image (layerSymbol A Lc α)
lemma layerSet_def (A : ℝ) (Lc : ℕ) (α : ℝ) :
    layerSet A Lc α = Finset.univ.image (layerSymbol A Lc α) := by rfl

/-- Membership of the $\ell$-th ring symbol in `layerSet A Lc α`. -/
@[simp] theorem layerSymbol_mem_layerSet (A : ℝ) (Lc : ℕ) (α : ℝ) (ℓ : Fin Lc) :
    layerSymbol A Lc α ℓ ∈ layerSet A Lc α := Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)

/-- A PSK ring of positive amplitude $A > 0$ contains exactly $L_c$ symbols. -/
theorem card_layerSet {A : ℝ} (hA : 0 < A) (Lc : ℕ) (α : ℝ) : (layerSet A Lc α).card = Lc := by
  rw [layerSet, Finset.card_image_of_injective _ (layerSymbol_injective hA α),
    Finset.card_univ, Fintype.card_fin]

/-- Multi-ring PSK constellation $\mathcal{X} = \bigcup_c \mathcal{U}(A_c, L_c, \alpha_c)$. -/
def multiRingConstellation {C : ℕ} (A : Fin C → ℝ) (L : Fin C → ℕ) (α : Fin C → ℝ) : Finset ℂ :=
  Finset.univ.biUnion fun c ↦ layerSet (A c) (L c) (α c)
lemma multiRingConstellation_def {C : ℕ} (A : Fin C → ℝ) (L : Fin C → ℕ) (α : Fin C → ℝ) :
    multiRingConstellation A L α = Finset.univ.biUnion fun c ↦ layerSet (A c) (L c) (α c) := by rfl

/-- Every symbol `layerSymbol (A c) (L c) (α c) ℓ` belongs to `multiRingConstellation A L α`. -/
@[simp] theorem layerSymbol_mem_multiRingConstellation {C : ℕ} (A : Fin C → ℝ) (L : Fin C → ℕ)
    (α : Fin C → ℝ) (c : Fin C) (ℓ : Fin (L c)) :
    layerSymbol (A c) (L c) (α c) ℓ ∈ multiRingConstellation A L α :=
  Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, layerSymbol_mem_layerSet _ _ _ ℓ⟩

/-- Distinct PSK rings with strictly decreasing positive amplitudes are disjoint. -/
theorem disjoint_layerSet_of_ne {C : ℕ} {A : Fin C → ℝ} (hApos : ∀ c, 0 < A c)
    (hAnti : StrictAnti A) (L : Fin C → ℕ) (α : Fin C → ℝ) {c₁ c₂ : Fin C} (hne : c₁ ≠ c₂) :
    Disjoint (layerSet (A c₁) (L c₁) (α c₁)) (layerSet (A c₂) (L c₂) (α c₂)) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (hAnti.injective ?_)
  rcases Finset.mem_image.mp hx₁ with ⟨ℓ₁, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨ℓ₂, _, hEq⟩
  rw [← norm_layerSymbol (hApos c₁).le _ _ ℓ₁, ← hEq, norm_layerSymbol (hApos c₂).le _ _ ℓ₂]

/-- Injectivity of $(c, \ell) \mapsto x_c^{(\ell)}$ for strictly decreasing positive amplitudes. -/
theorem sigmaLayerSymbol_injective {C : ℕ} {A : Fin C → ℝ} (hApos : ∀ c, 0 < A c)
    (hAnti : StrictAnti A) (L : Fin C → ℕ) (α : Fin C → ℝ) :
    Function.Injective (fun p : Σ c : Fin C, Fin (L c) ↦ layerSymbol (A p.1) (L p.1) (α p.1) p.2) :=
  fun ⟨c₁, ℓ₁⟩ ⟨c₂, ℓ₂⟩ hEq ↦ by
    have hnorm := congrArg norm hEq
    rw [norm_layerSymbol (hApos c₁).le, norm_layerSymbol (hApos c₂).le] at hnorm
    obtain rfl : c₁ = c₂ := hAnti.injective hnorm
    exact Sigma.ext rfl (heq_of_eq (layerSymbol_injective (hApos c₁) (α c₁) hEq))

/-- Cardinality $|\mathcal{X}| = \sum_c L_c$ for strictly decreasing positive ring amplitudes. -/
theorem card_multiRingConstellation {C : ℕ} {A : Fin C → ℝ} (hApos : ∀ c, 0 < A c)
    (hAnti : StrictAnti A) (L : Fin C → ℕ) (α : Fin C → ℝ) :
    (multiRingConstellation A L α).card = ∑ c : Fin C, L c := by
  rw [multiRingConstellation, Finset.card_biUnion
    (fun c₁ _ c₂ _ hne ↦ disjoint_layerSet_of_ne hApos hAnti L α hne)]
  exact Finset.sum_congr rfl fun c _ ↦ card_layerSet (hApos c) (L c) (α c)

/-! ### Circular Decoding Disks and Layered Code Family -/

/-- Closed circular decoding disk $\{y \in \mathbb{C} : \|y - x\|^2 \le r^2\}$ centered at $x$. -/
def symbolDisk (x : ℂ) (r : ℝ) : Set ℂ := {y : ℂ | ‖y - x‖ ^ 2 ≤ r ^ 2}
lemma symbolDisk_def (x : ℂ) (r : ℝ) : symbolDisk x r = {y : ℂ | ‖y - x‖ ^ 2 ≤ r ^ 2} := by rfl

/-- Membership characterization for `symbolDisk x r`. -/
@[simp] theorem mem_symbolDisk_iff {x y : ℂ} {r : ℝ} :
    y ∈ symbolDisk x r ↔ ‖y - x‖ ^ 2 ≤ r ^ 2 := by rfl

/-- Every circular decoding disk `symbolDisk x r` is Borel measurable. -/
theorem measurableSet_symbolDisk (x : ℂ) (r : ℝ) : MeasurableSet (symbolDisk x r) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- For $r \ge 0$, `symbolDisk x r` coincides with `Metric.closedBall x r`. -/
theorem symbolDisk_eq_closedBall {x : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    symbolDisk x r = Metric.closedBall x r := by
  ext y; simp only [mem_symbolDisk_iff, Metric.mem_closedBall, dist_eq_norm]
  exact sq_le_sq.trans (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr])

/-- Parameter tuple of a concentric multi-ring PSK code family. -/
@[ext] structure LayeredFamilyParams (C : ℕ) where
  /-- Ring amplitudes $\boldsymbol{A}$. -/ A : Fin C → ℝ
  /-- Ring symbol counts $\boldsymbol{L}$. -/ L : Fin C → ℕ
  /-- Ring phase offsets $\boldsymbol{\alpha}$. -/ α : Fin C → ℝ
  /-- Empirical ring probabilities $\boldsymbol{p}$. -/ p : Fin C → ℝ
  /-- Ring decoding disk radii $\boldsymbol{r}$. -/ r : Fin C → ℝ
  /-- Positive number of rings. -/ layers_pos : 0 < C
  /-- Positive ring amplitudes. -/ amp_pos : ∀ c : Fin C, 0 < A c
  /-- Strictly decreasing ring amplitudes. -/ amp_strictAnti : StrictAnti A
  /-- Positive symbol count in each ring. -/ layerCard_pos : ∀ c : Fin C, 0 < L c
  /-- Ring phase offsets in $[0, 2\pi]$. -/ phase_mem : ∀ c : Fin C, α c ∈ Set.Icc 0 (2 * Real.pi)
  /-- Positive decoding disk radii. -/ radius_pos : ∀ c : Fin C, 0 < r c
  /-- Adjacent-ring radial separation $r_{c+1} + r_c \le A_c - A_{c+1}$. -/
  radial_sep : ∀ (c₁ c₂ : Fin C), c₁ < c₂ → c₂.1 = c₁.1 + 1 → r c₂ + r c₁ ≤ A c₁ - A c₂
  /-- Nonnegative ring probabilities. -/ prob_nonneg : ∀ c : Fin C, 0 ≤ p c
  /-- Ring probabilities sum to $1$. -/ sum_prob : ∑ c : Fin C, p c = 1

/-- Unreversed $A_{c_2} - A_{c_1} \ge r_{c_2} + r_{c_1}$ cannot hold for $c_1 < c_2$. -/
theorem not_literal_eqAmplitudesDifference {C : ℕ} (P : LayeredFamilyParams C)
    {c₁ c₂ : Fin C} (hlt : c₁ < c₂) : ¬ (P.r c₂ + P.r c₁ ≤ P.A c₂ - P.A c₁) := by
  linarith [P.amp_strictAnti hlt, P.radius_pos c₁, P.radius_pos c₂]

/-- Constellation $\mathcal{X}$ determined by `P : LayeredFamilyParams C`. -/
def LayeredFamilyParams.constellation {C : ℕ} (P : LayeredFamilyParams C) : Finset ℂ :=
  multiRingConstellation P.A P.L P.α
lemma LayeredFamilyParams.constellation_def {C : ℕ} (P : LayeredFamilyParams C) :
    P.constellation = multiRingConstellation P.A P.L P.α := by rfl

/-- Every symbol in `P.constellation` arises from a unique ring-and-phase pair `(c, ℓ)`. -/
theorem LayeredFamilyParams.existsUnique_layerSymbol {C : ℕ} (P : LayeredFamilyParams C)
    {x : ℂ} (hx : x ∈ P.constellation) :
    ∃! p : Σ c : Fin C, Fin (P.L c), layerSymbol (P.A p.1) (P.L p.1) (P.α p.1) p.2 = x := by
  rcases Finset.mem_biUnion.mp hx with ⟨c, _, hxc⟩; rcases Finset.mem_image.mp hxc with ⟨ℓ, _, rfl⟩
  exact ⟨⟨c, ℓ⟩, rfl, fun p hp ↦ sigmaLayerSymbol_injective P.amp_pos P.amp_strictAnti P.L P.α hp⟩

/-- Summation over `P.constellation` decomposes across rings and intra-ring phase indices. -/
theorem LayeredFamilyParams.sum_constellation {C : ℕ} (P : LayeredFamilyParams C)
    {β : Type*} [AddCommMonoid β] (g : ℂ → β) :
    ∑ x ∈ P.constellation, g x =
      ∑ c : Fin C, ∑ ℓ : Fin (P.L c), g (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) := by
  rw [LayeredFamilyParams.constellation, multiRingConstellation, Finset.sum_biUnion
    (fun c₁ _ c₂ _ hne ↦ disjoint_layerSet_of_ne P.amp_pos P.amp_strictAnti P.L P.α hne)]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [layerSet, Finset.sum_image fun ℓ₁ _ ℓ₂ _ h ↦ layerSymbol_injective (P.amp_pos c) (P.α c) h]

/-- Distinct rings satisfy $r_{c_2} + r_{c_1} \le A_{c_1} - A_{c_2}$ whenever $c_1 < c_2$. -/
theorem LayeredFamilyParams.radial_sep_of_lt {C : ℕ} (P : LayeredFamilyParams C)
    {c₁ c₂ : Fin C} (hlt : c₁ < c₂) : P.r c₂ + P.r c₁ ≤ P.A c₁ - P.A c₂ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
  induction k generalizing c₁ with
  | zero => exact P.radial_sep c₁ c₂ hlt (by omega)
  | succ k ih =>
    let cm : Fin C := ⟨c₁.1 + 1, by omega⟩
    linarith [P.radial_sep c₁ cm (Nat.lt_succ_self c₁.1) rfl, P.radius_pos cm,
      ih (show cm < c₂ by change c₁.1 + 1 < c₂.1; omega)
        (by change c₂.1 - (c₁.1 + 1) = k + 1; omega)]

/-- An $(n, M, \mathcal{X})$-code in the layered family defined by `P`. -/
@[ext] structure LayeredCode (n M C : ℕ) (P : LayeredFamilyParams C) where
  /-- Underlying $(n, M, \mathcal{X})$-code. -/ toNMXCode : NMXCode n M P.constellation
  /-- Every symbol in ring $c$ has average code frequency $p_c / L_c$. -/
  layer_type_uniform : ∀ (c : Fin C) (ℓ : Fin (P.L c)),
    codeType toNMXCode (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) = P.p c / (P.L c : ℝ)
  /-- Each decoding region is the Cartesian product of the circular coordinate symbol disks. -/
  decodingRegion_eq_pi : ∀ i : Fin M,
    ∃ (cOf : Fin n → Fin C) (ℓOf : ∀ m : Fin n, Fin (P.L (cOf m))),
      (∀ m : Fin n, toNMXCode.codeword i m =
        layerSymbol (P.A (cOf m)) (P.L (cOf m)) (P.α (cOf m)) (ℓOf m)) ∧
      toNMXCode.decodingRegion i =
        Set.univ.pi fun m : Fin n ↦ symbolDisk (toNMXCode.codeword i m) (P.r (cOf m))

/-- Summing the average code type over all symbols in ring $c$ recovers $p_c$. -/
theorem sum_codeType_layer_eq_prob {n M C : ℕ} {P : LayeredFamilyParams C}
    (LCode : LayeredCode n M C P) (c : Fin C) :
    ∑ ℓ, codeType LCode.toNMXCode (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) = P.p c := by
  simp_rw [LCode.layer_type_uniform]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (P.layerCard_pos c).ne')]

/-- Constant-composition layered codes use every ring-$c$ symbol with frequency $p_c / L_c$. -/
theorem codewordType_eq_of_isConstantComposition {n M C : ℕ} {P : LayeredFamilyParams C}
    (LCode : LayeredCode n M C P) (hcc : IsConstantComposition LCode.toNMXCode)
    (i : Fin M) (c : Fin C) (ℓ : Fin (P.L c)) :
    codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ) =
      P.p c / (P.L c : ℝ) :=
  ((isConstantComposition_iff _).mp hcc i _
    (layerSymbol_mem_multiRingConstellation P.A P.L P.α c ℓ)).trans (LCode.layer_type_uniform c ℓ)

/-- Pairwise disjointness of closed circular decoding disks within each ring $c$. -/
def HasDisjointLayerDisks {C : ℕ} (P : LayeredFamilyParams C) : Prop :=
  ∀ c : Fin C, Pairwise fun (ℓ₁ ℓ₂ : Fin (P.L c)) ↦
    Disjoint (symbolDisk (layerSymbol (P.A c) (P.L c) (P.α c) ℓ₁) (P.r c))
      (symbolDisk (layerSymbol (P.A c) (P.L c) (P.α c) ℓ₂) (P.r c))

/-- Unfolding characterization of `HasDisjointLayerDisks`. -/
@[simp] theorem hasDisjointLayerDisks_iff {C : ℕ} (P : LayeredFamilyParams C) :
    HasDisjointLayerDisks P ↔ ∀ c : Fin C, Pairwise fun (ℓ₁ ℓ₂ : Fin (P.L c)) ↦
      Disjoint (symbolDisk (layerSymbol (P.A c) (P.L c) (P.α c) ℓ₁) (P.r c))
        (symbolDisk (layerSymbol (P.A c) (P.L c) (P.α c) ℓ₂) (P.r c)) := by rfl

/-- Disjointness of `symbolDisk x r` and `symbolDisk y r` ($r \ge 0$) iff $2 r < \|x - y\|$. -/
theorem disjoint_symbolDisk_iff {x y : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    Disjoint (symbolDisk x r) (symbolDisk y r) ↔ 2 * r < ‖x - y‖ := by
  rw [symbolDisk_eq_closedBall hr, symbolDisk_eq_closedBall hr, Set.disjoint_left]
  refine ⟨fun hDisj ↦ ?_, fun hlt z hzx hzy ↦ ?_⟩
  · by_contra hle; push Not at hle
    have hmx : dist ((x + y) / 2) x ≤ r := by
      rw [dist_eq_norm, show (x + y) / 2 - x = (y - x) / 2 by ring,
        norm_div, Complex.norm_ofNat, norm_sub_rev]; linarith
    have hmy : dist ((x + y) / 2) y ≤ r := by
      rw [dist_eq_norm, show (x + y) / 2 - y = (x - y) / 2 by ring,
        norm_div, Complex.norm_ofNat]; linarith
    exact hDisj (Metric.mem_closedBall.mpr hmx) (Metric.mem_closedBall.mpr hmy)
  · rw [Metric.mem_closedBall] at hzx hzy
    linarith [dist_triangle x z y, dist_comm x z, dist_eq_norm x y]

private lemma disjoint_symbolDisk_sigma {C : ℕ} {P : LayeredFamilyParams C}
    (hDisj : HasDisjointLayerDisks P)
    (hAdj : ∀ c₁ c₂ : Fin C, c₁ < c₂ → c₂.1 = c₁.1 + 1 → P.r c₂ + P.r c₁ < P.A c₁ - P.A c₂)
    {p q : Σ c : Fin C, Fin (P.L c)} (hne : p ≠ q) :
    Disjoint (symbolDisk (layerSymbol (P.A p.1) (P.L p.1) (P.α p.1) p.2) (P.r p.1))
      (symbolDisk (layerSymbol (P.A q.1) (P.L q.1) (P.α q.1) q.2) (P.r q.1)) := by
  have hinter {c₁ c₂ : Fin C} (hlt : c₁ < c₂) (ℓ₁ : Fin (P.L c₁)) (ℓ₂ : Fin (P.L c₂)) :
      Disjoint (symbolDisk (layerSymbol (P.A c₁) (P.L c₁) (P.α c₁) ℓ₁) (P.r c₁))
        (symbolDisk (layerSymbol (P.A c₂) (P.L c₂) (P.α c₂) ℓ₂) (P.r c₂)) := by
    have hsep : P.r c₂ + P.r c₁ < P.A c₁ - P.A c₂ := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hadj | hnonadj
      · exact hAdj c₁ c₂ hlt hadj.symm
      · let cm : Fin C := ⟨c₁.1 + 1, by omega⟩
        linarith [P.radial_sep c₁ cm (Nat.lt_succ_self c₁.1) rfl,
          P.radial_sep_of_lt (show cm < c₂ by change c₁.1 + 1 < c₂.1; omega), P.radius_pos cm]
    rw [symbolDisk_eq_closedBall (P.radius_pos c₁).le,
      symbolDisk_eq_closedBall (P.radius_pos c₂).le, Set.disjoint_left]
    intro z hz₁ hz₂; rw [Metric.mem_closedBall] at hz₁ hz₂
    set x₁ := layerSymbol (P.A c₁) (P.L c₁) (P.α c₁) ℓ₁
    set x₂ := layerSymbol (P.A c₂) (P.L c₂) (P.α c₂) ℓ₂
    linarith [dist_triangle4 x₁ z x₂ 0, dist_zero_right x₁, dist_zero_right x₂, dist_comm x₁ z,
      norm_layerSymbol (P.amp_pos c₁).le (P.L c₁) (P.α c₁) ℓ₁,
      norm_layerSymbol (P.amp_pos c₂).le (P.L c₂) (P.α c₂) ℓ₂]
  rcases p with ⟨c₁, ℓ₁⟩; rcases q with ⟨c₂, ℓ₂⟩
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · exact hinter hlt ℓ₁ ℓ₂
  · exact hDisj c₁ fun hℓ ↦ hne (congrArg (Sigma.mk c₁) hℓ)
  · exact (hinter hgt ℓ₂ ℓ₁).symm

/-- Constructor assembling a `LayeredCode` from ring-indexed codeword coordinates under disjoint
intra-ring symbol disks, strict adjacent-ring separation, and uniform intra-ring code types. -/
def mkLayeredCode {n M C : ℕ} (P : LayeredFamilyParams C)
    (cOf : Fin M → Fin n → Fin C) (ℓOf : ∀ (i : Fin M) (m : Fin n), Fin (P.L (cOf i m)))
    (hinj : Function.Injective fun i m ↦
      layerSymbol (P.A (cOf i m)) (P.L (cOf i m)) (P.α (cOf i m)) (ℓOf i m))
    (hDisj : HasDisjointLayerDisks P)
    (hAdj : ∀ c₁ c₂ : Fin C, c₁ < c₂ → c₂.1 = c₁.1 + 1 → P.r c₂ + P.r c₁ < P.A c₁ - P.A c₂)
    (hType : ∀ (c : Fin C) (ℓ : Fin (P.L c)),
      (∑ i : Fin M, ((Finset.univ.filter fun m : Fin n ↦
        layerSymbol (P.A (cOf i m)) (P.L (cOf i m)) (P.α (cOf i m)) (ℓOf i m) =
          layerSymbol (P.A c) (P.L c) (P.α c) ℓ).card : ℝ) / (n : ℝ)) / (M : ℝ) =
        P.p c / (P.L c : ℝ)) : LayeredCode n M C P where
  toNMXCode :=
    { codeword := fun i m ↦ layerSymbol (P.A (cOf i m)) (P.L (cOf i m)) (P.α (cOf i m)) (ℓOf i m)
      codeword_mem := fun i m ↦ layerSymbol_mem_multiRingConstellation P.A P.L P.α _ (ℓOf i m)
      codeword_injective := hinj
      decodingRegion := fun i ↦ Set.univ.pi fun m ↦ symbolDisk
        (layerSymbol (P.A (cOf i m)) (P.L (cOf i m)) (P.α (cOf i m)) (ℓOf i m)) (P.r (cOf i m))
      measurableSet_decodingRegion := fun _ ↦
        MeasurableSet.univ_pi fun _ ↦ measurableSet_symbolDisk _ _
      disjoint_decodingRegion := fun i j hij ↦ by
        obtain ⟨m, hm⟩ := Function.ne_iff.mp (hinj.ne hij)
        have hne : (⟨cOf i m, ℓOf i m⟩ : Σ c, Fin (P.L c)) ≠ ⟨cOf j m, ℓOf j m⟩ := fun h ↦
          hm (congrArg (fun p : Σ c, Fin (P.L c) ↦ layerSymbol (P.A p.1) (P.L p.1) (P.α p.1) p.2) h)
        exact Set.disjoint_left.mpr fun y hyi hyj ↦ Set.disjoint_left.mp
          (disjoint_symbolDisk_sigma hDisj hAdj hne)
          (hyi m (Set.mem_univ m)) (hyj m (Set.mem_univ m)) }
  layer_type_uniform := fun c ℓ ↦ by
    simp only [codeType_def, codewordType_def, codewordSymbolCount_def]; exact hType c ℓ
  decodingRegion_eq_pi := fun i ↦ ⟨cOf i, ℓOf i, fun _ ↦ rfl, rfl⟩

/-! ### Complex AWGN Disk Integral, Product Fubini Formula, and Layered Code DEP -/

/-- Probability $1 - \exp(-r^2 / \sigma^2)$ of `symbolDisk x r` under `awgnSymbolPDF`. -/
theorem integral_symbolDisk_awgnSymbolPDF {σ : ℝ} (hσ : 0 < σ) (x : ℂ) (r : ℝ) :
    ∫ y in symbolDisk x r, awgnSymbolPDF σ x y = 1 - Real.exp (-r ^ 2 / σ ^ 2) := by
  let ν₁ : Fin 1 → ℂ := fun _ ↦ x; let e : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℂ
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding (awgnSymbolPDF σ x) (symbolDisk x r)]
  simp_rw [show ∀ z : Fin 1 → ℂ, awgnSymbolPDF σ x (e z) = awgnBlockPDF σ ν₁ z from
    fun z ↦ by simp [awgnBlockPDF_def, ν₁, e]]
  let sqNorm : (Fin 1 → ℂ) → ℝ := fun z ↦ ‖z 0 - ν₁ 0‖ ^ 2
  have hlaw : (awgnChannelMeasure σ ν₁).map sqNorm = expMeasure (1 / σ ^ 2) := by
    rw [awgnChannelMeasure_def,
      TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
        ν₁ (posSemidef_awgnCovMatrix 1 σ) 0]
    simp_rw [show (awgnCovMatrix 1 σ 0 0).re = σ ^ 2 by
      simp [awgnCovMatrix_def, -Complex.ofReal_pow]]
    exact TauCeti.Probability.expMeasure_map_const_mul (sq_pos_of_pos hσ)
  have hrate : 0 < 1 / σ ^ 2 := div_pos one_pos (sq_pos_of_pos hσ)
  have : IsProbabilityMeasure (expMeasure (1 / σ ^ 2)) := isProbabilityMeasure_expMeasure hrate
  rw [← awgnChannelMeasure_real_apply hσ ν₁, show e ⁻¹' symbolDisk x r = sqNorm ⁻¹' Set.Iic (r ^ 2)
      by ext z; simp [symbolDisk, sqNorm, ν₁, e], Measure.real,
    ← Measure.map_apply (by fun_prop) measurableSet_Iic, ← Measure.real, hlaw,
    ← cdf_eq_real, cdf_expMeasure_eq hrate, ite_eq_left (sq_nonneg r)]; congr 2; ring

/-- Product factorization of `awgnBlockPDF` set integrals over `Set.univ.pi s`. -/
theorem setIntegral_pi_awgnBlockPDF {n : ℕ} (σ : ℝ) (ν : Fin n → ℂ) (s : Fin n → Set ℂ) :
    ∫ y in Set.univ.pi s, awgnBlockPDF σ ν y =
      ∏ m : Fin n, ∫ z in s m, awgnSymbolPDF σ (ν m) z := by
  induction n with
  | zero =>
    rw [show Set.univ.pi s = (Set.univ : Set (Fin 0 → ℂ)) by ext; simp,
      show awgnBlockPDF σ ν = fun _ ↦ (1 : ℝ) by ext; simp [awgnBlockPDF_def],
      Finset.univ_eq_empty, Finset.prod_empty, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    let s' : Fin n → Set ℂ := fun m ↦ s m.succ; let ν' : Fin n → ℂ := fun m ↦ ν m.succ
    rw [show Set.univ.pi s = e ⁻¹' (s 0 ×ˢ Set.univ.pi s') by
      ext y; simp [e, s', Fin.forall_fin_succ, Fin.tail]]
    simp_rw [show ∀ y : Fin (n + 1) → ℂ, awgnBlockPDF σ ν y =
      awgnSymbolPDF σ (ν 0) (e y).1 * awgnBlockPDF σ ν' (e y).2 from
      fun y ↦ by rw [awgnBlockPDF_def, Fin.prod_univ_succ, ← awgnBlockPDF_def]; rfl]
    rw [(volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).setIntegral_preimage_emb
        e.measurableEmbedding (fun p ↦ awgnSymbolPDF σ (ν 0) p.1 * awgnBlockPDF σ ν' p.2),
      Measure.volume_eq_prod, setIntegral_prod_mul, ih ν' s', Fin.prod_univ_succ]

/-- Closed-form average DEP $\gamma(\mathscr{C})$ of a layered code ($n, M > 0$, $\sigma > 0$). -/
theorem layeredCode_avgDEP_eq {n M C : ℕ} {P : LayeredFamilyParams C} (hn : 0 < n) (hM : 0 < M)
    {σ : ℝ} (hσ : 0 < σ) (LCode : LayeredCode n M C P) :
    avgDEP σ LCode.toNMXCode =
      1 - (∑ i : Fin M, ∏ c : Fin C, (1 - Real.exp (-(P.r c) ^ 2 / σ ^ 2)) ^
        ((n : ℝ) * ∑ ℓ : Fin (P.L c),
          codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ))) / (M : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hinj := sigmaLayerSymbol_injective P.amp_pos P.amp_strictAnti P.L P.α
  have hmsg : ∀ i : Fin M, messageDEP σ LCode.toNMXCode i =
      1 - ∏ c : Fin C, (1 - Real.exp (-(P.r c) ^ 2 / σ ^ 2)) ^
        ((n : ℝ) * ∑ ℓ : Fin (P.L c),
          codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ)) := fun i ↦ by
    obtain ⟨cOf, ℓOf, hcw, hreg⟩ := LCode.decodingRegion_eq_pi i
    rw [messageDEP_def, hreg, setIntegral_pi_awgnBlockPDF]; congr 1
    simp_rw [integral_symbolDisk_awgnSymbolPDF hσ]
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := cOf)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hconst : (∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ cOf m = c),
          (1 - Real.exp (-(P.r (cOf m)) ^ 2 / σ ^ 2))) =
        (1 - Real.exp (-(P.r c) ^ 2 / σ ^ 2)) ^
          (Finset.univ.filter fun m : Fin n ↦ cOf m = c).card :=
      (Finset.prod_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]).trans
        (Finset.prod_const _)
    have hpart : (Finset.univ.filter fun m : Fin n ↦ cOf m = c) =
        Finset.univ.biUnion fun ℓ : Fin (P.L c) ↦ Finset.univ.filter fun m : Fin n ↦
          LCode.toNMXCode.codeword i m = layerSymbol (P.A c) (P.L c) (P.α c) ℓ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨by rintro rfl; exact ⟨ℓOf m, hcw m⟩, fun ⟨ℓ, hm⟩ ↦
        congrArg Sigma.fst (@hinj ⟨cOf m, ℓOf m⟩ ⟨c, ℓ⟩ ((hcw m).symm.trans hm))⟩
    rw [hconst, hpart, Finset.card_biUnion]
    · simp_rw [← codewordSymbolCount_def, Finset.mul_sum, mul_codewordType_eq_count hn,
        ← Nat.cast_sum, Real.rpow_natCast]
    · intro ℓ₁ _ ℓ₂ _ hne; refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      exact layerSymbol_injective (P.amp_pos c) (P.α c) (hm₁.symm.trans hm₂)
  rw [avgDEP_def]; simp_rw [hmsg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, div_self hM_ne]

/-- Explicit DEP lower bound on $\epsilon$ for layered codes ($n, M > 0$, $\sigma > 0$). -/
theorem layeredCode_dep_bound {n M C : ℕ} {P : LayeredFamilyParams C} (hn : 0 < n) (hM : 0 < M)
    {σ k₁ k₂ ε B δ : ℝ} (hσ : 0 < σ) (LCode : LayeredCode n M C P)
    (hNMED : IsNMEDCode σ k₁ k₂ LCode.toNMXCode ε B δ) :
    1 - (∑ i : Fin M, ∏ c : Fin C, (1 - Real.exp (-(P.r c) ^ 2 / σ ^ 2)) ^
      ((n : ℝ) * ∑ ℓ : Fin (P.L c),
        codewordType LCode.toNMXCode i (layerSymbol (P.A c) (P.L c) (P.α c) ℓ))) / (M : ℝ) ≤ ε :=
  (layeredCode_avgDEP_eq hn hM hσ LCode) ▸ ((isNMEDCode_iff _ _ _ _ _ _ _).mp hNMED).1

/-! ### Equal-Radius Decoding Error Probability and Minimum Radius Bound -/

/-- Equal-radius average DEP $1 - (1 - \exp(-r_0^2 / \sigma^2))^n$ when $\forall c, r_c = r_0$. -/
theorem layeredCode_avgDEP_eq_of_const_radius {n M C : ℕ} {P : LayeredFamilyParams C}
    (LCode : LayeredCode n M C P) {r₀ σ : ℝ} (hn : 0 < n) (hM : 0 < M) (hσ : 0 < σ)
    (hr : ∀ c : Fin C, P.r c = r₀) :
    avgDEP σ LCode.toNMXCode = 1 - (1 - Real.exp (-r₀ ^ 2 / σ ^ 2)) ^ n := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [layeredCode_avgDEP_eq hn hM hσ LCode]
  simp_rw [hr, Finset.mul_sum, mul_codewordType_eq_count hn, ← Nat.cast_sum, Real.rpow_natCast,
    Finset.prod_pow_eq_pow_sum, ← P.sum_constellation, sum_codewordSymbolCount, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hM_ne]

/-- Strict positivity of `avgDEP` for nonempty equal-radius layered codes ($n > 0$). -/
theorem layeredCode_avgDEP_pos_of_const_radius {n M C : ℕ} {P : LayeredFamilyParams C}
    (LCode : LayeredCode n M C P) {r₀ σ : ℝ} (hn : 0 < n) (hM : 0 < M) (hσ : 0 < σ)
    (hr : ∀ c : Fin C, P.r c = r₀) : 0 < avgDEP σ LCode.toNMXCode := by
  have hr₀ : 0 < r₀ := hr ⟨0, P.layers_pos⟩ ▸ P.radius_pos ⟨0, P.layers_pos⟩
  have hexp_lt : Real.exp (-r₀ ^ 2 / σ ^ 2) < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hr₀)) (sq_pos_of_pos hσ))
  rw [layeredCode_avgDEP_eq_of_const_radius LCode hn hM hσ hr]
  exact sub_pos.mpr
    (pow_lt_one₀ (sub_nonneg.mpr hexp_lt.le) (sub_lt_self 1 (Real.exp_pos _)) hn.ne')

/-- Common-radius bound $r_0 \ge \sqrt{\sigma^2 \log(1 / (1 - (1 - \epsilon)^{1 / n}))}$. -/
theorem corollary_radius_lower {n M C : ℕ} {P : LayeredFamilyParams C}
    (LCode : LayeredCode n M C P) {r₀ σ k₁ k₂ ε B δ : ℝ}
    (hn : 0 < n) (hM : 0 < M) (hσ : 0 < σ) (hr : ∀ c : Fin C, P.r c = r₀)
    (hε1 : ε ≤ 1) (hNMED : IsNMEDCode σ k₁ k₂ LCode.toNMXCode ε B δ) :
    Real.sqrt (σ ^ 2 * Real.log (1 / (1 - (1 - ε) ^ (1 / (n : ℝ))))) ≤ r₀ := by
  have hr₀ : 0 < r₀ := hr ⟨0, P.layers_pos⟩ ▸ P.radius_pos ⟨0, P.layers_pos⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases hε1.lt_or_eq with hε_lt | rfl
  · have hdep := ((isNMEDCode_iff _ _ _ _ _ _ _).mp hNMED).1
    rw [layeredCode_avgDEP_eq_of_const_radius LCode hn hM hσ hr] at hdep
    set b := 1 - Real.exp (-r₀ ^ 2 / σ ^ 2)
    have hb_pos : 0 < b := sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hr₀)) (sq_pos_of_pos hσ)))
    have hrpow : (1 - ε) ^ (1 / (n : ℝ)) ≤ b :=
      (Real.rpow_le_rpow (sub_pos.mpr hε_lt).le
        (show 1 - ε ≤ b ^ (n : ℝ) by rw [Real.rpow_natCast]; linarith) (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hb_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one])
    have hexp_le : Real.exp (-r₀ ^ 2 / σ ^ 2) ≤ 1 - (1 - ε) ^ (1 / (n : ℝ)) := by linarith
    have hlog_le : Real.log (1 / (1 - (1 - ε) ^ (1 / (n : ℝ)))) ≤ r₀ ^ 2 / σ ^ 2 :=
      (Real.log_le_log (one_div_pos.mpr ((Real.exp_pos _).trans_le hexp_le))
        ((one_div_le_one_div_of_le (Real.exp_pos _) hexp_le).trans_eq
          (by rw [one_div, ← Real.exp_neg, neg_div, neg_neg]))).trans_eq (Real.log_exp _)
    exact (Real.sqrt_le_sqrt ((le_div_iff₀' (sq_pos_of_pos hσ)).mp hlog_le)).trans_eq
      (Real.sqrt_sq hr₀.le)
  · rw [sub_self, Real.zero_rpow (one_div_ne_zero hn_pos.ne'), sub_zero, div_one, Real.log_one,
      mul_zero, Real.sqrt_zero]; exact hr₀.le

/-! ### Subtended Angle Geometry and Intra-Layer Symbol Packing Bound -/

/-- Central angle $\beta = 4 \arcsin(r / (2 A))$ subtended at the origin by a ring-centered disk. -/
def subtendedAngle (A r : ℝ) : ℝ := 4 * Real.arcsin (r / (2 * A))
lemma subtendedAngle_def (A r : ℝ) : subtendedAngle A r = 4 * Real.arcsin (r / (2 * A)) := by rfl

/-- Geometric chord relation $2 A \sin(\beta / 4) = r$ for $0 \le r \le 2 A$ and $A > 0$. -/
theorem two_mul_sin_subtendedAngle_div_four {A r : ℝ} (hA : 0 < A) (hr₀ : 0 ≤ r) (hr : r ≤ 2 * A) :
    2 * A * Real.sin (subtendedAngle A r / 4) = r := by
  have h2A : (0 : ℝ) < 2 * A := by positivity
  rw [show subtendedAngle A r / 4 = Real.arcsin (r / (2 * A)) by rw [subtendedAngle]; ring,
    Real.sin_arcsin (by linarith [div_nonneg hr₀ h2A.le]) ((div_le_one h2A).mpr hr),
    mul_div_cancel₀ _ h2A.ne']

/-- Adjacent-symbol chord length $2 A \sin(\pi / L_c)$ on a PSK ring ($L_c \ge 2$, $A > 0$). -/
theorem chord_layerSymbol_adjacent {A : ℝ} (hA : 0 < A) {Lc : ℕ} (hLc : 2 ≤ Lc) (α : ℝ) :
    ‖layerSymbol A Lc α ⟨1, by omega⟩ - layerSymbol A Lc α ⟨0, by omega⟩‖ =
      2 * A * Real.sin (Real.pi / (Lc : ℝ)) := by
  set φ : ℝ := Real.pi / (Lc : ℝ); set ψ : ℝ := φ + α
  have hLc_ge : (2 : ℝ) ≤ Lc := by exact_mod_cast hLc
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
    (by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])
  have h₁ : Complex.I * ((2 * Real.pi * ((⟨1, by omega⟩ : Fin Lc) : ℝ) / (Lc : ℝ) + α : ℝ) : ℂ) =
      (ψ : ℂ) * Complex.I + (φ : ℂ) * Complex.I := by push_cast [ψ, φ]; ring
  have h₀ : Complex.I * ((2 * Real.pi * ((⟨0, by omega⟩ : Fin Lc) : ℝ) / (Lc : ℝ) + α : ℝ) : ℂ) =
      (ψ : ℂ) * Complex.I + ((-φ : ℝ) : ℂ) * Complex.I := by push_cast [ψ, φ]; ring
  have heuler : Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) =
      2 * (Real.sin φ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_sin]; ring
  rw [show layerSymbol A Lc α ⟨1, by omega⟩ - layerSymbol A Lc α ⟨0, by omega⟩ =
      (A : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) * (2 * (Real.sin φ : ℂ) * Complex.I) by
      rw [layerSymbol, layerSymbol, h₁, h₀, Complex.exp_add, Complex.exp_add, ← mul_sub,
        ← mul_assoc, ← mul_sub, heuler]; ring,
    norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hsin_pos.le, Complex.norm_I]; ring

/-- Intra-layer packing bound $L_c \le \lfloor \pi / (2 \arcsin(r_c / (2 A_c))) \rfloor$. -/
theorem layer_symbol_count_le {C : ℕ} {P : LayeredFamilyParams C}
    (hDisj : HasDisjointLayerDisks P) (c : Fin C) (hr : P.r c ≤ 2 * P.A c) :
    P.L c ≤ ⌊Real.pi / (2 * Real.arcsin (P.r c / (2 * P.A c)))⌋₊ := by
  have hA : 0 < P.A c := P.amp_pos c; have h2A : 0 < 2 * P.A c := by positivity
  set x : ℝ := P.r c / (2 * P.A c); have hx_pos : 0 < x := div_pos (P.radius_pos c) h2A
  have harcsin_pos : 0 < Real.arcsin x := Real.arcsin_pos.mpr hx_pos
  apply Nat.le_floor
  rcases Nat.eq_or_lt_of_le (P.layerCard_pos c) with hL1 | hL2
  · rw [← hL1, Nat.cast_one, one_le_div (by positivity)]
    linarith [Real.arcsin_one ▸ Real.monotone_arcsin ((div_le_one h2A).mpr hr)]
  · have hsep := (chord_layerSymbol_adjacent hA hL2 (P.α c)) ▸
      (disjoint_symbolDisk_iff (P.radius_pos c).le).mp
        (hDisj c (ne_of_apply_ne Fin.val one_ne_zero))
    set θ : ℝ := Real.pi / (2 * (P.L c : ℝ))
    have hLc_real : (2 : ℝ) ≤ P.L c := by exact_mod_cast hL2
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by linarith)
    have hθ_le : θ ≤ Real.pi / 4 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hcos_lt : Real.cos θ < 1 :=
      Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hθ_pos
    have hx_le_prod : x ≤ Real.sin θ * Real.cos θ := by
      rw [show Real.pi / (P.L c : ℝ) = 2 * θ by dsimp [θ]; ring, Real.sin_two_mul] at hsep
      have hdiv := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * P.A c)).mpr hsep.le
      linarith [show 2 * P.r c / (4 * P.A c) = x by dsimp [x]; ring,
        show 2 * P.A c * (2 * Real.sin θ * Real.cos θ) / (4 * P.A c) = Real.sin θ * Real.cos θ by
          field_simp [hA.ne']; ring]
    have harcsin_lt : Real.arcsin x < θ :=
      (Real.arcsin_lt_arcsin (by linarith)
        (hx_le_prod.trans_lt (mul_lt_of_lt_one_right hsin_pos hcos_lt))
        (Real.sin_le_one θ)).trans_eq
        (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
    have hθ_mul : θ * (2 * (P.L c : ℝ)) = Real.pi := div_mul_cancel₀ Real.pi (by positivity)
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)

/-! ### Non-Degenerate Inhabitation and Intra-Layer Disk-Overlap Counterexample -/

/-- Non-degenerate two-ring (`C = 2`, `L_c = 2`, `n = M = 2`) witness for `LayeredCode`. -/
theorem exists_twoRing_layeredCode :
    ∃ P : LayeredFamilyParams 2, HasDisjointLayerDisks P ∧ Nonempty (LayeredCode 2 2 2 P) := by
  let P : LayeredFamilyParams 2 :=
    { A := ![4, 1], L := fun _ ↦ 2, α := fun _ ↦ 0, p := fun _ ↦ 1 / 2, r := ![1, 1 / 2]
      layers_pos := by decide, amp_pos := fun c ↦ by fin_cases c <;> norm_num
      amp_strictAnti := fun c₁ c₂ hlt ↦ by fin_cases c₁ <;> fin_cases c₂ <;> simp_all
      layerCard_pos := fun _ ↦ by decide, phase_mem := fun _ ↦ ⟨le_rfl, by positivity⟩
      radius_pos := fun c ↦ by fin_cases c <;> norm_num, prob_nonneg := fun _ ↦ by norm_num
      radial_sep := fun c₁ c₂ hlt _ ↦ by fin_cases c₁ <;> fin_cases c₂ <;> simp_all; norm_num
      sum_prob := by norm_num [Fin.sum_univ_two] }
  have hDisj : HasDisjointLayerDisks P := by
    intro c ℓ₁ ℓ₂ hne; rw [disjoint_symbolDisk_iff (P.radius_pos c).le]
    have hch := chord_layerSymbol_adjacent (P.amp_pos c) (le_rfl : 2 ≤ 2) 0
    simp only [Nat.cast_ofNat, Real.sin_pi_div_two, mul_one] at hch
    have hrA : 2 * P.r c < 2 * P.A c := by fin_cases c <;> norm_num [P]
    fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> first | exact absurd rfl hne |
      (dsimp [P] at hch ⊢; rw [norm_sub_rev, hch]; exact hrA) | (dsimp [P] at hch ⊢; rwa [hch])
  have hsig := sigmaLayerSymbol_injective P.amp_pos P.amp_strictAnti P.L P.α
  have hinj : Function.Injective fun (i m : Fin 2) ↦ layerSymbol (P.A m) 2 0 i :=
    fun _ _ hEq ↦ layerSymbol_injective (P.amp_pos 0) 0 (congrFun hEq 0)
  have hType : ∀ c ℓ : Fin 2,
      (∑ i : Fin 2, ((Finset.univ.filter fun m : Fin 2 ↦
        layerSymbol (P.A m) 2 0 i = layerSymbol (P.A c) 2 0 ℓ).card : ℝ) / 2) / 2 =
        P.p c / (2 : ℝ) := fun c ℓ ↦ by
    have hrew : ∀ i m : Fin 2, (layerSymbol (P.A m) 2 0 i = layerSymbol (P.A c) 2 0 ℓ) ↔
        (m = c ∧ i = ℓ) := fun i m ↦
      (hsig.eq_iff (a := (⟨m, i⟩ : Σ c, Fin (P.L c))) (b := ⟨c, ℓ⟩)).trans (by simp)
    have hcnt : (∑ i : Fin 2, (Finset.univ.filter fun m : Fin 2 ↦ m = c ∧ i = ℓ).card) = 1 := by
      fin_cases c <;> fin_cases ℓ <;> decide
    simp_rw [hrew, ← Finset.sum_div, ← Nat.cast_sum, hcnt]; norm_num [P]
  exact ⟨P, hDisj, ⟨mkLayeredCode P (fun _ m ↦ m) (fun i _ ↦ i) hinj hDisj
    (fun c₁ c₂ hlt _ ↦ by fin_cases c₁ <;> fin_cases c₂ <;> simp_all [P]; norm_num) hType⟩⟩

/-- Counterexample showing `layer_symbol_count_le` fails without `HasDisjointLayerDisks`. -/
theorem exists_layeredCode_gt_packing_floor :
    ∃ (P : LayeredFamilyParams 1) (LCode : LayeredCode 2 2 1 P),
      P.r 0 ≤ 2 * P.A 0 ∧ IsNMEDCode 1 1 1 LCode.toNMXCode 1 0 1 ∧
        ⌊Real.pi / (2 * Real.arcsin (P.r 0 / (2 * P.A 0)))⌋₊ < P.L 0 := by
  let P : LayeredFamilyParams 1 :=
    { A := fun _ ↦ 1, L := fun _ ↦ 4, α := fun _ ↦ 0, p := fun _ ↦ 1, r := fun _ ↦ 9 / 10
      layers_pos := by decide, amp_pos := fun _ ↦ by norm_num
      amp_strictAnti := fun c₁ c₂ hlt ↦ by fin_cases c₁; fin_cases c₂; simp_all
      layerCard_pos := fun _ ↦ by decide, phase_mem := fun _ ↦ ⟨le_rfl, by positivity⟩
      radius_pos := fun _ ↦ by norm_num, prob_nonneg := fun _ ↦ by norm_num
      radial_sep := fun c₁ c₂ hlt _ ↦ by fin_cases c₁; fin_cases c₂; simp_all, sum_prob := by simp }
  let idx : Fin 2 → Fin 2 → Fin 4 := fun i m ↦ ⟨2 * i.1 + m.1, by omega⟩
  let u : Fin 2 → Fin 2 → ℂ := fun i m ↦ layerSymbol 1 4 0 (idx i m)
  have hinj_sym := layerSymbol_injective (A := 1) one_pos (Lc := 4) 0
  have hanti : 2 * (9 / 10 : ℝ) < ‖u 0 0 - u 1 0‖ := by
    have h2 : Complex.I * ((2 * Real.pi * (2 : ℝ) / (4 : ℝ) : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by push_cast; ring
    simp only [u, idx, layerSymbol, Fin.val_zero, Fin.val_one, mul_zero, mul_one, add_zero,
      Nat.cast_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, Nat.cast_ofNat,
      Complex.ofReal_one]
    rw [h2, Complex.exp_pi_mul_I, one_mul, show (1 : ℂ) - -1 = 2 by ring, Complex.norm_ofNat]
    norm_num
  have hcnt : ∀ ℓ : Fin 4,
      (∑ i : Fin 2, (Finset.univ.filter fun m : Fin 2 ↦ 2 * i.1 + m.1 = ℓ.1).card) = 1 := by decide
  let raw : NMXCode 2 2 P.constellation :=
    { codeword := u, decodingRegion := fun i ↦ Set.univ.pi fun m ↦ symbolDisk (u i m) (9 / 10)
      codeword_mem := fun i m ↦ layerSymbol_mem_multiRingConstellation P.A P.L P.α 0 (idx i m)
      codeword_injective := fun i₁ i₂ hEq ↦ Fin.ext (by
        have := congrArg Fin.val (hinj_sym (congrFun hEq 0)); dsimp [idx] at this; omega)
      measurableSet_decodingRegion := fun _ ↦
        MeasurableSet.univ_pi fun _ ↦ measurableSet_symbolDisk _ _
      disjoint_decodingRegion := fun i j hij ↦ Set.disjoint_left.mpr fun y hyi hyj ↦ by
        have h0i := hyi 0 (Set.mem_univ 0); have h0j := hyj 0 (Set.mem_univ 0)
        fin_cases i <;> fin_cases j <;> first | exact hij rfl |
          exact Set.disjoint_left.mp ((disjoint_symbolDisk_iff (by norm_num)).mpr hanti) h0i h0j |
          exact Set.disjoint_left.mp ((disjoint_symbolDisk_iff (by norm_num)).mpr
            (norm_sub_rev (u 0 0) (u 1 0) ▸ hanti)) h0i h0j }
  let LCode : LayeredCode 2 2 1 P :=
    { toNMXCode := raw, decodingRegion_eq_pi := fun i ↦ ⟨fun _ ↦ 0, idx i, fun _ ↦ rfl, rfl⟩
      layer_type_uniform := fun c ℓ ↦ by
        simp only [codeType_def, codewordType_def, codewordSymbolCount_def, ← Finset.sum_div]
        simp_rw [show ∀ i m : Fin 2,
          (raw.codeword i m = layerSymbol (P.A c) (P.L c) (P.α c) ℓ) ↔ 2 * i.1 + m.1 = ℓ.1 from
          fun _ _ ↦ hinj_sym.eq_iff.trans Fin.ext_iff, ← Nat.cast_sum, hcnt ℓ]; norm_num [P] }
  refine ⟨P, LCode, by norm_num [P],
    (isNMEDCode_iff _ _ _ _ _ _ _).mpr ⟨avgDEP_le_one one_pos _, eop_le_one 1 1 _ 0⟩, ?_⟩
  have hsin : Real.sin (Real.pi / 8) < 9 / 20 :=
    (Real.sin_le (by positivity)).trans_lt (by linarith [Real.pi_lt_d2])
  have harcsin : Real.pi / 8 < Real.arcsin (9 / 20) := by
    have h := Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hsin (by norm_num)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h
  have hpos : 0 < Real.arcsin (9 / 20) := Real.arcsin_pos.mpr (by norm_num)
  simpa [P, show (9 / 10 : ℝ) / 2 = 9 / 20 by ring] using
    (Nat.floor_lt (div_nonneg Real.pi_pos.le (by positivity))).mpr
      ((div_lt_iff₀ (by positivity)).mpr (by linarith))

end Papers.arxiv_2408_07807
end
