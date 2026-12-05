module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. R. Olimov, U. A. Rozikov, "Dynamical
   systems of an infinite-dimensional non-linear operator", arXiv:2402.15479,
   https://arxiv.org/abs/2402.15479v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder
public import Papers.arxiv_2402_15479.LimitPoints

/-!
# Nullcline Partition and South-East Basin Invariance

Formalization of the nullcline partition, order-interval basin/repulsion sets, and monotone
convergence helpers from Section 3.4.4 (`arXiv:2402.15479`, lines 1007–1508) of U. R. Olimov
and U. A. Rozikov, *Dynamical systems of an infinite-dimensional non-linear operator*, proved under
standard Lean axioms:

- Nullcline function $\psi(x) = \sqrt{L}(1/\sqrt{x} + \sqrt{x}) - (1 + \theta + x)$ and the
  four-cone partition $\mathbb{R}^2_+ = A_{se}^< \cup A_{se}^> \cup A_{ne}^< \cup A_{ne}^>$
  (`nullclinePsi`, `nullclineSEBelow`, `nullclineSEAbove`, `nullclineNEBelow`,
  `nullclineNEAbove`, `r2Pos_eq_union_nullcline`, and `proposition6_part1`–`proposition6_part5`,
  Proposition 6 `\label{psi}`).
- South-East order-interval basin/repulsion subsets $B^<(p), B^>(p), R^<(p), R^>(p)$ in $M_-$ and
  their forward-invariance (`basinSEBelow`, `basinSEAbove`, `repelSEBelow`, `repelSEAbove`,
  `lemma9_invariant`, Lemma 9).
- Public South-East order and monotone-iterate convergence lemmas (`southEastLE_trans`,
  `southEastLE_antisymm`, `tendsto_of_southEast_increasing`, `tendsto_of_southEast_decreasing`).
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function PaperLib

/-! ### Nullcline Function $\psi(x)$ and Four-Cone Partition (Proposition 6) -/

section NullclinePartition

/-- Nullcline function $\psi(x) = \sqrt{L}(1 / \sqrt{x} + \sqrt{x}) - (1 + \theta + x)$ for
$x > 0$ (`main.tex`, line 1008). -/
@[expose] noncomputable def nullclinePsi (θ L x : ℝ) : ℝ :=
  Real.sqrt L * (1 / Real.sqrt x + Real.sqrt x) - (1 + θ + x)

@[simp]
lemma nullclinePsi_apply (θ L x : ℝ) :
    nullclinePsi θ L x = Real.sqrt L * (1 / Real.sqrt x + Real.sqrt x) - (1 + θ + x) :=
  rfl

/-- Cone $A_{se}^< = \{(x, y) \in \mathbb{R}^2_+ \mid x \ge \psi(y),\, y \le \psi(x)\}$
(`main.tex`, line 1012). -/
noncomputable def nullclineSEBelow (θ L : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ R2Pos | nullclinePsi θ L z.2 ≤ z.1 ∧ z.2 ≤ nullclinePsi θ L z.1}

/-- Cone $A_{se}^> = \{(x, y) \in \mathbb{R}^2_+ \mid x \le \psi(y),\, y \ge \psi(x)\}$
(`main.tex`, line 1013). -/
noncomputable def nullclineSEAbove (θ L : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ R2Pos | z.1 ≤ nullclinePsi θ L z.2 ∧ nullclinePsi θ L z.1 ≤ z.2}

/-- Cone $A_{ne}^< = \{(x, y) \in \mathbb{R}^2_+ \mid x \le \psi(y),\, y \le \psi(x)\}$
(`main.tex`, line 1014). -/
noncomputable def nullclineNEBelow (θ L : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ R2Pos | z.1 ≤ nullclinePsi θ L z.2 ∧ z.2 ≤ nullclinePsi θ L z.1}

/-- Cone $A_{ne}^> = \{(x, y) \in \mathbb{R}^2_+ \mid x \ge \psi(y),\, y \ge \psi(x)\}$
(`main.tex`, line 1015). -/
noncomputable def nullclineNEAbove (θ L : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ R2Pos | nullclinePsi θ L z.2 ≤ z.1 ∧ nullclinePsi θ L z.1 ≤ z.2}

@[simp]
lemma mem_nullclineSEBelow_iff (θ L : ℝ) (z : ℝ × ℝ) :
    z ∈ nullclineSEBelow θ L ↔
      z ∈ R2Pos ∧ nullclinePsi θ L z.2 ≤ z.1 ∧ z.2 ≤ nullclinePsi θ L z.1 :=
  Iff.rfl

@[simp]
lemma mem_nullclineSEAbove_iff (θ L : ℝ) (z : ℝ × ℝ) :
    z ∈ nullclineSEAbove θ L ↔
      z ∈ R2Pos ∧ z.1 ≤ nullclinePsi θ L z.2 ∧ nullclinePsi θ L z.1 ≤ z.2 :=
  Iff.rfl

@[simp]
lemma mem_nullclineNEBelow_iff (θ L : ℝ) (z : ℝ × ℝ) :
    z ∈ nullclineNEBelow θ L ↔
      z ∈ R2Pos ∧ z.1 ≤ nullclinePsi θ L z.2 ∧ z.2 ≤ nullclinePsi θ L z.1 :=
  Iff.rfl

@[simp]
lemma mem_nullclineNEAbove_iff (θ L : ℝ) (z : ℝ × ℝ) :
    z ∈ nullclineNEAbove θ L ↔
      z ∈ R2Pos ∧ nullclinePsi θ L z.2 ≤ z.1 ∧ nullclinePsi θ L z.1 ≤ z.2 :=
  Iff.rfl

/-- Partition $\mathbb{R}^2_+ = A_{se}^< \cup A_{se}^> \cup A_{ne}^< \cup A_{ne}^>$
(`main.tex`, line 1010). -/
theorem r2Pos_eq_union_nullcline (θ L : ℝ) :
    R2Pos = nullclineSEBelow θ L ∪ nullclineSEAbove θ L ∪
      nullclineNEBelow θ L ∪ nullclineNEAbove θ L := by
  ext z
  simp only [mem_union, mem_nullclineSEBelow_iff, mem_nullclineSEAbove_iff,
    mem_nullclineNEBelow_iff, mem_nullclineNEAbove_iff]
  constructor
  · intro hz
    rcases le_total (nullclinePsi θ L z.2) z.1 with h1 | h1 <;>
      rcases le_total z.2 (nullclinePsi θ L z.1) with h2 | h2
    · exact Or.inl (Or.inl (Or.inl ⟨hz, h1, h2⟩))
    · exact Or.inr ⟨hz, h1, h2⟩
    · exact Or.inl (Or.inr ⟨hz, h1, h2⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h1, h2⟩))
  · rintro (((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz

private lemma sqrt_mul_den_eq_of_nullcline {θ L x : ℝ} (hx : 0 < x) :
    Real.sqrt L * (1 + x) = Real.sqrt x * (1 + θ + x + nullclinePsi θ L x) := by
  have hsx := Real.sqrt_pos.mpr hx
  have hsx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  simp only [nullclinePsi_apply]
  have h1 : Real.sqrt x * (1 / Real.sqrt x + Real.sqrt x) = 1 + x := by
    field_simp [hsx.ne']; linarith [hsx2]
  calc
    Real.sqrt L * (1 + x) = Real.sqrt L * (Real.sqrt x * (1 / Real.sqrt x + Real.sqrt x)) := by
      rw [h1]
    _ = Real.sqrt x * (1 + θ + x +
          (Real.sqrt L * (1 / Real.sqrt x + Real.sqrt x) - (1 + θ + x))) := by ring

private lemma sq_le_sq_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 ≤ b ^ 2 ↔ a ≤ b :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma le_opWSym_fst_iff_le_nullclinePsi {θ L x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hx : 0 < x) (hy : 0 < y) :
    x ≤ (opWSym θ L (x, y)).1 ↔ y ≤ nullclinePsi θ L x := by
  have hsx := Real.sqrt_pos.mpr hx
  have hD : 0 < 1 + θ + x + y := by linarith
  have hq_nn : 0 ≤ Real.sqrt L * ((1 + x) / (1 + θ + x + y)) := by positivity
  have hsq_L : L * ((1 + x) / (1 + θ + x + y)) ^ 2 =
      (Real.sqrt L * ((1 + x) / (1 + θ + x + y))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hL.le]
  simp only [opWSym_fst]
  rw [hsq_L]
  conv_lhs => lhs; rw [← Real.sq_sqrt hx.le]
  rw [sq_le_sq_iff_of_nonneg hsx.le hq_nn, mul_div_assoc', le_div_iff₀ hD,
    sqrt_mul_den_eq_of_nullcline (θ := θ) hx]
  exact ⟨fun hmul ↦ by nlinarith [hsx], fun hy_le ↦ by nlinarith [hsx]⟩

private lemma opWSym_fst_le_iff_nullclinePsi_le {θ L x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hx : 0 < x) (hy : 0 < y) :
    (opWSym θ L (x, y)).1 ≤ x ↔ nullclinePsi θ L x ≤ y := by
  have hsx := Real.sqrt_pos.mpr hx
  have hD : 0 < 1 + θ + x + y := by linarith
  have hq_nn : 0 ≤ Real.sqrt L * ((1 + x) / (1 + θ + x + y)) := by positivity
  have hsq_L : L * ((1 + x) / (1 + θ + x + y)) ^ 2 =
      (Real.sqrt L * ((1 + x) / (1 + θ + x + y))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hL.le]
  simp only [opWSym_fst]
  rw [hsq_L]
  conv_lhs => rhs; rw [← Real.sq_sqrt hx.le]
  rw [sq_le_sq_iff_of_nonneg hq_nn hsx.le, mul_div_assoc', div_le_iff₀ hD,
    sqrt_mul_den_eq_of_nullcline (θ := θ) hx]
  exact ⟨fun hmul ↦ by nlinarith [hsx], fun hy_ge ↦ by nlinarith [hsx]⟩

private lemma le_opWSym_snd_iff_le_nullclinePsi {θ L x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hx : 0 < x) (hy : 0 < y) :
    y ≤ (opWSym θ L (x, y)).2 ↔ x ≤ nullclinePsi θ L y := by
  have hsw : (opWSym θ L (x, y)).2 = (opWSym θ L (y, x)).1 := by rw [opWSym_swap]
  rw [hsw]; exact le_opWSym_fst_iff_le_nullclinePsi hθ hL hy hx

private lemma opWSym_snd_le_iff_nullclinePsi_le {θ L x y : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hx : 0 < x) (hy : 0 < y) :
    (opWSym θ L (x, y)).2 ≤ y ↔ nullclinePsi θ L y ≤ x := by
  have hsw : (opWSym θ L (x, y)).2 = (opWSym θ L (y, x)).1 := by rw [opWSym_swap]
  rw [hsw]; exact opWSym_fst_le_iff_nullclinePsi_le hθ hL hy hx

/-- Proposition 6(1) (`\label{psi}`, line 1019):
$A_{se}^< = \{(x, y) \in \mathbb{R}^2_+ \mid (x, y) \preceq_{se} W(x, y)\}$. -/
theorem proposition6_part1 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    nullclineSEBelow θ L = {z ∈ R2Pos | Dynamics.SouthEastLE z (opWSym θ L z)} := by
  ext ⟨x, y⟩
  simp only [mem_nullclineSEBelow_iff, mem_ofPred_eq, Dynamics.southEastLE_iff]
  refine and_congr_right fun hpos ↦ ?_
  obtain ⟨hx, hy⟩ := (mem_r2Pos_iff _).mp hpos
  rw [le_opWSym_fst_iff_le_nullclinePsi hθ hL hx hy,
    opWSym_snd_le_iff_nullclinePsi_le hθ hL hx hy, and_comm]

/-- Proposition 6(2) (`\label{psi}`, line 1020):
$A_{se}^> = \{(x, y) \in \mathbb{R}^2_+ \mid W(x, y) \preceq_{se} (x, y)\}$. -/
theorem proposition6_part2 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    nullclineSEAbove θ L = {z ∈ R2Pos | Dynamics.SouthEastLE (opWSym θ L z) z} := by
  ext ⟨x, y⟩
  simp only [mem_nullclineSEAbove_iff, mem_ofPred_eq, Dynamics.southEastLE_iff]
  refine and_congr_right fun hpos ↦ ?_
  obtain ⟨hx, hy⟩ := (mem_r2Pos_iff _).mp hpos
  rw [opWSym_fst_le_iff_nullclinePsi_le hθ hL hx hy,
    le_opWSym_snd_iff_le_nullclinePsi hθ hL hx hy, and_comm]

/-- Proposition 6(3) (`\label{psi}`, line 1021):
$\mathrm{Fix}(W) \cap \mathbb{R}^2_+ = \{(x, y) \in \mathbb{R}^2_+ \mid x = \psi(y), y = \psi(x)\}$.
-/
theorem proposition6_part3 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} =
      {z ∈ R2Pos | z.1 = nullclinePsi θ L z.2 ∧ z.2 = nullclinePsi θ L z.1} := by
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, IsFixedPt, Prod.ext_iff]
  refine and_congr_right fun hpos ↦ ?_
  obtain ⟨hx, hy⟩ := (mem_r2Pos_iff _).mp hpos
  have h1 : (opWSym θ L (x, y)).1 = x ↔ y = nullclinePsi θ L x := by
    rw [le_antisymm_iff, opWSym_fst_le_iff_nullclinePsi_le hθ hL hx hy,
      le_opWSym_fst_iff_le_nullclinePsi hθ hL hx hy, le_antisymm_iff, and_comm]
  have h2 : (opWSym θ L (x, y)).2 = y ↔ x = nullclinePsi θ L y := by
    rw [le_antisymm_iff, opWSym_snd_le_iff_nullclinePsi_le hθ hL hx hy,
      le_opWSym_snd_iff_le_nullclinePsi hθ hL hx hy, le_antisymm_iff, and_comm]
  rw [h1, h2, and_comm]

/-- Proposition 6(4) (`\label{psi}`, line 1022):
$A_{ne}^< = \{(x, y) \in \mathbb{R}^2_+ \mid (x, y) \preceq_{ne} W(x, y)\}$. -/
theorem proposition6_part4 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    nullclineNEBelow θ L = {z ∈ R2Pos | Dynamics.NorthEastLE z (opWSym θ L z)} := by
  ext ⟨x, y⟩
  simp only [mem_nullclineNEBelow_iff, mem_ofPred_eq, Dynamics.northEastLE_iff]
  refine and_congr_right fun hpos ↦ ?_
  obtain ⟨hx, hy⟩ := (mem_r2Pos_iff _).mp hpos
  rw [le_opWSym_fst_iff_le_nullclinePsi hθ hL hx hy,
    le_opWSym_snd_iff_le_nullclinePsi hθ hL hx hy, and_comm]

/-- Proposition 6(5) (`\label{psi}`, line 1023):
$A_{ne}^> = \{(x, y) \in \mathbb{R}^2_+ \mid W(x, y) \preceq_{ne} (x, y)\}$. -/
theorem proposition6_part5 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    nullclineNEAbove θ L = {z ∈ R2Pos | Dynamics.NorthEastLE (opWSym θ L z) z} := by
  ext ⟨x, y⟩
  simp only [mem_nullclineNEAbove_iff, mem_ofPred_eq, Dynamics.northEastLE_iff]
  refine and_congr_right fun hpos ↦ ?_
  obtain ⟨hx, hy⟩ := (mem_r2Pos_iff _).mp hpos
  rw [opWSym_fst_le_iff_nullclinePsi_le hθ hL hx hy,
    opWSym_snd_le_iff_nullclinePsi_le hθ hL hx hy, and_comm]

end NullclinePartition

/-! ### South-East Order-Interval Sets and Forward Invariance (Lemma 9) -/

section SouthEastBasinSets

/-- Lower South-East basin set (`main.tex`, line 1491):
$B^<(p) = \{(x, y) \in M_- \mid (x, y) \prec_{se} W(x, y) \preceq_{se} p\}$. -/
def basinSEBelow (W : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z ∈ MNeg | Dynamics.SouthEastLE z (W z) ∧ z ≠ W z ∧ Dynamics.SouthEastLE (W z) p}

/-- Upper South-East basin set (`main.tex`, line 1492):
$B^>(p) = \{(x, y) \in M_- \mid p \preceq_{se} W(x, y) \prec_{se} (x, y)\}$. -/
def basinSEAbove (W : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z ∈ MNeg | Dynamics.SouthEastLE p (W z) ∧ Dynamics.SouthEastLE (W z) z ∧ W z ≠ z}

/-- Lower South-East repulsion set (`main.tex`, line 1493):
$R^<(p) = \{(x, y) \in M_- \mid W(x, y) \prec_{se} (x, y) \preceq_{se} p\}$. -/
def repelSEBelow (W : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z ∈ MNeg | Dynamics.SouthEastLE (W z) z ∧ W z ≠ z ∧ Dynamics.SouthEastLE z p}

/-- Upper South-East repulsion set (`main.tex`, line 1494):
$R^>(p) = \{(x, y) \in M_- \mid p \preceq_{se} (x, y) \prec_{se} W(x, y)\}$. -/
def repelSEAbove (W : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z ∈ MNeg | Dynamics.SouthEastLE p z ∧ Dynamics.SouthEastLE z (W z) ∧ z ≠ W z}

@[simp]
lemma mem_basinSEBelow_iff (W : ℝ × ℝ → ℝ × ℝ) (p z : ℝ × ℝ) :
    z ∈ basinSEBelow W p ↔
      z ∈ MNeg ∧ Dynamics.SouthEastLE z (W z) ∧ z ≠ W z ∧ Dynamics.SouthEastLE (W z) p :=
  Iff.rfl

@[simp]
lemma mem_basinSEAbove_iff (W : ℝ × ℝ → ℝ × ℝ) (p z : ℝ × ℝ) :
    z ∈ basinSEAbove W p ↔
      z ∈ MNeg ∧ Dynamics.SouthEastLE p (W z) ∧ Dynamics.SouthEastLE (W z) z ∧ W z ≠ z :=
  Iff.rfl

@[simp]
lemma mem_repelSEBelow_iff (W : ℝ × ℝ → ℝ × ℝ) (p z : ℝ × ℝ) :
    z ∈ repelSEBelow W p ↔
      z ∈ MNeg ∧ Dynamics.SouthEastLE (W z) z ∧ W z ≠ z ∧ Dynamics.SouthEastLE z p :=
  Iff.rfl

@[simp]
lemma mem_repelSEAbove_iff (W : ℝ × ℝ → ℝ × ℝ) (p z : ℝ × ℝ) :
    z ∈ repelSEAbove W p ↔
      z ∈ MNeg ∧ Dynamics.SouthEastLE p z ∧ Dynamics.SouthEastLE z (W z) ∧ z ≠ W z :=
  Iff.rfl

/-- Transitivity of the planar South-East partial order `Dynamics.SouthEastLE`. -/
lemma southEastLE_trans {a b c : ℝ × ℝ}
    (hab : Dynamics.SouthEastLE a b) (hbc : Dynamics.SouthEastLE b c) :
    Dynamics.SouthEastLE a c := by
  rw [Dynamics.southEastLE_iff] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- Antisymmetry of the planar South-East partial order `Dynamics.SouthEastLE`. -/
lemma southEastLE_antisymm {a b : ℝ × ℝ}
    (hab : Dynamics.SouthEastLE a b) (hba : Dynamics.SouthEastLE b a) :
    a = b := by
  rw [Dynamics.southEastLE_iff] at hab hba
  exact Prod.ext (le_antisymm hab.1 hba.1) (le_antisymm hba.2 hab.2)

/-- Lemma 9 (`main.tex`, line 1496): for any fixed point $p \in \mathrm{Fix}(W)$ (with
$\theta > 0, L > 0$), the sets $B^<(p)$, $B^>(p)$, $R^<(p)$, and $R^>(p)$ are forward-invariant
under $W$. -/
theorem lemma9_invariant {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {p : ℝ × ℝ} (hp : IsFixedPt (opWSym θ L) p) :
    IsInvariantSet (opWSym θ L) (basinSEBelow (opWSym θ L) p) ∧
      IsInvariantSet (opWSym θ L) (basinSEAbove (opWSym θ L) p) ∧
      IsInvariantSet (opWSym θ L) (repelSEBelow (opWSym θ L) p) ∧
      IsInvariantSet (opWSym θ L) (repelSEAbove (opWSym θ L) p) := by
  have hmneg := mapsTo_opWSym_mNeg hθ hL
  have hcomp := lemma8_isCompetitiveOn_r2Nonneg hθ hL
  rw [Dynamics.isCompetitiveOn_iff] at hcomp
  have hpos_nn : ∀ z ∈ R2Pos, z ∈ R2Nonneg := fun z hz ↦ by
    have h := (mem_r2Pos_iff _).mp hz
    exact (mem_r2Nonneg_iff _).mpr ⟨h.1.le, h.2.le⟩
  have hstep_le : ∀ u v : ℝ × ℝ, u ∈ R2Pos → v ∈ R2Pos →
      Dynamics.SouthEastLE u v → Dynamics.SouthEastLE (opWSym θ L u) (opWSym θ L v) :=
    fun u v hu hv hse ↦ hcomp (hpos_nn u hu) (hpos_nn v hv) hse
  have hstep_ne : ∀ u v : ℝ × ℝ, u ∈ R2Pos → v ∈ R2Pos →
      Dynamics.SouthEastLE u v → u ≠ v → opWSym θ L u ≠ opWSym θ L v :=
    fun u v hu hv hse hne heq ↦ by
      have h1 := (lemma8_strictSouthEast hθ hL hu hv hse hne).1
      rw [heq] at h1
      exact lt_irrefl _ h1
  have hp_r2Pos : IsFixedPt (opWSym θ L) p → p ∈ R2Pos := fun hfp ↦ by
    have hp1 : 0 ≤ p.1 := by
      have h : 0 ≤ (opWSym θ L p).1 := by simp only [opWSym_fst]; positivity
      rwa [hfp.eq] at h
    have hp2 : 0 ≤ p.2 := by
      have h : 0 ≤ (opWSym θ L p).2 := by simp only [opWSym_snd]; positivity
      rwa [hfp.eq] at h
    have hden : 0 < 1 + θ + p.1 + p.2 := by linarith
    exact (mem_r2Pos_iff _).mpr
      ⟨by rw [← congr_arg Prod.fst hfp.eq]; simp only [opWSym_fst]; positivity,
       by rw [← congr_arg Prod.snd hfp.eq]; simp only [opWSym_snd]; positivity⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isInvariantSet_iff]
    intro z hz
    rw [mem_basinSEBelow_iff] at hz ⊢
    rcases hz with ⟨hz_mneg, hle1, hne1, hle2⟩
    have hWz_mneg : opWSym θ L z ∈ MNeg := hmneg hz_mneg
    exact ⟨hWz_mneg, hstep_le z _ hz_mneg.1 hWz_mneg.1 hle1,
      hstep_ne z _ hz_mneg.1 hWz_mneg.1 hle1 hne1,
      hp.eq ▸ hstep_le _ p hWz_mneg.1 (hp_r2Pos hp) hle2⟩
  · rw [isInvariantSet_iff]
    intro z hz
    rw [mem_basinSEAbove_iff] at hz ⊢
    rcases hz with ⟨hz_mneg, hle1, hle2, hne2⟩
    have hWz_mneg : opWSym θ L z ∈ MNeg := hmneg hz_mneg
    exact ⟨hWz_mneg, hp.eq ▸ hstep_le p _ (hp_r2Pos hp) hWz_mneg.1 hle1,
      hstep_le _ z hWz_mneg.1 hz_mneg.1 hle2,
      hstep_ne _ z hWz_mneg.1 hz_mneg.1 hle2 hne2⟩
  · rw [isInvariantSet_iff]
    intro z hz
    rw [mem_repelSEBelow_iff] at hz ⊢
    rcases hz with ⟨hz_mneg, hle1, hne1, hle2⟩
    have hWz_mneg : opWSym θ L z ∈ MNeg := hmneg hz_mneg
    exact ⟨hWz_mneg, hstep_le _ z hWz_mneg.1 hz_mneg.1 hle1,
      hstep_ne _ z hWz_mneg.1 hz_mneg.1 hle1 hne1,
      southEastLE_trans hle1 hle2⟩
  · rw [isInvariantSet_iff]
    intro z hz
    rw [mem_repelSEAbove_iff] at hz ⊢
    rcases hz with ⟨hz_mneg, hle1, hle2, hne2⟩
    have hWz_mneg : opWSym θ L z ∈ MNeg := hmneg hz_mneg
    exact ⟨hWz_mneg, southEastLE_trans hle1 hle2,
      hstep_le z _ hz_mneg.1 hWz_mneg.1 hle2,
      hstep_ne z _ hz_mneg.1 hWz_mneg.1 hle2 hne2⟩

private lemma limit_isFixedPt_r2Pos {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {z₀ q : ℝ × ℝ} (hq_nn : q ∈ R2Nonneg)
    (ht : Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] z₀) atTop (nhds q)) :
    IsFixedPt (opWSym θ L) q ∧ q ∈ R2Pos := by
  have hq_nn' := (mem_r2Nonneg_iff _).mp hq_nn
  have hq1 : 0 ≤ q.1 := hq_nn'.1
  have hq2 : 0 ≤ q.2 := hq_nn'.2
  have hden_pos : 0 < 1 + θ + q.1 + q.2 := by linarith
  have hcont : ContinuousAt (opWSym θ L) q := by
    have hden : ContinuousAt (fun w : ℝ × ℝ ↦ 1 + θ + w.1 + w.2) q := by fun_prop
    exact (continuousAt_const.mul
      (((continuousAt_const.add continuous_fst.continuousAt).div hden hden_pos.ne').pow 2)).prodMk
      (continuousAt_const.mul
      (((continuousAt_const.add continuous_snd.continuousAt).div hden hden_pos.ne').pow 2))
  have hsucc : Tendsto (fun n : ℕ ↦ opWSym θ L ((opWSym θ L)^[n] z₀)) atTop (nhds q) := by
    have h1 := (tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (opWSym θ L)^[n] z₀) 1).mpr ht
    simpa only [Function.iterate_succ_apply'] using h1
  have hfix : IsFixedPt (opWSym θ L) q := tendsto_nhds_unique (hcont.tendsto.comp ht) hsucc
  refine ⟨hfix, (mem_r2Pos_iff _).mpr ⟨?_, ?_⟩⟩
  · have hp : 0 < (opWSym θ L q).1 := by simp only [opWSym_fst]; positivity
    rwa [hfix.eq] at hp
  · have hp : 0 < (opWSym θ L q).2 := by simp only [opWSym_snd]; positivity
    rwa [hfix.eq] at hp

/-- Any `SouthEastLE`-increasing trajectory of `opWSym θ L` starting in `R2Pos` and bounded
above in `SouthEastLE` by `u ∈ R2Nonneg` converges to a fixed point `q ∈ R2Pos` satisfying
`∀ n, W^[n] z₀ ⪯_{se} q ⪯_{se} u`. -/
lemma tendsto_of_southEast_increasing {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {z₀ u : ℝ × ℝ} (hz₀ : z₀ ∈ R2Pos) (hu : u ∈ R2Nonneg)
    (hstep : Dynamics.SouthEastLE z₀ (opWSym θ L z₀))
    (hub : ∀ n : ℕ, Dynamics.SouthEastLE ((opWSym θ L)^[n] z₀) u) :
    ∃ q ∈ R2Pos, IsFixedPt (opWSym θ L) q ∧
      Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] z₀) atTop (nhds q) ∧
      (∀ n : ℕ, Dynamics.SouthEastLE ((opWSym θ L)^[n] z₀) q) ∧
      Dynamics.SouthEastLE q u := by
  have hcomp := lemma8_isCompetitiveOn hθ hL
  rw [Dynamics.isCompetitiveOn_iff] at hcomp
  have hmaps := mapsTo_opWSym_R2Pos hθ hL
  have hmono_iter :
      ∀ n : ℕ, Dynamics.SouthEastLE ((opWSym θ L)^[n] z₀) ((opWSym θ L)^[n + 1] z₀) := by
    intro n
    induction n with
    | zero => exact hstep
    | succ n ih =>
      conv_lhs => rw [Function.iterate_succ_apply']
      conv_rhs => rw [Function.iterate_succ_apply']
      exact hcomp (hmaps.iterate n hz₀) (hmaps.iterate (n + 1) hz₀) ih
  have hx_mono : Monotone (fun n : ℕ ↦ ((opWSym θ L)^[n] z₀).1) :=
    monotone_nat_of_le_succ fun n ↦ (Dynamics.southEastLE_iff.mp (hmono_iter n)).1
  have hy_anti : Antitone (fun n : ℕ ↦ ((opWSym θ L)^[n] z₀).2) :=
    antitone_nat_of_succ_le fun n ↦ (Dynamics.southEastLE_iff.mp (hmono_iter n)).2
  have hu' := (mem_r2Nonneg_iff _).mp hu
  have hz₀' := (mem_r2Pos_iff _).mp hz₀
  have hba : BddAbove (range fun n : ℕ ↦ ((opWSym θ L)^[n] z₀).1) :=
    ⟨u.1, by rintro _ ⟨n, rfl⟩; exact (Dynamics.southEastLE_iff.mp (hub n)).1⟩
  have hbb : BddBelow (range fun n : ℕ ↦ ((opWSym θ L)^[n] z₀).2) :=
    ⟨u.2, by rintro _ ⟨n, rfl⟩; exact (Dynamics.southEastLE_iff.mp (hub n)).2⟩
  let q : ℝ × ℝ :=
    (⨆ n : ℕ, ((opWSym θ L)^[n] z₀).1, ⨅ n : ℕ, ((opWSym θ L)^[n] z₀).2)
  have ht1 := tendsto_atTop_ciSup hx_mono hba
  have ht2 := tendsto_atTop_ciInf hy_anti hbb
  have ht : Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] z₀) atTop (nhds q) := ht1.prodMk_nhds ht2
  have hq_nn : q ∈ R2Nonneg := (mem_r2Nonneg_iff _).mpr
    ⟨hz₀'.1.le.trans (le_ciSup hba 0),
     le_ciInf fun n ↦ hu'.2.trans (Dynamics.southEastLE_iff.mp (hub n)).2⟩
  obtain ⟨hfix, hq_pos⟩ := limit_isFixedPt_r2Pos hθ hL hq_nn ht
  refine ⟨q, hq_pos, hfix, ht, fun n ↦ Dynamics.southEastLE_iff.mpr
    ⟨le_ciSup hba n, ciInf_le hbb n⟩, Dynamics.southEastLE_iff.mpr
    ⟨le_of_tendsto' ht1 fun n ↦ (Dynamics.southEastLE_iff.mp (hub n)).1,
     ge_of_tendsto' ht2 fun n ↦ (Dynamics.southEastLE_iff.mp (hub n)).2⟩⟩

/-- Any `SouthEastLE`-decreasing trajectory of `opWSym θ L` starting in `R2Pos` and bounded
below in `SouthEastLE` by `l ∈ R2Nonneg` converges to a fixed point `q ∈ R2Pos` satisfying
`∀ n, l ⪯_{se} q ⪯_{se} W^[n] z₀`. -/
lemma tendsto_of_southEast_decreasing {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {z₀ l : ℝ × ℝ} (hz₀ : z₀ ∈ R2Pos) (hl : l ∈ R2Nonneg)
    (hstep : Dynamics.SouthEastLE (opWSym θ L z₀) z₀)
    (hlb : ∀ n : ℕ, Dynamics.SouthEastLE l ((opWSym θ L)^[n] z₀)) :
    ∃ q ∈ R2Pos, IsFixedPt (opWSym θ L) q ∧
      Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] z₀) atTop (nhds q) ∧
      (∀ n : ℕ, Dynamics.SouthEastLE q ((opWSym θ L)^[n] z₀)) ∧
      Dynamics.SouthEastLE l q := by
  have hcomp := lemma8_isCompetitiveOn hθ hL
  rw [Dynamics.isCompetitiveOn_iff] at hcomp
  have hmaps := mapsTo_opWSym_R2Pos hθ hL
  have hanti_iter :
      ∀ n : ℕ, Dynamics.SouthEastLE ((opWSym θ L)^[n + 1] z₀) ((opWSym θ L)^[n] z₀) := by
    intro n
    induction n with
    | zero => exact hstep
    | succ n ih =>
      conv_lhs => rw [Function.iterate_succ_apply']
      conv_rhs => rw [Function.iterate_succ_apply']
      exact hcomp (hmaps.iterate (n + 1) hz₀) (hmaps.iterate n hz₀) ih
  have hx_anti : Antitone (fun n : ℕ ↦ ((opWSym θ L)^[n] z₀).1) :=
    antitone_nat_of_succ_le fun n ↦ (Dynamics.southEastLE_iff.mp (hanti_iter n)).1
  have hy_mono : Monotone (fun n : ℕ ↦ ((opWSym θ L)^[n] z₀).2) :=
    monotone_nat_of_le_succ fun n ↦ (Dynamics.southEastLE_iff.mp (hanti_iter n)).2
  have hl' := (mem_r2Nonneg_iff _).mp hl
  have hz₀' := (mem_r2Pos_iff _).mp hz₀
  have hbb : BddBelow (range fun n : ℕ ↦ ((opWSym θ L)^[n] z₀).1) :=
    ⟨l.1, by rintro _ ⟨n, rfl⟩; exact (Dynamics.southEastLE_iff.mp (hlb n)).1⟩
  have hba : BddAbove (range fun n : ℕ ↦ ((opWSym θ L)^[n] z₀).2) :=
    ⟨l.2, by rintro _ ⟨n, rfl⟩; exact (Dynamics.southEastLE_iff.mp (hlb n)).2⟩
  let q : ℝ × ℝ :=
    (⨅ n : ℕ, ((opWSym θ L)^[n] z₀).1, ⨆ n : ℕ, ((opWSym θ L)^[n] z₀).2)
  have ht1 := tendsto_atTop_ciInf hx_anti hbb
  have ht2 := tendsto_atTop_ciSup hy_mono hba
  have ht : Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] z₀) atTop (nhds q) := ht1.prodMk_nhds ht2
  have hq_nn : q ∈ R2Nonneg := (mem_r2Nonneg_iff _).mpr
    ⟨le_ciInf fun n ↦ hl'.1.trans (Dynamics.southEastLE_iff.mp (hlb n)).1,
     hz₀'.2.le.trans (le_ciSup hba 0)⟩
  obtain ⟨hfix, hq_pos⟩ := limit_isFixedPt_r2Pos hθ hL hq_nn ht
  refine ⟨q, hq_pos, hfix, ht, fun n ↦ Dynamics.southEastLE_iff.mpr
    ⟨ciInf_le hbb n, le_ciSup hba n⟩, Dynamics.southEastLE_iff.mpr
    ⟨ge_of_tendsto' ht1 fun n ↦ (Dynamics.southEastLE_iff.mp (hlb n)).1,
     le_of_tendsto' ht2 fun n ↦ (Dynamics.southEastLE_iff.mp (hlb n)).2⟩⟩

end SouthEastBasinSets

end Papers.arxiv_2402_15479
