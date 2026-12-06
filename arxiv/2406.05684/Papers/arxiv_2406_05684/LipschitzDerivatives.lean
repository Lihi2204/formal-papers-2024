module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Ziemowit Wójcicki,
   "Takagi-van der Waerden functions in metric spaces and its Lipschitz derivatives",
   arXiv:2406.05684v2, https://arxiv.org/abs/2406.05684v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant

/-!
# Lipschitz Derivatives in Metric Spaces

Formalization of Section 2 of Maslyuchenko and Wójcicki (`arXiv:2406.05684v2`), introducing the
global Lipschitz constant, the local, big, and little Lipschitz derivatives (`localLipDeriv`,
`bigLipDeriv`, `littleLipDeriv`), their ball-restricted approximations, monotonicity and
comparison inequalities, and the associated Lipschitz regularity classes and exceptional sets.

## Main declarations

* `lipschitzConst`, `localLipDeriv`, `bigLipDeriv`, `littleLipDeriv`: extended-real-valued
  Lipschitz constant and local, big, and little Lipschitz derivatives.
* `localLipBall`, `bigLipBall`, `bigLipClosedBall`, `supBigLipBall`, `infBigLipBall`:
  ball-restricted difference-quotient suprema and infima.
* `bigLipDeriv_eq_limsup_ball`, `bigLipDeriv_eq_limsup_closedBall`: equivalence of open-ball and
  closed-ball `limsup` formulations of the big Lipschitz derivative at non-isolated points.
* `littleLipDeriv_le_bigLipDeriv`, `bigLipDeriv_le_localLipDeriv`: fundamental ordering
  `lip f x ≤ Lip f x ≤ 𝕃ip f x`.
* `localLipFiniteSet`, `bigLipFiniteSet`, `littleLipFiniteSet` and their infinite counterparts
  `localLipInfiniteSet`, `bigLipInfiniteSet`, `littleLipInfiniteSet`, with inclusions.

## Source correspondence

* Section 2, Definitions 1–2 (`main.tex`, lines 277–286, 402–420).
* Section 2, Equations (1)–(7) (`main.tex`, lines 298–397).
* Section 2, Propositions 2.1 and 2.2 (`main.tex`, lines 312–317, 426–428).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_05684

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-! ### Lipschitz constant and Lipschitz derivatives -/

/-- The global Lipschitz constant `‖f‖_lip = sup_{u ≠ v} d(f u, f v) / d(u, v) ∈ [0, +∞]`. -/
@[nolint defsWithUnderscore]
def lipschitzConst (f : X → Y) : ℝ≥0∞ :=
  ⨆ (u : X) (v : X) (_ : u ≠ v), edist (f u) (f v) / edist u v

/-- The local Lipschitz derivative
`𝕃ip f(x) = limsup_{(u, v) → (x, x), u ≠ v} d(f u, f v) / d(u, v)` at `x ∈ X`. -/
@[nolint defsWithUnderscore]
def localLipDeriv (f : X → Y) (x : X) : ℝ≥0∞ :=
  limsup (fun p : X × X ↦ edist (f p.1) (f p.2) / edist p.1 p.2)
    (𝓝 (x, x) ⊓ 𝓟 {p : X × X | p.1 ≠ p.2})

/-- The big Lipschitz derivative `Lip f(x) = limsup_{u → x, u ≠ x} d(f u, f x) / d(u, x)` at
`x ∈ X`, vanishing at isolated points. -/
@[nolint defsWithUnderscore]
def bigLipDeriv (f : X → Y) (x : X) : ℝ≥0∞ :=
  TauCeti.localLipschitzConstant f x

/-- The little Lipschitz derivative `lip f(x) = liminf_{r → 0⁺} sup_{u ∈ B(x, r)} d(f u, f x) / r`
at `x ∈ X`. -/
@[nolint defsWithUnderscore]
def littleLipDeriv (f : X → Y) (x : X) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨆ (u : X) (_ : u ∈ Metric.ball x r), edist (f u) (f x) / ENNReal.ofReal r)
    (𝓝[>] 0)

/-- The `r`-local Lipschitz constant `𝕃ip^r f(x) = sup_{u ≠ v ∈ B(x, r)} d(f u, f v) / d(u, v)`. -/
@[nolint defsWithUnderscore]
def localLipBall (f : X → Y) (x : X) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (u : X) (_ : u ∈ Metric.ball x r) (v : X) (_ : v ∈ Metric.ball x r) (_ : u ≠ v),
    edist (f u) (f v) / edist u v

/-- The open-ball difference-quotient supremum `Lip^r f(x) = sup_{u ∈ B(x, r)} d(f u, f x) / r`. -/
@[nolint defsWithUnderscore]
def bigLipBall (f : X → Y) (x : X) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (u : X) (_ : u ∈ Metric.ball x r), edist (f u) (f x) / ENNReal.ofReal r

/-- The closed-ball difference-quotient supremum
`Lip_+^r f(x) = sup_{u ∈ B[x, r]} d(f u, f x) / r`. -/
@[nolint defsWithUnderscore]
def bigLipClosedBall (f : X → Y) (x : X) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (u : X) (_ : u ∈ Metric.closedBall x r), edist (f u) (f x) / ENNReal.ofReal r

/-- The upper radial envelope `Lip_r f(x) = sup_{0 < ρ < r} Lip^ρ f(x)`. -/
@[nolint defsWithUnderscore]
def supBigLipBall (f : X → Y) (x : X) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), bigLipBall f x ρ

/-- The lower radial envelope `lip_r f(x) = inf_{0 < ρ < r} Lip^ρ f(x)`. -/
@[nolint defsWithUnderscore]
def infBigLipBall (f : X → Y) (x : X) (r : ℝ) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), bigLipBall f x ρ

theorem lipschitzConst_def (f : X → Y) :
    lipschitzConst f = ⨆ (u : X) (v : X) (_ : u ≠ v), edist (f u) (f v) / edist u v := by
  unfold lipschitzConst; rfl

theorem localLipDeriv_def (f : X → Y) (x : X) :
    localLipDeriv f x = limsup (fun p : X × X ↦ edist (f p.1) (f p.2) / edist p.1 p.2)
      (𝓝 (x, x) ⊓ 𝓟 {p : X × X | p.1 ≠ p.2}) := by
  unfold localLipDeriv; rfl

theorem bigLipDeriv_def (f : X → Y) (x : X) :
    bigLipDeriv f x = TauCeti.localLipschitzConstant f x := by
  unfold bigLipDeriv; rfl

theorem littleLipDeriv_def (f : X → Y) (x : X) :
    littleLipDeriv f x =
      liminf (fun r : ℝ ↦ ⨆ (u : X) (_ : u ∈ Metric.ball x r),
        edist (f u) (f x) / ENNReal.ofReal r) (𝓝[>] 0) := by
  unfold littleLipDeriv; rfl

theorem localLipBall_def (f : X → Y) (x : X) (r : ℝ) :
    localLipBall f x r =
      ⨆ (u : X) (_ : u ∈ Metric.ball x r) (v : X) (_ : v ∈ Metric.ball x r) (_ : u ≠ v),
        edist (f u) (f v) / edist u v := by
  unfold localLipBall; rfl

theorem bigLipBall_def (f : X → Y) (x : X) (r : ℝ) :
    bigLipBall f x r =
      ⨆ (u : X) (_ : u ∈ Metric.ball x r), edist (f u) (f x) / ENNReal.ofReal r := by
  unfold bigLipBall; rfl

theorem bigLipClosedBall_def (f : X → Y) (x : X) (r : ℝ) :
    bigLipClosedBall f x r =
      ⨆ (u : X) (_ : u ∈ Metric.closedBall x r), edist (f u) (f x) / ENNReal.ofReal r := by
  unfold bigLipClosedBall; rfl

theorem supBigLipBall_def (f : X → Y) (x : X) (r : ℝ) :
    supBigLipBall f x r = ⨆ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), bigLipBall f x ρ := by
  unfold supBigLipBall; rfl

theorem infBigLipBall_def (f : X → Y) (x : X) (r : ℝ) :
    infBigLipBall f x r = ⨅ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), bigLipBall f x ρ := by
  unfold infBigLipBall; rfl

@[simp]
theorem littleLipDeriv_eq_liminf (f : X → Y) (x : X) :
    littleLipDeriv f x = liminf (fun r : ℝ ↦ bigLipBall f x r) (𝓝[>] 0) := by
  unfold littleLipDeriv bigLipBall; rfl

/-- A point belongs to the derived set `X^d = derivedSet univ` if and only if the punctured
neighborhood filter `𝓝[≠] x` is nontrivial. -/
theorem mem_derivedSet_univ_iff {x : X} :
    x ∈ derivedSet (univ : Set X) ↔ (𝓝[≠] x).NeBot := by
  rw [mem_derivedSet, accPt_iff_nhds]
  constructor
  · intro h
    rw [neBot_iff]
    intro hbot
    have hx' : ({x} : Set X) ∈ 𝓝 x := by
      have hempty : (∅ : Set X) ∈ 𝓝[≠] x := hbot ▸ Filter.mem_bot
      simpa [nhdsWithin, Filter.mem_inf_principal] using hempty
    obtain ⟨y, hy⟩ := h {x} hx'
    exact hy.2 hy.1.1
  · intro h U hU
    obtain ⟨y, hy⟩ := h.nonempty_of_mem (inter_mem_nhdsWithin {x}ᶜ hU)
    exact ⟨y, ⟨hy.2, mem_univ y⟩, hy.1⟩

/-- For an isolated point `x ∉ X^d`, the big Lipschitz derivative vanishes. -/
theorem bigLipDeriv_eq_zero_of_notMem_derivedSet (f : X → Y) {x : X}
    (hx : x ∉ derivedSet (univ : Set X)) : bigLipDeriv f x = 0 := by
  rw [mem_derivedSet_univ_iff, not_neBot] at hx
  simp [bigLipDeriv, TauCeti.localLipschitzConstant_def, hx]

/-- For an isolated point `x ∉ X^d`, the local Lipschitz derivative vanishes. -/
theorem localLipDeriv_eq_zero_of_notMem_derivedSet (f : X → Y) {x : X}
    (hx : x ∉ derivedSet (univ : Set X)) : localLipDeriv f x = 0 := by
  rw [mem_derivedSet_univ_iff, not_neBot] at hx
  have hx' : ({x} : Set X) ∈ 𝓝 x := by
    have hempty : (∅ : Set X) ∈ 𝓝[≠] x := hx ▸ Filter.mem_bot
    simpa [nhdsWithin, Filter.mem_inf_principal] using hempty
  have hprod : ({x} ×ˢ {x} : Set (X × X)) ∈ 𝓝 (x, x) := prod_mem_nhds hx' hx'
  have hempty : ({x} ×ˢ {x} : Set (X × X)) ∩ {p : X × X | p.1 ≠ p.2} = ∅ := by
    ext ⟨a, b⟩
    simp
  have hmem : (∅ : Set (X × X)) ∈ 𝓝 (x, x) ⊓ 𝓟 {p : X × X | p.1 ≠ p.2} := by
    rw [← hempty]
    exact inter_mem_inf hprod (mem_principal_self _)
  have hbot : 𝓝 (x, x) ⊓ 𝓟 {p : X × X | p.1 ≠ p.2} = ⊥ :=
    empty_mem_iff_bot.1 hmem
  simp [localLipDeriv, hbot]

/-- For an isolated point `x ∉ X^d`, the little Lipschitz derivative vanishes. -/
theorem littleLipDeriv_eq_zero_of_notMem_derivedSet (f : X → Y) {x : X}
    (hx : x ∉ derivedSet (univ : Set X)) : littleLipDeriv f x = 0 := by
  rw [mem_derivedSet_univ_iff, not_neBot] at hx
  have hx' : ({x} : Set X) ∈ 𝓝 x := by
    have hempty : (∅ : Set X) ∈ 𝓝[≠] x := hx ▸ Filter.mem_bot
    simpa [nhdsWithin, Filter.mem_inf_principal] using hempty
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hx'
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, bigLipBall f x r = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    simp only [bigLipBall, ENNReal.iSup_eq_zero]
    intro u hu
    have hux : u = x := hsub (Metric.ball_subset_ball hr.2.le hu)
    simp [hux]
  rw [littleLipDeriv_eq_liminf, liminf_congr hev, liminf_const]

/-- Equation (1): `𝕃ip f(x) = inf_{r > 0} 𝕃ip^r f(x)`. -/
theorem localLipDeriv_eq_iInf (f : X → Y) (x : X) :
    localLipDeriv f x = ⨅ (r : ℝ) (_ : 0 < r), localLipBall f x r := by
  have hbasis : (𝓝 (x, x) ⊓ 𝓟 {p : X × X | p.1 ≠ p.2}).HasBasis (fun r : ℝ ↦ 0 < r)
      (fun r ↦ (Metric.ball x r ×ˢ Metric.ball x r) ∩ {p : X × X | p.1 ≠ p.2}) := by
    have hprod : (𝓝 (x, x)).HasBasis (fun r : ℝ ↦ 0 < r)
        (fun r ↦ Metric.ball x r ×ˢ Metric.ball x r) := by
      rw [nhds_prod_eq]
      exact Metric.nhds_basis_ball.prod_same_index Metric.nhds_basis_ball
        (fun {i j} hi hj ↦ ⟨min i j, lt_min hi hj,
          Metric.ball_subset_ball (min_le_left i j), Metric.ball_subset_ball (min_le_right i j)⟩)
    exact hprod.inf_principal _
  rw [localLipDeriv_def, hbasis.limsup_eq_iInf_iSup]
  refine iInf_congr fun r ↦ iInf_congr fun _ ↦ ?_
  rw [localLipBall_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun p hp ↦ ?_
    exact le_iSup₂_of_le p.1 hp.1.1 (le_iSup₂_of_le p.2 hp.1.2 (le_iSup_of_le hp.2 le_rfl))
  · refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_
    exact le_iSup₂_of_le (u, v) ⟨⟨hu, hv⟩, huv⟩ le_rfl

/-- Auxiliary lemma: `bigLipClosedBall f x r` is bounded by the supremum of
`edist (f u) (f x) / edist u x` over `0 < dist u x ≤ r`. -/
private lemma bigLipClosedBall_le_iSup_edist_div (f : X → Y) (x : X) (r : ℝ) :
    bigLipClosedBall f x r ≤
      ⨆ (u : X) (_ : 0 < dist u x) (_ : dist u x ≤ r), edist (f u) (f x) / edist u x := by
  refine iSup₂_le fun u hu ↦ ?_
  rw [Metric.mem_closedBall] at hu
  by_cases hux : u = x
  · subst hux; simp
  · have hpos : 0 < dist u x := dist_pos.2 hux
    have hle : edist u x ≤ ENNReal.ofReal r := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hu
    refine le_trans (ENNReal.div_le_div_left hle (edist (f u) (f x))) ?_
    exact le_iSup₂_of_le u hpos (le_iSup_of_le hu le_rfl)

/-- Monotonicity of `r * bigLipBall` and `r * bigLipClosedBall`: for `0 < ρ < r`,
`ρ * Lip^ρ f(x) ≤ ρ * Lip_+^ρ f(x) ≤ r * Lip^r f(x)`. -/
private lemma mul_bigLipClosedBall_le_mul_bigLipBall (f : X → Y) (x : X) {ρ r : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r) :
    ENNReal.ofReal ρ * bigLipClosedBall f x ρ ≤ ENNReal.ofReal r * bigLipBall f x r := by
  rw [bigLipClosedBall_def, bigLipBall_def, ENNReal.mul_iSup]
  refine iSup_le fun u ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hu ↦ ?_
  rw [Metric.mem_closedBall] at hu
  have huball : u ∈ Metric.ball x r := Metric.mem_ball.2 (hu.trans_lt hρr)
  have hρne : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ).ne'
  have hrne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 (hρ.trans hρr)).ne'
  calc ENNReal.ofReal ρ * (edist (f u) (f x) / ENNReal.ofReal ρ)
      = edist (f u) (f x) := ENNReal.mul_div_cancel hρne ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal r * (edist (f u) (f x) / ENNReal.ofReal r) :=
        (ENNReal.mul_div_cancel hrne ENNReal.ofReal_ne_top).symm
    _ ≤ ENNReal.ofReal r * ⨆ (u : X) (_ : u ∈ Metric.ball x r),
          edist (f u) (f x) / ENNReal.ofReal r :=
        mul_le_mul_of_nonneg_left (le_iSup₂_of_le u huball le_rfl) zero_le

/-- For every `r > 0`, `sup_{0 < ρ < r} Lip^ρ f(x) = sup_{0 < ρ < r} Lip_+^ρ f(x)`. -/
theorem supBigLipBall_eq_iSup_bigLipClosedBall (f : X → Y) (x : X) {r : ℝ} (_hr : 0 < r) :
    supBigLipBall f x r = ⨆ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), bigLipClosedBall f x ρ := by
  set α := supBigLipBall f x r
  set β := ⨆ (ρ : ℝ) (_ : 0 < ρ) (_ : ρ < r), bigLipClosedBall f x ρ
  have hαβ : α ≤ β := by
    refine iSup₂_le fun ρ hρ ↦ iSup_le fun hρr ↦ ?_
    refine le_iSup₂_of_le ρ hρ (le_iSup_of_le hρr ?_)
    refine iSup₂_le fun u hu ↦ ?_
    exact le_iSup₂_of_le u (Metric.ball_subset_closedBall hu) le_rfl
  refine le_antisymm hαβ ?_
  by_contra hnot
  have hnot' : α < β := lt_of_not_ge hnot
  obtain ⟨ρ₁, h1⟩ := lt_iSup_iff.1 hnot'
  obtain ⟨hρ₁, h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨hρ₁r, hlt⟩ := lt_iSup_iff.1 h2
  have hαtop : α ≠ ⊤ := (hlt.trans_le le_top).ne
  have hρ₁pos : (0 : ℝ≥0∞) < ENNReal.ofReal ρ₁ := ENNReal.ofReal_pos.2 hρ₁
  have hmul_lt : ENNReal.ofReal ρ₁ * α < ENNReal.ofReal ρ₁ * bigLipClosedBall f x ρ₁ :=
    ENNReal.mul_lt_mul_right hρ₁pos.ne' ENNReal.ofReal_ne_top hlt
  have hdiff_pos : 0 < ENNReal.ofReal ρ₁ * bigLipClosedBall f x ρ₁ - ENNReal.ofReal ρ₁ * α :=
    tsub_pos_of_lt hmul_lt
  set diff := ENNReal.ofReal ρ₁ * bigLipClosedBall f x ρ₁ - ENNReal.ofReal ρ₁ * α
  have hdiff_ne_top : diff ≠ ⊤ := by
    have hρ₂ : ρ₁ < (ρ₁ + r) / 2 := by linarith
    have hρ₂r : (ρ₁ + r) / 2 < r := by linarith
    have hbρ₂ : bigLipBall f x ((ρ₁ + r) / 2) ≤ α :=
      le_iSup₂_of_le ((ρ₁ + r) / 2) (hρ₁.trans hρ₂) (le_iSup_of_le hρ₂r le_rfl)
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (ρ₁ + r) / 2)) hαtop) ?_
    exact tsub_le_self.trans ((mul_bigLipClosedBall_le_mul_bigLipBall f x hρ₁ hρ₂).trans
      (by gcongr))
  let step : ℝ := min ((r - ρ₁) / 2) (diff.toReal / (2 * (α.toReal + 1)))
  have hstep_pos : 0 < step := by
    refine lt_min (half_pos (sub_pos.2 hρ₁r)) ?_
    exact div_pos (ENNReal.toReal_pos hdiff_pos.ne' hdiff_ne_top) (by positivity)
  let ρ := ρ₁ + step
  have hρ₁ρ : ρ₁ < ρ := lt_add_of_pos_right ρ₁ hstep_pos
  have hρr : ρ < r := by
    have : step ≤ (r - ρ₁) / 2 := min_le_left _ _
    linarith
  have hφρ : bigLipBall f x ρ ≤ α :=
    le_iSup₂_of_le ρ (hρ₁.trans hρ₁ρ) (le_iSup_of_le hρr le_rfl)
  have h1 : ENNReal.ofReal ρ₁ * bigLipClosedBall f x ρ₁ ≤ ENNReal.ofReal ρ * α :=
    (mul_bigLipClosedBall_le_mul_bigLipBall f x hρ₁ hρ₁ρ).trans (by gcongr)
  have hsplit : ENNReal.ofReal ρ = ENNReal.ofReal ρ₁ + ENNReal.ofReal step := by
    rw [← ENNReal.ofReal_add hρ₁.le hstep_pos.le]
  rw [hsplit, add_mul] at h1
  have h2 : diff ≤ ENNReal.ofReal step * α := tsub_le_iff_left.2 h1
  have hstep_le : step ≤ diff.toReal / (2 * (α.toReal + 1)) := min_le_right _ _
  have h3 : (ENNReal.ofReal step * α).toReal < diff.toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hstep_pos.le]
    have hpos_den : 0 < 2 * (α.toReal + 1) := by positivity
    have hmul : step * (2 * (α.toReal + 1)) ≤ diff.toReal := (le_div_iff₀ hpos_den).1 hstep_le
    nlinarith [ENNReal.toReal_pos hdiff_pos.ne' hdiff_ne_top]
  exact not_lt_of_ge
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hαtop) h2) h3

/-- Proposition 2.1 (first equality): for any point `x ∈ X^d`,
`Lip f(x) = limsup_{r → 0⁺} Lip^r f(x)`. -/
theorem bigLipDeriv_eq_limsup_ball (f : X → Y) {x : X} (_hx : x ∈ derivedSet (univ : Set X)) :
    bigLipDeriv f x = limsup (fun r : ℝ ↦ bigLipBall f x r) (𝓝[>] 0) := by
  have hbasis : (𝓝[>] (0 : ℝ)).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ Ioo 0 r) :=
    nhdsGT_basis 0
  rw [hbasis.limsup_eq_iInf_iSup]
  have hrhs : (⨅ (r : ℝ) (_ : 0 < r), ⨆ (ρ : ℝ) (_ : ρ ∈ Ioo 0 r), bigLipBall f x ρ) =
      ⨅ (r : ℝ) (_ : 0 < r), supBigLipBall f x r := by
    refine iInf_congr fun r ↦ iInf_congr fun _ ↦ ?_
    rw [supBigLipBall_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun ρ hρ ↦ ?_
      exact le_iSup₂_of_le ρ hρ.1 (le_iSup_of_le hρ.2 le_rfl)
    · refine iSup₂_le fun ρ hρ ↦ iSup_le fun hρr ↦ ?_
      exact le_iSup₂_of_le ρ ⟨hρ, hρr⟩ le_rfl
  rw [hrhs]
  have hnhds : (𝓝[≠] x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ Metric.ball x r ∩ {x}ᶜ) :=
    Metric.nhdsWithin_basis_ball
  rw [bigLipDeriv_def, TauCeti.localLipschitzConstant_def, hnhds.limsup_eq_iInf_iSup]
  refine iInf_congr fun r ↦ iInf_congr fun hr ↦ ?_
  rw [supBigLipBall_eq_iSup_bigLipClosedBall f x hr]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ ?_
    obtain ⟨huball, hux⟩ := hu
    have hpos : 0 < dist u x := dist_pos.2 hux
    have hltr : dist u x < r := Metric.mem_ball.1 huball
    refine le_iSup₂_of_le (dist u x) hpos (le_iSup_of_le hltr ?_)
    have hucl : u ∈ Metric.closedBall x (dist u x) := Metric.mem_closedBall.2 le_rfl
    refine le_iSup₂_of_le u hucl ?_
    rw [edist_dist, edist_dist]
  · refine iSup₂_le fun ρ hρ ↦ iSup_le fun hρr ↦ ?_
    refine (bigLipClosedBall_le_iSup_edist_div f x ρ).trans ?_
    refine iSup₂_le fun u hu0 ↦ iSup_le fun huρ ↦ ?_
    have huball : u ∈ Metric.ball x r := Metric.mem_ball.2 (huρ.trans_lt hρr)
    have hux : u ≠ x := dist_pos.1 hu0
    exact le_iSup₂_of_le u ⟨huball, hux⟩ le_rfl

/-- Proposition 2.1 (second equality): for any point `x ∈ X^d`,
`Lip f(x) = limsup_{r → 0⁺} Lip_+^r f(x)`. -/
theorem bigLipDeriv_eq_limsup_closedBall (f : X → Y) {x : X} (hx : x ∈ derivedSet (univ : Set X)) :
    bigLipDeriv f x = limsup (fun r : ℝ ↦ bigLipClosedBall f x r) (𝓝[>] 0) := by
  rw [bigLipDeriv_eq_limsup_ball f hx]
  have hbasis : (𝓝[>] (0 : ℝ)).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ Ioo 0 r) :=
    nhdsGT_basis 0
  rw [hbasis.limsup_eq_iInf_iSup, hbasis.limsup_eq_iInf_iSup]
  refine iInf_congr fun r ↦ iInf_congr fun hr ↦ ?_
  have hlhs : (⨆ (ρ : ℝ) (_ : ρ ∈ Ioo 0 r), bigLipBall f x ρ) = supBigLipBall f x r := by
    rw [supBigLipBall_def]
    refine le_antisymm ?_ ?_
    · exact iSup₂_le fun ρ hρ ↦ le_iSup₂_of_le ρ hρ.1 (le_iSup_of_le hρ.2 le_rfl)
    · exact iSup₂_le fun ρ hρ ↦ iSup_le fun hρr ↦ le_iSup₂_of_le ρ ⟨hρ, hρr⟩ le_rfl
  rw [hlhs, supBigLipBall_eq_iSup_bigLipClosedBall f x hr]
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun ρ hρ ↦ iSup_le fun hρr ↦ le_iSup₂_of_le ρ ⟨hρ, hρr⟩ le_rfl
  · exact iSup₂_le fun ρ hρ ↦ le_iSup₂_of_le ρ hρ.1 (le_iSup_of_le hρ.2 le_rfl)

/-! ### Monotonicity and comparison inequalities (Equations 3–7) -/

/-- Equation (3a): `Lip_r f(x)` is monotone increasing in `r > 0`. -/
theorem supBigLipBall_mono (f : X → Y) (x : X) {r r' : ℝ} (hrr' : r ≤ r') :
    supBigLipBall f x r ≤ supBigLipBall f x r' := by
  refine iSup₂_le fun ρ hρ ↦ iSup_le fun hρr ↦ ?_
  exact le_iSup₂_of_le ρ hρ (le_iSup_of_le (hρr.trans_le hrr') le_rfl)

/-- Equation (3b): `lip_r f(x)` is antitone in `r > 0`. -/
theorem infBigLipBall_anti (f : X → Y) (x : X) {r r' : ℝ} (hrr' : r ≤ r') :
    infBigLipBall f x r' ≤ infBigLipBall f x r := by
  refine le_iInf₂ fun ρ hρ ↦ le_iInf fun hρr ↦ ?_
  exact iInf₂_le_of_le ρ hρ (iInf_le_of_le (hρr.trans_le hrr') le_rfl)

/-- Equation (4a): `Lip f(x) = inf_{r > 0} Lip_r f(x)`. -/
theorem bigLipDeriv_eq_iInf_supBigLipBall (f : X → Y) (x : X) :
    bigLipDeriv f x = ⨅ (r : ℝ) (_ : 0 < r), supBigLipBall f x r := by
  by_cases hx : x ∈ derivedSet (univ : Set X)
  · rw [bigLipDeriv_eq_limsup_ball f hx]
    have hbasis : (𝓝[>] (0 : ℝ)).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ Ioo 0 r) :=
      nhdsGT_basis 0
    rw [hbasis.limsup_eq_iInf_iSup]
    refine iInf_congr fun r ↦ iInf_congr fun _ ↦ ?_
    rw [supBigLipBall_def]
    refine le_antisymm ?_ ?_
    · exact iSup₂_le fun ρ hρ ↦ le_iSup₂_of_le ρ hρ.1 (le_iSup_of_le hρ.2 le_rfl)
    · exact iSup₂_le fun ρ hρ ↦ iSup_le fun hρr ↦ le_iSup₂_of_le ρ ⟨hρ, hρr⟩ le_rfl
  · rw [bigLipDeriv_eq_zero_of_notMem_derivedSet f hx]
    rw [mem_derivedSet_univ_iff, not_neBot] at hx
    have hx' : ({x} : Set X) ∈ 𝓝 x := by
      have hempty : (∅ : Set X) ∈ 𝓝[≠] x := hx ▸ Filter.mem_bot
      simpa [nhdsWithin, Filter.mem_inf_principal] using hempty
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hx'
    refine le_antisymm zero_le ?_
    refine iInf₂_le_of_le δ hδ ?_
    simp only [supBigLipBall, bigLipBall, iSup_le_iff]
    intro ρ _ hρδ u hu
    have hux : u = x := hsub (Metric.ball_subset_ball hρδ.le hu)
    simp [hux]

/-- Equation (4b): `Lip_r f(x) → Lip f(x)` as `r → 0⁺`. -/
theorem bigLipDeriv_tendsto_supBigLipBall (f : X → Y) (x : X) :
    Tendsto (fun r : ℝ ↦ supBigLipBall f x r) (𝓝[>] 0) (𝓝 (bigLipDeriv f x)) := by
  rw [bigLipDeriv_eq_iInf_supBigLipBall, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact ha.trans_le (iInf₂_le_of_le r hr le_rfl)
  · obtain ⟨r₀, h1⟩ := iInf_lt_iff.1 ha
    obtain ⟨hr₀, hlt⟩ := iInf_lt_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact (supBigLipBall_mono f x hr.2.le).trans_lt hlt

/-- Equation (5a): `lip f(x) = sup_{r > 0} lip_r f(x)`. -/
theorem littleLipDeriv_eq_iSup_infBigLipBall (f : X → Y) (x : X) :
    littleLipDeriv f x = ⨆ (r : ℝ) (_ : 0 < r), infBigLipBall f x r := by
  have hbasis : (𝓝[>] (0 : ℝ)).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ Ioo 0 r) :=
    nhdsGT_basis 0
  rw [littleLipDeriv_eq_liminf, hbasis.liminf_eq_iSup_iInf]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  rw [infBigLipBall_def]
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun ρ hρ ↦ le_iInf fun hρr ↦ iInf₂_le_of_le ρ ⟨hρ, hρr⟩ le_rfl
  · exact le_iInf₂ fun ρ hρ ↦ iInf₂_le_of_le ρ hρ.1 (iInf_le_of_le hρ.2 le_rfl)

/-- Equation (5b): `lip_r f(x) → lip f(x)` as `r → 0⁺`. -/
theorem littleLipDeriv_tendsto_infBigLipBall (f : X → Y) (x : X) :
    Tendsto (fun r : ℝ ↦ infBigLipBall f x r) (𝓝[>] 0) (𝓝 (littleLipDeriv f x)) := by
  rw [littleLipDeriv_eq_iSup_infBigLipBall, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨r₀, h1⟩ := lt_iSup_iff.1 ha
    obtain ⟨hr₀, hlt⟩ := lt_iSup_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact hlt.trans_le (infBigLipBall_anti f x hr.2.le)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (le_iSup₂_of_le r hr le_rfl).trans_lt ha

/-- Equation (6a): `lip_r f(x) ≤ Lip_r f(x)` for any `r > 0`. -/
theorem infBigLipBall_le_supBigLipBall (f : X → Y) (x : X) {r : ℝ} (hr : 0 < r) :
    infBigLipBall f x r ≤ supBigLipBall f x r := by
  obtain ⟨ρ, hρ0, hρr⟩ := exists_between hr
  exact (iInf₂_le_of_le ρ hρ0 (iInf_le_of_le hρr le_rfl)).trans
    (le_iSup₂_of_le ρ hρ0 (le_iSup_of_le hρr le_rfl))

/-- Equation (6b): `Lip_r f(x) ≤ 𝕃ip^r f(x)` for any `r > 0`. -/
theorem supBigLipBall_le_localLipBall (f : X → Y) (x : X) (r : ℝ) :
    supBigLipBall f x r ≤ localLipBall f x r := by
  refine iSup₂_le fun ρ hρ ↦ iSup_le fun hρr ↦ iSup₂_le fun u hu ↦ ?_
  by_cases hux : u = x
  · subst hux; simp
  · have huball : u ∈ Metric.ball x r := Metric.ball_subset_ball hρr.le hu
    have hxball : x ∈ Metric.ball x r := Metric.mem_ball_self (hρ.trans hρr)
    have hρle : edist u x ≤ ENNReal.ofReal ρ := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.1 hu).le
    refine (ENNReal.div_le_div_left hρle _).trans ?_
    exact le_iSup₂_of_le u huball (le_iSup₂_of_le x hxball (le_iSup_of_le hux le_rfl))

/-- Equation (7a): `lip f(x) ≤ Lip f(x)`. -/
theorem littleLipDeriv_le_bigLipDeriv (f : X → Y) (x : X) :
    littleLipDeriv f x ≤ bigLipDeriv f x := by
  rw [littleLipDeriv_eq_iSup_infBigLipBall, bigLipDeriv_eq_iInf_supBigLipBall]
  refine iSup₂_le fun r₁ hr₁ ↦ le_iInf₂ fun r₂ hr₂ ↦ ?_
  have hpos : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  exact (infBigLipBall_anti f x (min_le_left r₁ r₂)).trans
    ((infBigLipBall_le_supBigLipBall f x hpos).trans
      (supBigLipBall_mono f x (min_le_right r₁ r₂)))

/-- Equation (7b): `Lip f(x) ≤ 𝕃ip f(x)`. -/
theorem bigLipDeriv_le_localLipDeriv (f : X → Y) (x : X) :
    bigLipDeriv f x ≤ localLipDeriv f x := by
  rw [bigLipDeriv_eq_iInf_supBigLipBall, localLipDeriv_eq_iInf]
  exact iInf₂_mono fun r _ ↦ supBigLipBall_le_localLipBall f x r

/-! ### Regularity classes and infinite-derivative sets (Definition 2 & Proposition 2.2) -/

/-- A function `f : X → Y` is `γ`-Lipschitz if `‖f‖_lip ≤ γ`. -/
@[nolint defsWithUnderscore]
def IsGammaLipschitz (γ : ℝ≥0∞) (f : X → Y) : Prop :=
  lipschitzConst f ≤ γ

/-- A function `f : X → Y` is Lipschitz if `‖f‖_lip < ∞`. -/
@[nolint defsWithUnderscore]
def IsGlobalLipschitz (f : X → Y) : Prop :=
  lipschitzConst f < ⊤

/-- A function `f : X → Y` is locally Lipschitz if `𝕃ip f(x) < ∞` everywhere. -/
@[nolint defsWithUnderscore]
def IsLocallyLipschitzDeriv (f : X → Y) : Prop :=
  ∀ x : X, localLipDeriv f x < ⊤

/-- A function `f : X → Y` is pointwise Lipschitz if `Lip f(x) < ∞` everywhere. -/
@[nolint defsWithUnderscore]
def IsPointwiseLipschitz (f : X → Y) : Prop :=
  ∀ x : X, bigLipDeriv f x < ⊤

/-- A function `f : X → Y` is weakly pointwise Lipschitz if `lip f(x) < ∞` everywhere. -/
@[nolint defsWithUnderscore]
def IsWeaklyPointwiseLipschitz (f : X → Y) : Prop :=
  ∀ x : X, littleLipDeriv f x < ⊤

/-- The set `𝕃(f) = {x ∈ X : 𝕃ip f(x) < ∞}` of points of local Lipschitz continuity. -/
@[nolint defsWithUnderscore]
def localLipFiniteSet (f : X → Y) : Set X :=
  {x : X | localLipDeriv f x < ⊤}

/-- The set `𝕃^∞(f) = {x ∈ X : 𝕃ip f(x) = ∞}` where the local Lipschitz derivative is infinite. -/
@[nolint defsWithUnderscore]
def localLipInfiniteSet (f : X → Y) : Set X :=
  {x : X | localLipDeriv f x = ⊤}

/-- The set `L(f) = {x ∈ X : Lip f(x) < ∞}` of points of pointwise Lipschitz continuity. -/
@[nolint defsWithUnderscore]
def bigLipFiniteSet (f : X → Y) : Set X :=
  {x : X | bigLipDeriv f x < ⊤}

/-- The set `L^∞(f) = {x ∈ X : Lip f(x) = ∞}` where the big Lipschitz derivative is infinite. -/
@[nolint defsWithUnderscore]
def bigLipInfiniteSet (f : X → Y) : Set X :=
  {x : X | bigLipDeriv f x = ⊤}

/-- The set `ℓ(f) = {x ∈ X : lip f(x) < ∞}` of points of weak pointwise Lipschitz continuity. -/
@[nolint defsWithUnderscore]
def littleLipFiniteSet (f : X → Y) : Set X :=
  {x : X | littleLipDeriv f x < ⊤}

/-- The set `ℓ^∞(f) = {x ∈ X : lip f(x) = ∞}` where the little Lipschitz derivative is infinite. -/
@[nolint defsWithUnderscore]
def littleLipInfiniteSet (f : X → Y) : Set X :=
  {x : X | littleLipDeriv f x = ⊤}

@[simp]
theorem isGammaLipschitz_iff {γ : ℝ≥0∞} {f : X → Y} :
    IsGammaLipschitz γ f ↔ lipschitzConst f ≤ γ := Iff.rfl

@[simp]
theorem isGlobalLipschitz_iff {f : X → Y} :
    IsGlobalLipschitz f ↔ lipschitzConst f < ⊤ := Iff.rfl

@[simp]
theorem isLocallyLipschitzDeriv_iff {f : X → Y} :
    IsLocallyLipschitzDeriv f ↔ ∀ x : X, localLipDeriv f x < ⊤ := Iff.rfl

@[simp]
theorem isPointwiseLipschitz_iff {f : X → Y} :
    IsPointwiseLipschitz f ↔ ∀ x : X, bigLipDeriv f x < ⊤ := Iff.rfl

@[simp]
theorem isWeaklyPointwiseLipschitz_iff {f : X → Y} :
    IsWeaklyPointwiseLipschitz f ↔ ∀ x : X, littleLipDeriv f x < ⊤ := Iff.rfl

@[simp]
theorem mem_localLipFiniteSet {f : X → Y} {x : X} :
    x ∈ localLipFiniteSet f ↔ localLipDeriv f x < ⊤ := Iff.rfl

@[simp]
theorem mem_localLipInfiniteSet {f : X → Y} {x : X} :
    x ∈ localLipInfiniteSet f ↔ localLipDeriv f x = ⊤ := Iff.rfl

@[simp]
theorem mem_bigLipFiniteSet {f : X → Y} {x : X} :
    x ∈ bigLipFiniteSet f ↔ bigLipDeriv f x < ⊤ := Iff.rfl

@[simp]
theorem mem_bigLipInfiniteSet {f : X → Y} {x : X} :
    x ∈ bigLipInfiniteSet f ↔ bigLipDeriv f x = ⊤ := Iff.rfl

@[simp]
theorem mem_littleLipFiniteSet {f : X → Y} {x : X} :
    x ∈ littleLipFiniteSet f ↔ littleLipDeriv f x < ⊤ := Iff.rfl

@[simp]
theorem mem_littleLipInfiniteSet {f : X → Y} {x : X} :
    x ∈ littleLipInfiniteSet f ↔ littleLipDeriv f x = ⊤ := Iff.rfl

@[simp]
theorem compl_localLipFiniteSet (f : X → Y) :
    (localLipFiniteSet f)ᶜ = localLipInfiniteSet f := by
  ext x
  simp [lt_top_iff_ne_top]

@[simp]
theorem compl_bigLipFiniteSet (f : X → Y) :
    (bigLipFiniteSet f)ᶜ = bigLipInfiniteSet f := by
  ext x
  simp [lt_top_iff_ne_top]

@[simp]
theorem compl_littleLipFiniteSet (f : X → Y) :
    (littleLipFiniteSet f)ᶜ = littleLipInfiniteSet f := by
  ext x
  simp [lt_top_iff_ne_top]

/-- Proposition 2.2 (part 1): `𝕃(f) ⊆ L(f)`. -/
theorem localLipFiniteSet_subset_bigLipFiniteSet (f : X → Y) :
    localLipFiniteSet f ⊆ bigLipFiniteSet f :=
  fun x hx ↦ (bigLipDeriv_le_localLipDeriv f x).trans_lt hx

/-- Proposition 2.2 (part 2): `L(f) ⊆ ℓ(f)`. -/
theorem bigLipFiniteSet_subset_littleLipFiniteSet (f : X → Y) :
    bigLipFiniteSet f ⊆ littleLipFiniteSet f :=
  fun x hx ↦ (littleLipDeriv_le_bigLipDeriv f x).trans_lt hx

/-- Proposition 2.2 (part 3): `ℓ^∞(f) ⊆ L^∞(f)`. -/
theorem littleLipInfiniteSet_subset_bigLipInfiniteSet (f : X → Y) :
    littleLipInfiniteSet f ⊆ bigLipInfiniteSet f := by
  rw [← compl_littleLipFiniteSet, ← compl_bigLipFiniteSet]
  exact compl_subset_compl.2 (bigLipFiniteSet_subset_littleLipFiniteSet f)

/-- Proposition 2.2 (part 4): `L^∞(f) ⊆ 𝕃^∞(f)`. -/
theorem bigLipInfiniteSet_subset_localLipInfiniteSet (f : X → Y) :
    bigLipInfiniteSet f ⊆ localLipInfiniteSet f := by
  rw [← compl_bigLipFiniteSet, ← compl_localLipFiniteSet]
  exact compl_subset_compl.2 (localLipFiniteSet_subset_bigLipFiniteSet f)

/-- Equivalence between `IsGammaLipschitz (ENNReal.ofReal K) f` and Mathlib's `LipschitzWith K f`
for `K : ℝ≥0`. -/
theorem isGammaLipschitz_coe_iff_lipschitzWith {K : ℝ≥0} {f : X → Y} :
    IsGammaLipschitz (K : ℝ≥0∞) f ↔ LipschitzWith K f := by
  simp only [IsGammaLipschitz, lipschitzConst_def, iSup_le_iff, LipschitzWith]
  constructor
  · intro h u v
    by_cases huv : u = v
    · subst huv; simp
    · exact (ENNReal.div_le_iff_le_mul (Or.inl (by simp [edist_eq_zero, huv]))
        (Or.inl (edist_ne_top u v))).1 (h u v huv)
  · intro h u v huv
    exact (ENNReal.div_le_iff_le_mul (Or.inl (by simp [edist_eq_zero, huv]))
      (Or.inl (edist_ne_top u v))).2 (h u v)

/-- Any constant map has Lipschitz constant `0`. -/
@[simp]
theorem lipschitzConst_const (y : Y) : lipschitzConst (fun _ : X ↦ y) = 0 := by
  simp [lipschitzConst_def]

/-- A function with Lipschitz constant `0` is constant. -/
theorem eq_const_of_lipschitzConst_eq_zero {f : X → Y} (hf : lipschitzConst f = 0)
    (x y : X) : f x = f y := by
  by_cases hxy : x = y
  · exact congrArg f hxy
  · have hle : edist (f x) (f y) / edist x y ≤ 0 := by
      rw [← hf, lipschitzConst_def]
      exact le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl)
    have hdiv0 : edist (f x) (f y) / edist x y = 0 := nonpos_iff_eq_zero.1 hle
    have h0 : edist (f x) (f y) = 0 := by
      rcases ENNReal.div_eq_zero_iff.1 hdiv0 with h | h
      · exact h
      · exact absurd h (edist_ne_top x y)
    exact edist_eq_zero.1 h0

end Papers.arxiv_2406_05684
