module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Properties of some dynamical systems for three collapsing inelastic particles",
   arXiv:2403.16905, https://arxiv.org/abs/2403.16905, DOI:
   https://doi.org/10.1016/j.physd.2024.134477. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16905.ReducedMappings

/-!
# Derivation of the Low-Energy Limit Mapping

This module formalizes Section 5.1 of Théophile Dolmaire and Juan J. L. Velázquez, *Properties of
some dynamical systems for three collapsing inelastic particles* (`arXiv:2403.16905v1`), proved
under standard Lean axioms. Keeping the tangential energy ratio $T = b / a > 0$ fixed and sending
$b \to 0^+$ with $a = b / T$, the leading-order one-collision and two-collision mappings converge
pointwise to a triangular rational system whose non-dimensional form $(X, Y) = (\varphi_1 / \alpha,
\varphi_2)$ decouples the first coordinate from the second.

## Main declarations

* `Papers.arxiv_2403_16905.lowEnergyDimMap`: dimensional low-energy limit mapping in
  $(\varphi_1, \varphi_2)$ coordinates.
* `Papers.arxiv_2403_16905.tendsto_oneCollisionMap_lowEnergy`,
  `Papers.arxiv_2403_16905.tendsto_twoCollisionMap_lowEnergy`: pointwise convergence of
  `oneCollisionMap` and `twoCollisionMap` as $b \to 0^+$ with $a = b / T$ ($T > 0$ fixed).
* `Papers.arxiv_2403_16905.lowEnergyFstMap`,
  `Papers.arxiv_2403_16905.lowEnergyMap`,
  `Papers.arxiv_2403_16905.lowEnergyDimMap_eq_scale_lowEnergyMap`: non-dimensional low-energy
  limit mapping $(X, Y) \mapsto (X', Y')$ and exact rescaling conjugacy with `lowEnergyDimMap`.

## Source correspondence

* Section 5.1 (`Article_formel.tex:1309-1373`), equations `\label{EQUATSS4.3IteraBasseEnerg}` and
  Definition 6: `lowEnergyDimMap`,
  `tendsto_oneCollisionMap_lowEnergy`, `tendsto_twoCollisionMap_lowEnergy`, `lowEnergyFstMap`,
  `lowEnergyMap`, `lowEnergyDimMap_eq_scale_lowEnergyMap`.
-/

public section

namespace Papers.arxiv_2403_16905

/-! ### Dimensional and non-dimensional low-energy mappings -/

/-- Dimensional low-energy limit mapping `(φ₁, φ₂) ↦ (φ₁'', φ₂'')` obtained formally and pointwise
from `twoCollisionMap r (b / T) b θ` as `b → 0⁺` with fixed `T > 0` and `α = reducedAlpha r θ`. -/
noncomputable def lowEnergyDimMap (r α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (r * (α - p.1) / (α * (α - p.1) - r),
    r * p.1 * p.2 / ((α - p.1) * (α * (α - p.1) - r) ^ 2))

theorem lowEnergyDimMap_def :
    lowEnergyDimMap = fun r α p ↦
      (r * (α - p.1) / (α * (α - p.1) - r),
        r * p.1 * p.2 / ((α - p.1) * (α * (α - p.1) - r) ^ 2)) := by
  rfl

theorem lowEnergyDimMap_fst (r α : ℝ) (p : ℝ × ℝ) :
    (lowEnergyDimMap r α p).1 = r * (α - p.1) / (α * (α - p.1) - r) := by rfl

theorem lowEnergyDimMap_snd (r α : ℝ) (p : ℝ × ℝ) :
    (lowEnergyDimMap r α p).2 = r * p.1 * p.2 / ((α - p.1) * (α * (α - p.1) - r) ^ 2) := by rfl

private theorem tendsto_one_sub_sqrt_div_lowEnergy (c : ℝ)
    {y : ℝ → ℝ} {y₀ : ℝ} (hc : c ≠ 0)
    (hy : Filter.Tendsto y (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀)) :
    Filter.Tendsto
      (fun b ↦ (1 - Real.sqrt (1 - 2 * (c * b) * y b)) / (c * b))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) := by
  have hb0 : Filter.Tendsto (fun b : ℝ ↦ b) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hprod : Filter.Tendsto (fun b ↦ 2 * (c * b) * y b) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((hb0.const_mul c).const_mul 2).mul hy
  have hrad : Filter.Tendsto (fun b ↦ 1 - 2 * (c * b) * y b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using hprod.const_sub 1
  have hsqrt : Filter.Tendsto (fun b ↦ Real.sqrt (1 - 2 * (c * b) * y b))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    (Real.continuous_sqrt.tendsto' 1 1 Real.sqrt_one).comp hrad
  have hquot : Filter.Tendsto
      (fun b ↦ 2 * y b / (1 + Real.sqrt (1 - 2 * (c * b) * y b)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds y₀) := by
    have hnum : Filter.Tendsto (fun b ↦ 2 * y b) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * y₀)) :=
      hy.const_mul 2
    have hden : Filter.Tendsto (fun b ↦ 1 + Real.sqrt (1 - 2 * (c * b) * y b))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      simpa [one_add_one_eq_two] using hsqrt.const_add 1
    simpa [Pi.div_def] using hnum.div hden two_ne_zero
  refine hquot.congr' ?_
  have hev_pos : ∀ᶠ b in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < 1 - 2 * (c * b) * y b :=
    hrad.eventually (Ioi_mem_nhds zero_lt_one)
  have hev_b : ∀ᶠ b in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < b :=
    eventually_mem_nhdsWithin
  filter_upwards [hev_pos, hev_b] with b hpos hb
  have hcb : c * b ≠ 0 := mul_ne_zero hc hb.ne'
  set s := Real.sqrt (1 - 2 * (c * b) * y b)
  have hs_pos : 0 < 1 + s := by linarith [Real.sqrt_nonneg (1 - 2 * (c * b) * y b)]
  have hsq : s ^ 2 = 1 - 2 * (c * b) * y b := Real.sq_sqrt hpos.le
  have hmul : (1 - s) * (1 + s) = 2 * (c * b) * y b := by linear_combination -hsq
  field_simp [hcb, hs_pos.ne']
  linear_combination -hmul

/-- Pointwise low-energy limit (`b → 0⁺` with fixed `T > 0` and `a = b / T`) of the leading-order
one-collision mapping `oneCollisionMap r (b / T) b θ p`. -/
theorem tendsto_oneCollisionMap_lowEnergy {r T θ : ℝ} {p : ℝ × ℝ}
    (hT : 0 < T) (hden : reducedAlpha r θ - p.1 ≠ 0) :
    let α := reducedAlpha r θ
    Filter.Tendsto (fun b ↦ oneCollisionMap r (b / T) b θ p)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (r / (α - p.1), p.1 * p.2 / (α - p.1) ^ 2)) := by
  intro α
  have hb0 : Filter.Tendsto (fun b : ℝ ↦ b) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Filter.Tendsto (fun b ↦ Real.sqrt (1 - 2 * b * p.2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hrad : Filter.Tendsto (fun b ↦ 1 - 2 * b * p.2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hmul : Filter.Tendsto (fun b ↦ 2 * b * p.2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (hb0.const_mul 2).mul_const p.2
      simpa using hmul.const_sub 1
    exact (Real.continuous_sqrt.tendsto' 1 1 Real.sqrt_one).comp hrad
  have hD_lim : Filter.Tendsto (fun b ↦ (α + 1 / T) * Real.sqrt (1 - 2 * b * p.2) - p.1 - 1 / T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (α - p.1)) := by
    have h1 := (hs.const_mul (α + 1 / T)).sub (tendsto_const_nhds (x := p.1))
    have h2 := h1.sub (tendsto_const_nhds (x := 1 / T))
    convert h2 using 2
    ring
  have hD : Filter.Tendsto (fun b ↦ oneCollisionDenom r (b / T) b θ p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (α - p.1)) := by
    refine hD_lim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with b (hb : 0 < b)
    rw [oneCollisionDenom_eq]
    have hratio : b / (b / T) = T := by field_simp [hb.ne', hT.ne']
    rw [hratio]
  have hfst : Filter.Tendsto (fun b ↦ (oneCollisionMap r (b / T) b θ p).1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (r / (α - p.1))) := by
    have hnum : Filter.Tendsto (fun b ↦ r * Real.sqrt (1 - 2 * b * p.2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds r) := by
      simpa using hs.const_mul r
    simpa only [oneCollisionMap_fst, Pi.div_def] using hnum.div hD hden
  have hq : Filter.Tendsto (fun b ↦ (1 - Real.sqrt (1 - 2 * b * p.2)) / b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds p.2) := by
    simpa using tendsto_one_sub_sqrt_div_lowEnergy 1 one_ne_zero
      (tendsto_const_nhds (x := p.2))
  have hsnd_lim : Filter.Tendsto
      (fun b ↦ (1 - Real.sqrt (1 - 2 * b * p.2)) / b *
        (p.1 + 1 / (2 * T) * (1 - Real.sqrt (1 - 2 * b * p.2))) /
        (oneCollisionDenom r (b / T) b θ p) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p.1 * p.2 / (α - p.1) ^ 2)) := by
    have h1sub : Filter.Tendsto (fun b ↦ 1 - Real.sqrt (1 - 2 * b * p.2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hs.const_sub 1
    have hmid : Filter.Tendsto
        (fun b ↦ p.1 + 1 / (2 * T) * (1 - Real.sqrt (1 - 2 * b * p.2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds p.1) := by
      simpa using (h1sub.const_mul (1 / (2 * T))).const_add p.1
    have hnum := hq.mul hmid
    have hden2 := hD.pow 2
    have hdiv := hnum.div hden2 (pow_ne_zero 2 hden)
    have hlim : p.2 * p.1 / (α - p.1) ^ 2 = p.1 * p.2 / (α - p.1) ^ 2 := by ring
    exact hlim ▸ hdiv
  have hsnd : Filter.Tendsto (fun b ↦ (oneCollisionMap r (b / T) b θ p).2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p.1 * p.2 / (α - p.1) ^ 2)) := by
    refine hsnd_lim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with b (hb : 0 < b)
    rw [oneCollisionMap_snd]
    have hratio : b / (b / T) = T := by field_simp [hb.ne', hT.ne']
    rw [hratio]
  exact hfst.prodMk_nhds hsnd

/-- Pointwise low-energy limit (`b → 0⁺` with fixed `T > 0` and `a = b / T`) of the leading-order
two-collision mapping `twoCollisionMap r (b / T) b θ p` towards `lowEnergyDimMap r α p`. -/
theorem tendsto_twoCollisionMap_lowEnergy {r T θ : ℝ} {p : ℝ × ℝ}
    (hT : 0 < T) (hden₁ : reducedAlpha r θ - p.1 ≠ 0)
    (hden₂ : reducedAlpha r θ * (reducedAlpha r θ - p.1) - r ≠ 0) :
    let α := reducedAlpha r θ
    Filter.Tendsto (fun b ↦ twoCollisionMap r (b / T) b θ p)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (lowEnergyDimMap r α p)) := by
  intro α
  have hden₁' : α - p.1 ≠ 0 := hden₁
  have hden₂' : α * (α - p.1) - r ≠ 0 := hden₂
  have hp' := tendsto_oneCollisionMap_lowEnergy (r := r) (T := T) (θ := θ) (p := p) hT hden₁
  have hp'₁ : Filter.Tendsto (fun b ↦ (oneCollisionMap r (b / T) b θ p).1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (r / (α - p.1))) :=
    (continuous_fst.tendsto _).comp hp'
  have hp'₂ : Filter.Tendsto (fun b ↦ (oneCollisionMap r (b / T) b θ p).2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p.1 * p.2 / (α - p.1) ^ 2)) :=
    (continuous_snd.tendsto _).comp hp'
  have hb0 : Filter.Tendsto (fun b : ℝ ↦ b) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hs₂ : Filter.Tendsto
      (fun b ↦ Real.sqrt (1 - 2 * (b / T) * (oneCollisionMap r (b / T) b θ p).2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hrad : Filter.Tendsto
        (fun b ↦ 1 - 2 * (b / T) * (oneCollisionMap r (b / T) b θ p).2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hmul : Filter.Tendsto
          (fun b ↦ 2 * (b / T) * (oneCollisionMap r (b / T) b θ p).2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((hb0.div_const T).const_mul 2).mul hp'₂
      simpa using hmul.const_sub 1
    exact (Real.continuous_sqrt.tendsto' 1 1 Real.sqrt_one).comp hrad
  set D₂_lim := (α * (α - p.1) - r) / (α - p.1)
  have hD₂_ne : D₂_lim ≠ 0 := div_ne_zero hden₂' hden₁'
  have hD₂_aux : Filter.Tendsto
      (fun b ↦ (α + T) * Real.sqrt (1 - 2 * (b / T) * (oneCollisionMap r (b / T) b θ p).2) -
        (oneCollisionMap r (b / T) b θ p).1 - T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds D₂_lim) := by
    have h1 := (hs₂.const_mul (α + T)).sub hp'₁
    have h2 := h1.sub (tendsto_const_nhds (x := T))
    have hlim : (α + T) * 1 - r / (α - p.1) - T = D₂_lim := by
      dsimp only [D₂_lim]
      field_simp [hden₁']
      ring
    exact hlim ▸ h2
  have hD₂ : Filter.Tendsto
      (fun b ↦ oneCollisionDenom r b (b / T) θ (oneCollisionMap r (b / T) b θ p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds D₂_lim) := by
    refine hD₂_aux.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with b (hb : 0 < b)
    rw [oneCollisionDenom_eq]
    have hratio : 1 / (b / T / b) = T := by field_simp [hb.ne', hT.ne']
    rw [hratio]
  have hfst : Filter.Tendsto (fun b ↦ (twoCollisionMap r (b / T) b θ p).1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lowEnergyDimMap r α p).1) := by
    have hnum : Filter.Tendsto
        (fun b ↦ r * Real.sqrt (1 - 2 * (b / T) * (oneCollisionMap r (b / T) b θ p).2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds r) := by
      simpa using hs₂.const_mul r
    have hdiv := hnum.div hD₂ hD₂_ne
    have hlim : r / D₂_lim = (lowEnergyDimMap r α p).1 := by
      rw [lowEnergyDimMap_fst]
      dsimp only [D₂_lim]
      field_simp [hden₁', hden₂']
    refine (hlim ▸ hdiv).congr' ?_
    filter_upwards with b
    simp [twoCollisionMap_apply, oneCollisionMap_fst]
  have hq₂ : Filter.Tendsto
      (fun b ↦ (1 - Real.sqrt (1 - 2 * (b / T) * (oneCollisionMap r (b / T) b θ p).2)) / (b / T))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p.1 * p.2 / (α - p.1) ^ 2)) := by
    have hc : T⁻¹ ≠ 0 := inv_ne_zero hT.ne'
    have h := tendsto_one_sub_sqrt_div_lowEnergy T⁻¹ hc hp'₂
    simpa [div_eq_inv_mul] using h
  have hsnd_aux : Filter.Tendsto
      (fun b ↦
        (1 - Real.sqrt (1 - 2 * (b / T) * (oneCollisionMap r (b / T) b θ p).2)) / (b / T) *
          ((oneCollisionMap r (b / T) b θ p).1 + T / 2 *
            (1 - Real.sqrt (1 - 2 * (b / T) * (oneCollisionMap r (b / T) b θ p).2))) /
          (oneCollisionDenom r b (b / T) θ (oneCollisionMap r (b / T) b θ p)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lowEnergyDimMap r α p).2) := by
    have h1sub : Filter.Tendsto
        (fun b ↦ 1 - Real.sqrt (1 - 2 * (b / T) * (oneCollisionMap r (b / T) b θ p).2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hs₂.const_sub 1
    have hmid : Filter.Tendsto
        (fun b ↦ (oneCollisionMap r (b / T) b θ p).1 + T / 2 *
          (1 - Real.sqrt (1 - 2 * (b / T) * (oneCollisionMap r (b / T) b θ p).2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (r / (α - p.1))) := by
      simpa using hp'₁.add (h1sub.const_mul (T / 2))
    have hdiv := (hq₂.mul hmid).div (hD₂.pow 2) (pow_ne_zero 2 hD₂_ne)
    have hlim : p.1 * p.2 / (α - p.1) ^ 2 * (r / (α - p.1)) / D₂_lim ^ 2 =
        (lowEnergyDimMap r α p).2 := by
      rw [lowEnergyDimMap_snd]
      dsimp only [D₂_lim]
      field_simp [hden₁', hden₂']
    exact hlim ▸ hdiv
  have hsnd : Filter.Tendsto (fun b ↦ (twoCollisionMap r (b / T) b θ p).2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lowEnergyDimMap r α p).2) := by
    refine hsnd_aux.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with b (hb : 0 < b)
    symm
    rw [twoCollisionMap_apply, oneCollisionMap_snd (r := r) (a := b) (b := b / T)]
    have hratio : 1 / (2 * (b / T / b)) = T / 2 := by field_simp [hb.ne', hT.ne']
    rw [hratio]
  exact hfst.prodMk_nhds hsnd

/-- Decoupled one-dimensional map `X ↦ R (1 - X) / (1 - X - R)` governing the first coordinate of
the non-dimensional low-energy mapping. -/
noncomputable def lowEnergyFstMap (R x : ℝ) : ℝ :=
  R * (1 - x) / (1 - x - R)

theorem lowEnergyFstMap_def : lowEnergyFstMap = fun R x ↦ R * (1 - x) / (1 - x - R) := by rfl

theorem lowEnergyFstMap_apply (R x : ℝ) : lowEnergyFstMap R x = R * (1 - x) / (1 - x - R) := by rfl

/-- Non-dimensional low-energy limit mapping `(X, Y) ↦ (X', Y')` for parameters `R, α ∈ (0, 1)`. -/
noncomputable def lowEnergyMap (R α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (R * (1 - p.1) / (1 - p.1 - R),
    (R / α ^ 2) * p.1 * p.2 / ((1 - p.1) * (1 - p.1 - R) ^ 2))

theorem lowEnergyMap_def :
    lowEnergyMap = fun R α p ↦
      (R * (1 - p.1) / (1 - p.1 - R),
        (R / α ^ 2) * p.1 * p.2 / ((1 - p.1) * (1 - p.1 - R) ^ 2)) := by
  rfl

theorem lowEnergyMap_fst (R α : ℝ) (p : ℝ × ℝ) :
    (lowEnergyMap R α p).1 = lowEnergyFstMap R p.1 := by rfl

theorem lowEnergyMap_snd (R α : ℝ) (p : ℝ × ℝ) :
    (lowEnergyMap R α p).2 =
      (R / α ^ 2) * p.1 * p.2 / ((1 - p.1) * (1 - p.1 - R) ^ 2) := by rfl

@[simp, grind =]
theorem lowEnergyMap_snd_zero (R α x : ℝ) :
    lowEnergyMap R α (x, 0) = (lowEnergyFstMap R x, 0) := by
  ext <;> simp [lowEnergyMap_fst, lowEnergyMap_snd]

@[simp, grind =]
theorem lowEnergyMap_iterate_fst (R α : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    ((lowEnergyMap R α)^[n] p).1 = (lowEnergyFstMap R)^[n] p.1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, ih, lowEnergyMap_fst]

/-- Rescaling `(φ₁, φ₂) = (α X, Y)` with `R = r / α²` conjugates `lowEnergyDimMap r α` to
`lowEnergyMap (r / α ^ 2) α`. -/
theorem lowEnergyDimMap_eq_scale_lowEnergyMap {r α : ℝ} (hα : α ≠ 0) (p : ℝ × ℝ) :
    lowEnergyDimMap r α (α * p.1, p.2) =
      (α * (lowEnergyMap (r / α ^ 2) α p).1, (lowEnergyMap (r / α ^ 2) α p).2) := by
  ext
  · rw [lowEnergyDimMap_fst, lowEnergyMap_fst, lowEnergyFstMap_apply]
    by_cases hden : 1 - p.1 - r / α ^ 2 = 0
    · have hden' : α * (α - α * p.1) - r = 0 := by
        have h := congr_arg (α ^ 2 * ·) hden
        field_simp [hα] at h
        linarith
      simp [hden, hden']
    · have hden' : α * (α - α * p.1) - r ≠ 0 := by
        intro h0
        apply hden
        field_simp [hα]
        linarith
      field_simp [hα, hden, hden']
  · rw [lowEnergyDimMap_snd, lowEnergyMap_snd]
    by_cases h1 : 1 - p.1 = 0
    · have h1' : α - α * p.1 = 0 := by linear_combination α * h1
      simp [h1, h1']
    · by_cases h2 : 1 - p.1 - r / α ^ 2 = 0
      · have h2' : α * (α - α * p.1) - r = 0 := by
          have h := congr_arg (α ^ 2 * ·) h2
          field_simp [hα] at h
          linarith
        simp [h2, h2']
      · have h1' : α - α * p.1 ≠ 0 := by
          intro h0
          exact h1 (mul_left_cancel₀ hα (by linarith))
        have h2' : α * (α - α * p.1) - r ≠ 0 := by
          intro h0
          apply h2
          field_simp [hα]
          linarith
        field_simp [hα, h1, h2, h1', h2']

end Papers.arxiv_2403_16905
