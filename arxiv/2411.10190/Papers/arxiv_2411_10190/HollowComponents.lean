module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Burkart, Alastair N. Fletcher, Daniel
   A. Nicks, "Interpolating quasiregular power mappings", arXiv:2411.10190,
   https://arxiv.org/abs/2411.10190, DOI: https://doi.org/10.1090/tran/9529. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quasiregular.Dynamics
public import Papers.arxiv_2411_10190.Interpolation
public import Papers.arxiv_2411_10190.Parameters

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Spherical Julia Components and Bounded Hollow Quasi-Fatou Components in $\mathbb{R}^3$

Formalizes Section 4 and Theorem 1 of Burkart, Fletcher, and Nicks
(*Interpolating quasiregular power mappings*, `arXiv:2411.10190`), gluing spatial Zorich power maps
`zorichPowerMap` and rescaled interpolations `interpMapGen` into an entire quasiregular mapping
`hollowMap h R₁ : ℝ³ → ℝ³` ($R_1 > 2$) possessing concentric spherical Julia components $\Gamma_k$
and bounded, hollow quasi-Fatou components $\Omega_k$.

- Construction & regularity (`\eqref{eq:QRDef}`, ll. 434–446): `hollowMap`, `hollowMap_eq_on_ball`,
  `hollowMap_eq_on_interp`, `hollowMap_eq_on_power`, `norm_hollowMap_two_mul_radius`,
  `lipschitzOnWith_closedBall_union_roundRing`, `locallyLipschitzOn_hollowMap`,
  `continuous_hollowMap`, `isQuasiregularOn_hollowMap`, `isQuasiregular_hollowMap`.
- Half-axis dynamics (Lemma 8, ll. 449–456): `hollowRadialMap`,
  `hollowMap_zaxis`, `bijOn_hollowRadialMap`, `hollowMapZAxisHomeomorph`,
  `hollowMap_homeomorph_zaxis`, `hollowMap_iterate_zaxis_segment`.
- Covering & nested rings (Lemmas 10–13, ll. 490–626): `hollowRingA`, `hollowRingB`, `hollowRingV`,
  `hollowMap_akcovering`, `hollowMap_bk`, `hollowMap_vk_inner`, `hollowMap_vk_outer`,
  `hollowMap_vk_covering`, `hollowGammaN`, `hollowGamma`, `roundRingModulus`,
  `hollowGammaN_eq_roundRing`, `hollowMap_iterate_gammaN`, `hollowGamma_eq_sphere`.
- Julia spheres, hollow components & Theorem 1 (ll. 103–112, 632–755): `hollowMap_blowup`,
  `hollowGamma_subset_blowupJuliaSet`, `hollowRingB_subset_quasiFatouSet`,
  `hollowGamma_connectedComponentIn_blowupJuliaSet`, `disjoint_quasiFatouComponent_hollowRingB`,
  `hollowOmega`, `isBounded_hollowOmega`, `isHollow_hollowOmega`,
  `isBoundaryComponent_hollowGamma_hollowOmega`, `isBoundaryComponent_hollowGamma_succ_hollowOmega`,
  `zaxis_mem_gamma_or_quasiFatouSet`, `thm_hollow`, `thm_hollow_nat`. Source discrepancies: None.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_10190

section PrivateHelpers

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma norm_sq_fin3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
private lemma norm_zaxis_vec {t : ℝ} (ht : 0 ≤ t) : ‖(WithLp.toLp 2 ![0, 0, t] : E3)‖ = t :=
  (sq_eq_sq₀ (norm_nonneg _) ht).mp (by rw [norm_sq_fin3]; simp)
private lemma eq_zaxis_vec {x : E3} (hx : x ∈ nonnegZAxis) : x = WithLp.toLp 2 ![0, 0, x 2] := by
  ext j; fin_cases j <;> simp [hx.1, hx.2.1]
private lemma sphere_eq_roundRing (r : ℝ) : sphere (0 : E3) r = roundRing r r := by
  ext x; simp [mem_roundRing_iff, le_antisymm_iff, and_comm]

private lemma lipschitzOnWith_congr {f g : E3 → E3} {S : Set E3} {K : ℝ≥0}
    (h : LipschitzOnWith K g S) (heq : EqOn f g S) : LipschitzOnWith K f S :=
  lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
    rw [heq hx, heq hy]; exact h.dist_le_mul x hx y hy

private lemma isPreconnected_sphere_fin3 (x₀ : E3) (r : ℝ) : IsPreconnected (sphere x₀ r) := by
  refine isPreconnected_sphere ?_ x₀ r
  rw [← Module.finrank_eq_rank ℝ E3, finrank_euclideanSpace_fin]; exact_mod_cast (by decide : 1 < 3)

private lemma isPreconnected_roundRing {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IsPreconnected (roundRing r s) := by
  have heq : (fun p : E3 × ℝ ↦ p.2 • p.1) '' (sphere (0 : E3) 1 ×ˢ Icc r s) = roundRing r s := by
    ext x; simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, mem_Icc, mem_roundRing_iff,
      Prod.exists]
    refine ⟨fun ⟨u, t, ⟨hu, ht1, ht2⟩, hxu⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    · rw [← hxu, norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans_le ht1), hu, mul_one]
      exact ⟨ht1, ht2⟩
    · have hnx : 0 < ‖x‖ := hr.trans_le hx1
      exact ⟨‖x‖⁻¹ • x, ‖x‖, ⟨by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnx,
        inv_mul_cancel₀ hnx.ne'], hx1, hx2⟩, smul_inv_smul₀ hnx.ne' x⟩
  exact heq ▸ ((isPreconnected_sphere_fin3 0 1).prod isPreconnected_Icc).image _
    (continuous_snd.smul continuous_fst).continuousOn

private lemma frontier_interior_roundRing_subset {r s : ℝ} (hr : 0 < r) :
    frontier (interior (roundRing r s)) ⊆ sphere 0 r ∪ sphere 0 s := fun x ⟨hx_cl, hx_nint⟩ ↦ by
  rw [interior_interior, interior_roundRing hr] at hx_nint
  have hx_rr := (isClosed_roundRing r s).closure_subset_iff.mpr interior_subset hx_cl
  rw [mem_roundRing_iff] at hx_rr; simp only [mem_union, mem_sphere_zero_iff_norm]
  exact hx_rr.1.eq_or_lt.elim (Or.inl ∘ Eq.symm) fun h1 ↦
    hx_rr.2.lt_or_eq.elim (fun h2 ↦ False.elim (hx_nint ⟨h1, h2⟩)) Or.inr

private lemma zorichMap_add_four_mul (h : ZorichBaseMap) (x : E3) (k l : ℤ) :
    zorichMap h (x + WithLp.toLp 2 ![4 * (k : ℝ), 4 * (l : ℝ), 0]) = zorichMap h x := by
  have hiter : ∀ v : E3, (∀ y, zorichMap h (y + v) = zorichMap h y) →
      ∀ q : ℤ, ∀ y, zorichMap h (y + (q : ℝ) • v) = zorichMap h y := fun v hp q ↦ by
    induction q using Int.induction_on with
    | zero => intro y; simp
    | succ m ih => intro y; rw [Int.cast_add, Int.cast_one, add_smul, one_smul, ← add_assoc, hp, ih]
    | pred m ih => intro y; rw [← ih y, show y + ((-m : ℤ) : ℝ) • v =
        (y + ((-m - 1 : ℤ) : ℝ) • v) + v by push_cast; module, hp]
  rw [show x + WithLp.toLp 2 ![4 * (k : ℝ), 4 * (l : ℝ), 0] =
      (x + (k : ℝ) • WithLp.toLp 2 ![4, 0, 0]) + (l : ℝ) • WithLp.toLp 2 ![0, 4, 0] by
      ext j; fin_cases j <;> simp <;> ring,
    hiter _ (zorichMap_periodic_y h), hiter _ (zorichMap_periodic_x h)]

private lemma hollowRadius_lt_succ {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n) :
    hollowRadius R₁ n < hollowRadius R₁ (n + 1) := by
  linarith [sixteen_mul_hollowRadius_lt hR₁ hn, hollowRadius_pos hR₁ n]
private lemma hollowRadius_mono {R₁ : ℝ} (hR₁ : 2 < R₁) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    hollowRadius R₁ m ≤ hollowRadius R₁ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih => exact (ih (Nat.le_add_right m d)).trans (hollowRadius_lt_succ hR₁ (by omega)).le
private lemma hollowRadius_strictMono {R₁ : ℝ} (hR₁ : 2 < R₁) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) : hollowRadius R₁ m < hollowRadius R₁ n :=
  lt_of_lt_of_le (hollowRadius_lt_succ hR₁ hm) (hollowRadius_mono hR₁ (by omega) hmn)
private lemma hollowOuterRadius_lt_succ {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n) :
    hollowOuterRadius R₁ n < hollowRadius R₁ (n + 1) := by
  linarith [(hollowOuterRadius_lt hR₁ hn).2, sixteen_mul_hollowRadius_lt hR₁ hn,
    hollowRadius_pos hR₁ n]

/-- Coercivity witness: for $R_1 > 2$ and $r \in \mathbb{R}$, some $n \ge 1$ satisfies
$r \le R_{n+1}$. -/
lemma exists_le_hollowRadius_succ {R₁ : ℝ} (hR₁ : 2 < R₁) (r : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ r ≤ hollowRadius R₁ (n + 1) := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((tendsto_hollowRadius hR₁).eventually (eventually_ge_atTop r))
  exact ⟨max 1 N, le_max_left 1 N, hN (max 1 N + 1) (by omega)⟩

private lemma find_hollowShell_spec {R₁ r : ℝ} (hR₁ : 2 < R₁) (hr : hollowRadius R₁ 1 < r) :
    let n := Nat.find (exists_le_hollowRadius_succ hR₁ r)
    1 ≤ n ∧ hollowRadius R₁ n < r ∧ r ≤ hollowRadius R₁ (n + 1) := by
  classical
  set hex := exists_le_hollowRadius_succ hR₁ r; obtain ⟨hn1, hle⟩ := Nat.find_spec hex
  refine ⟨hn1, ?_, hle⟩; rcases eq_or_lt_of_le hn1 with heq | hgt
  · rwa [← heq]
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
    exact lt_of_not_ge fun hge ↦ hmin ⟨by omega, hge⟩

private lemma find_hollowShell_eq {R₁ r : ℝ} (hR₁ : 2 < R₁) {m : ℕ} (hm : 1 ≤ m)
    (hgt : hollowRadius R₁ m < r) (hle : r ≤ hollowRadius R₁ (m + 1)) :
    Nat.find (exists_le_hollowRadius_succ hR₁ r) = m := by
  classical
  set hex := exists_le_hollowRadius_succ hR₁ r
  have hle_m : Nat.find hex ≤ m := Nat.find_min' hex ⟨hm, hle⟩
  by_contra hne; linarith [(Nat.find_spec hex).2,
    hollowRadius_mono hR₁ (by omega : 1 ≤ Nat.find hex + 1) (lt_of_le_of_ne hle_m hne)]

private lemma hollowOuterRadius_eq_mul_exp (R₁ : ℝ) (n : ℕ) :
    hollowOuterRadius R₁ n = hollowRadius R₁ n * Real.exp (1 / (hollowDeg n : ℝ)) := by
  rw [hollowOuterRadius_def, mul_comm]
private lemma interpCoeffNext_hollow (R₁ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    interpCoeffNext (hollowCoeff R₁ n) (hollowRadius R₁ n) (hollowDeg n) =
      hollowCoeff R₁ (n + 1) := by rw [interpCoeffNext_def, hollowCoeff_succ R₁ hn]
private lemma gammaRadius_pos {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    0 < gammaRadius R₁ k :=
  (mul_pos (by norm_num) (hollowRadius_pos hR₁ k)).trans (gammaRadius_mem_V hR₁ hk).1

end PrivateHelpers

/-! ### Construction of `hollowMap` and global quasiregularity -/

section HollowMapAndQuasiregularity

/-- Entire quasiregular mapping $f : \mathbb{R}^3 \to \mathbb{R}^3$ obtained for $R_1 > 2$ by
gluing `zorichPowerMap h (hollowDeg 1)` on $\overline{B(0, R_1)}$ with `interpMapGen` on
$A(R_n, S_n)$ and $c_{n+1} p_{d_{n+1}}$ on $A(S_n, R_{n+1})$ for all $n \ge 1$. -/
noncomputable def hollowMap (h : ZorichBaseMap) (R₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if hR₁ : 2 < R₁ then
    if ‖x‖ ≤ hollowRadius R₁ 1 then zorichPowerMap h (hollowDeg 1) x
    else
      let n := Nat.find (exists_le_hollowRadius_succ hR₁ ‖x‖)
      if ‖x‖ ≤ hollowOuterRadius R₁ n then
        interpMapGen h (hollowRadius R₁ n) (hollowDeg n) (hollowCoeff R₁ n) x
      else hollowCoeff R₁ (n + 1) • zorichPowerMap h (hollowDeg (n + 1)) x
  else zorichPowerMap h (hollowDeg 1) x

/-- Definitional equation for `hollowMap`. -/
lemma hollowMap_def (h : ZorichBaseMap) (R₁ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hollowMap h R₁ x =
      if hR₁ : 2 < R₁ then
        if ‖x‖ ≤ hollowRadius R₁ 1 then zorichPowerMap h (hollowDeg 1) x
        else
          let n := Nat.find (exists_le_hollowRadius_succ hR₁ ‖x‖)
          if ‖x‖ ≤ hollowOuterRadius R₁ n then
            interpMapGen h (hollowRadius R₁ n) (hollowDeg n) (hollowCoeff R₁ n) x
          else hollowCoeff R₁ (n + 1) • zorichPowerMap h (hollowDeg (n + 1)) x
      else zorichPowerMap h (hollowDeg 1) x := rfl

/-- On $\overline{B(0, R_1)}$ ($R_1 > 2$), `hollowMap h R₁` equals `zorichPowerMap h 3`. -/
theorem hollowMap_eq_on_ball (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ hollowRadius R₁ 1) :
    hollowMap h R₁ x = zorichPowerMap h (hollowDeg 1) x := by
  rw [hollowMap_def, dite_eq_left hR₁, ite_eq_left hx]

/-- On each closed interpolation ring $A(R_n, S_n)$ ($n \ge 1$, $R_1 > 2$), including both boundary
spheres, `hollowMap h R₁` agrees with `interpMapGen h R_n d_n c_n`. -/
theorem hollowMap_eq_on_interp (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ roundRing (hollowRadius R₁ n) (hollowOuterRadius R₁ n)) :
    hollowMap h R₁ x = interpMapGen h (hollowRadius R₁ n) (hollowDeg n) (hollowCoeff R₁ n) x := by
  rcases hx.1.eq_or_lt with heq | hgt
  · rw [interpMapGen_inner h (odd_hollowDeg n) (hollowRadius_pos hR₁ n) heq.symm]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [hollowMap_eq_on_ball h hR₁ heq.symm.le, hollowCoeff_one, one_smul]
    · set m := n - 1; have hm : 1 ≤ m := by omega
      have hmn : m + 1 = n := by omega
      have hnot1 : ¬ ‖x‖ ≤ hollowRadius R₁ 1 :=
        not_le.mpr (heq ▸ hollowRadius_strictMono hR₁ le_rfl hn2)
      have hfind := find_hollowShell_eq hR₁ hm (heq ▸ hmn ▸ hollowRadius_lt_succ hR₁ hm)
        (by rw [hmn, ← heq])
      have hnotS : ¬ ‖x‖ ≤ hollowOuterRadius R₁ m :=
        not_le.mpr (heq ▸ hmn ▸ hollowOuterRadius_lt_succ hR₁ hm)
      rw [hollowMap_def, dite_eq_left hR₁, ite_eq_right hnot1]; dsimp only
      rw [hfind, ite_eq_right hnotS, hmn]
  · have hnot1 : ¬ ‖x‖ ≤ hollowRadius R₁ 1 :=
      not_le.mpr ((hollowRadius_mono hR₁ le_rfl hn).trans_lt hgt)
    have hfind := find_hollowShell_eq hR₁ hn hgt (hx.2.trans (hollowOuterRadius_lt_succ hR₁ hn).le)
    rw [hollowMap_def, dite_eq_left hR₁, ite_eq_right hnot1]; dsimp only
    rw [hfind, ite_eq_left hx.2]

/-- On each closed power-map ring $A(S_n, R_{n+1})$ ($n \ge 1$, $R_1 > 2$), including both boundary
spheres, `hollowMap h R₁` agrees with $c_{n+1} \cdot p_{d_{n+1}}$. -/
theorem hollowMap_eq_on_power (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ roundRing (hollowOuterRadius R₁ n) (hollowRadius R₁ (n + 1))) :
    hollowMap h R₁ x = hollowCoeff R₁ (n + 1) • zorichPowerMap h (hollowDeg (n + 1)) x := by
  have hgt : hollowRadius R₁ n < ‖x‖ := (hollowOuterRadius_lt hR₁ hn).1.trans_le hx.1
  have hnot1 : ¬ ‖x‖ ≤ hollowRadius R₁ 1 :=
    not_le.mpr ((hollowRadius_mono hR₁ le_rfl hn).trans_lt hgt)
  have hfind := find_hollowShell_eq hR₁ hn hgt hx.2
  rcases hx.1.eq_or_lt with heq | hgtS
  · rw [hollowMap_def, dite_eq_left hR₁, ite_eq_right hnot1]; dsimp only
    rw [hfind, ite_eq_left heq.symm.le, interpMapGen_outer h (odd_hollowDeg n)
      (hollowRadius_pos hR₁ n) (heq.symm.trans (hollowOuterRadius_eq_mul_exp R₁ n)),
      interpCoeffNext_hollow R₁ hn, ← hollowDeg_succ]
  · rw [hollowMap_def, dite_eq_left hR₁, ite_eq_right hnot1]; dsimp only
    rw [hfind, ite_eq_right (not_le.mpr hgtS)]

/-- Exact norm identity $\lVert f(x) \rVert = R_{n+1}$ whenever $\lVert x \rVert = 2 R_n$
($n \ge 1$, $R_1 > 2$). -/
theorem norm_hollowMap_two_mul_radius (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ}
    (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 2 * hollowRadius R₁ n) :
    ‖hollowMap h R₁ x‖ = hollowRadius R₁ (n + 1) := by
  have hmem : x ∈ roundRing (hollowOuterRadius R₁ n) (hollowRadius R₁ (n + 1)) := by
    rw [mem_roundRing_iff, hx]
    exact ⟨by linarith [(hollowOuterRadius_lt hR₁ hn).2, hollowRadius_pos hR₁ n],
      by linarith [sixteen_mul_hollowRadius_lt hR₁ hn, hollowRadius_pos hR₁ n]⟩
  rw [hollowMap_eq_on_power h hR₁ hn hmem, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hollowCoeff_pos hR₁ (n + 1)), norm_zorichPowerMap h (odd_hollowDeg (n + 1)), hx,
    ← hollowRadius_succ R₁ hn]

/-- Spherical Lipschitz gluing lemma: if $f : \mathbb{R}^3 \to \mathbb{R}^3$ is $K_1$-Lipschitz on
$\overline{B(0, r)}$ and $K_2$-Lipschitz on $A(r, s)$ ($r \le s$), then $f$ is
$\max(K_1, K_2)$-Lipschitz on $\overline{B(0, s)}$. -/
theorem lipschitzOnWith_closedBall_union_roundRing
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r s : ℝ} {K₁ K₂ : ℝ≥0}
    (hrs : r ≤ s) (h₁ : LipschitzOnWith K₁ f (closedBall 0 r))
    (h₂ : LipschitzOnWith K₂ f (roundRing r s)) :
    LipschitzOnWith (max K₁ K₂) f (closedBall 0 s) := by
  have hcross : ∀ x y : E3, ‖x‖ ≤ r → r ≤ ‖y‖ → ‖y‖ ≤ s →
      dist (f x) (f y) ≤ (max K₁ K₂ : ℝ) * dist x y := fun x y hxr hry hys ↦ by
    let γ : ℝ → E3 := fun t ↦ (1 - t) • x + t • y
    have hγ_cont : ContinuousOn (fun t ↦ ‖γ t‖) (Icc 0 1) :=
      continuous_norm.comp_continuousOn (((continuous_const.sub continuous_id).smul
        continuous_const).add (continuous_id.smul continuous_const)).continuousOn
    obtain ⟨t, ht, hnorm_t⟩ := intermediate_value_Icc zero_le_one hγ_cont
      ⟨by simpa [γ] using hxr, by simpa [γ] using hry⟩
    set z := γ t
    have hdxz : dist x z = t * dist x y := by
      rw [dist_eq_norm, dist_eq_norm,
        show x - z = t • (x - y) by simp only [z, γ, sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hdzy : dist z y = (1 - t) * dist x y := by
      rw [dist_eq_norm, dist_eq_norm,
        show z - y = (1 - t) • (x - y) by simp only [z, γ, sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have hd1 := h₁.dist_le_mul x (mem_closedBall_zero_iff.mpr hxr) z
      (mem_closedBall_zero_iff.mpr hnorm_t.le)
    have hd2 := h₂.dist_le_mul z ⟨hnorm_t.ge, hnorm_t.le.trans hrs⟩ y ⟨hry, hys⟩
    have hK1 : (K₁ : ℝ) ≤ (max K₁ K₂ : ℝ) := mod_cast le_max_left K₁ K₂
    have hK2 : (K₂ : ℝ) ≤ (max K₁ K₂ : ℝ) := mod_cast le_max_right K₁ K₂
    calc dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
      _ ≤ (max K₁ K₂ : ℝ) * dist x z + (max K₁ K₂ : ℝ) * dist z y :=
          add_le_add (hd1.trans (mul_le_mul_of_nonneg_right hK1 dist_nonneg))
            (hd2.trans (mul_le_mul_of_nonneg_right hK2 dist_nonneg))
      _ = (max K₁ K₂ : ℝ) * dist x y := by rw [hdxz, hdzy]; ring
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  rw [mem_closedBall_zero_iff] at hx hy
  by_cases hxr : ‖x‖ ≤ r
  · exact (em (‖y‖ ≤ r)).elim
      (fun hyr ↦ (h₁.weaken (le_max_left K₁ K₂)).dist_le_mul x (mem_closedBall_zero_iff.mpr hxr)
        y (mem_closedBall_zero_iff.mpr hyr))
      (fun hyr ↦ hcross x y hxr (le_of_not_ge hyr) hy)
  · exact (em (‖y‖ ≤ r)).elim
      (fun hyr ↦ by rw [dist_comm, dist_comm x y]; exact hcross y x hyr (le_of_not_ge hxr) hx)
      (fun hyr ↦ (h₂.weaken (le_max_right K₁ K₂)).dist_le_mul x ⟨le_of_not_ge hxr, hx⟩
        y ⟨le_of_not_ge hyr, hy⟩)

private lemma lipschitzOnWith_smul_zorichPowerMap (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁)
    (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun x ↦ hollowCoeff R₁ (n + 1) • zorichPowerMap h (hollowDeg (n + 1)) x)
      (closedBall 0 (hollowRadius R₁ (n + 1))) := by
  obtain ⟨Kp, hKp⟩ := lipschitzOnWith_zorichPowerMap_closedBall h (odd_hollowDeg (n + 1))
    (hollowRadius_pos hR₁ (n + 1)).le
  let c : ℝ≥0 := ⟨hollowCoeff R₁ (n + 1), (hollowCoeff_pos hR₁ (n + 1)).le⟩
  refine ⟨c * Kp, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (hollowCoeff_pos hR₁ (n + 1)), NNReal.coe_mul]
  exact (mul_le_mul_of_nonneg_left (hKp.dist_le_mul x hx y hy) c.2).trans_eq (mul_assoc _ _ _).symm

private lemma exists_lipschitzOnWith_hollowMap_closedBall (h : ZorichBaseMap) {R₁ : ℝ}
    (hR₁ : 2 < R₁) (N : ℕ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (hollowMap h R₁) (closedBall 0 (hollowRadius R₁ (N + 1))) := by
  induction N with
  | zero =>
    obtain ⟨K₀, hK₀⟩ := lipschitzOnWith_zorichPowerMap_closedBall h (odd_hollowDeg 1)
      (hollowRadius_pos hR₁ 1).le
    exact ⟨K₀, lipschitzOnWith_congr hK₀ fun _ hx ↦
      hollowMap_eq_on_ball h hR₁ (mem_closedBall_zero_iff.mp hx)⟩
  | succ N ih =>
    set n := N + 1; have hn : 1 ≤ n := Nat.le_add_left 1 N
    obtain ⟨K₁, hK₁⟩ := ih
    obtain ⟨K₂, hK₂⟩ := lipschitzOnWith_interpMapGen h (odd_hollowDeg n)
      (hollowRadius_pos hR₁ n) (hollowCoeff_pos hR₁ n)
    rw [← hollowOuterRadius_eq_mul_exp] at hK₂
    obtain ⟨K₃, hK₃⟩ := lipschitzOnWith_smul_zorichPowerMap h hR₁ n
    have hglue1 := lipschitzOnWith_closedBall_union_roundRing (hollowOuterRadius_lt hR₁ hn).1.le
      hK₁ (lipschitzOnWith_congr hK₂ fun _ hx ↦ hollowMap_eq_on_interp h hR₁ hn hx)
    exact ⟨_, lipschitzOnWith_closedBall_union_roundRing (hollowOuterRadius_lt_succ hR₁ hn).le
      hglue1 (lipschitzOnWith_congr (hK₃.mono fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.2)
        fun _ hx ↦ hollowMap_eq_on_power h hR₁ hn hx)⟩

/-- For $R_1 > 2$, `hollowMap h R₁` is locally Lipschitz on all of $\mathbb{R}^3$. -/
theorem locallyLipschitzOn_hollowMap (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) :
    LocallyLipschitzOn univ (hollowMap h R₁) := fun x _ ↦ by
  obtain ⟨N, _, hN⟩ := exists_le_hollowRadius_succ hR₁ (‖x‖ + 1)
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_hollowMap_closedBall h hR₁ N
  refine ⟨K, closedBall 0 (hollowRadius R₁ (N + 1)),
    mem_of_superset (nhdsWithin_le_nhds (ball_mem_nhds x one_pos)) fun y hy ↦ ?_, hK⟩
  rw [mem_closedBall_zero_iff]; rw [mem_ball, dist_eq_norm] at hy
  have htri := norm_add_le (y - x) x; rw [sub_add_cancel] at htri; linarith

/-- For $R_1 > 2$, `hollowMap h R₁` is continuous on $\mathbb{R}^3$. -/
theorem continuous_hollowMap (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) :
    Continuous (hollowMap h R₁) :=
  continuousOn_univ.mp (locallyLipschitzOn_hollowMap h hR₁).continuousOn

private abbrev HasDistortionHollow (K : ℝ) (T : E3 →L[ℝ] E3) : Prop :=
  ‖T‖ ^ 3 ≤ K * T.toLinearMap.det ∧ T.toLinearMap.det ≤ K * T.minNorm ^ 3

private lemma volume_bad_distortion_hollow {K : ℝ} {g : E3 → E3} {V : Set E3}
    (hg : IsKQuasiregularOn K g V) (hlip : LocallyLipschitzOn V g) :
    volume {x | x ∈ V ∧ ¬ (DifferentiableAt ℝ g x ∧ HasDistortionHollow K (fderiv ℝ g x))} = 0 := by
  rcases hg with ⟨_, _, hV, _, D, hD, _, hout, hin⟩
  rw [ae_restrict_iff' hV.measurableSet] at hout hin
  have hae := (ae_restrict_iff' hV.measurableSet).mp (hD.ae_eq hlip.hasWeakFDerivOn_fderiv)
  have hall : ∀ᵐ x ∂(volume : Measure E3),
      x ∈ V → DifferentiableAt ℝ g x ∧ HasDistortionHollow K (fderiv ℝ g x) := by
    filter_upwards [hlip.ae_differentiableAt_of_mem (μ := volume) hV, hout, hin, hae]
      with x hdx ho hi heq hx
    exact ⟨hdx hx, by simpa [heq hx] using ho hx, by simpa [heq hx] using hi hx⟩
  simpa [Classical.not_imp] using ae_iff.mp hall

/-- For $R_1 > 2$, `hollowMap h R₁` is `interpDilatation h`-quasiregular on $\mathbb{R}^3$. -/
theorem isQuasiregularOn_hollowMap (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) :
    IsKQuasiregularOn (interpDilatation h) (hollowMap h R₁) univ := by
  set K := interpDilatation h; have hK1 : 1 ≤ K := one_le_interpDilatation h
  have hpow_le : zorichPowerDilatation h ≤ K := by
    have : 1 ≤ zorichPowerDilatation h :=
      zorichPowerDilatation_def h ▸ one_le_pow₀ (isQuasiregularOn_zorichMap h).one_le_outer
    dsimp only [K]; rw [interpDilatation_def]; linarith
  let g₀ : E3 → E3 := zorichPowerMap h (hollowDeg 1)
  let U₀ : Set E3 := ball 0 (hollowRadius R₁ 1)
  let g₁ (n : ℕ) : E3 → E3 := interpMapGen h (hollowRadius R₁ n) (hollowDeg n) (hollowCoeff R₁ n)
  let U₁ (n : ℕ) : Set E3 := interior (roundRing (hollowRadius R₁ n) (hollowOuterRadius R₁ n))
  let g₂ (n : ℕ) (x : E3) := hollowCoeff R₁ (n + 1) • zorichPowerMap h (hollowDeg (n + 1)) x
  let U₂ (n : ℕ) : Set E3 := interior (roundRing (hollowOuterRadius R₁ n) (hollowRadius R₁ (n + 1)))
  let Bad (g : E3 → E3) (V : Set E3) : Set E3 :=
    {x | x ∈ V ∧ ¬ (DifferentiableAt ℝ g x ∧ HasDistortionHollow K (fderiv ℝ g x))}
  let Sph : Set E3 := ⋃ m : ℕ,
    (sphere (0 : E3) (hollowRadius R₁ (m + 1)) ∪ sphere (0 : E3) (hollowOuterRadius R₁ (m + 1)))
  have hSph_null : volume Sph = 0 := measure_iUnion_null fun m ↦ measure_union_null
    ((volume : Measure E3).addHaar_sphere_of_ne_zero 0 (hollowRadius_pos hR₁ (m + 1)).ne')
    ((volume : Measure E3).addHaar_sphere_of_ne_zero 0
      ((hollowRadius_pos hR₁ (m + 1)).trans (hollowOuterRadius_lt hR₁ (Nat.le_add_left 1 m)).1).ne')
  have hBad0_null : volume (Bad g₀ U₀) = 0 := volume_bad_distortion_hollow
    (((isQuasiregularOn_zorichPowerMap h (odd_hollowDeg 1)).mono_dilatation hpow_le hpow_le
      ).mono_open isOpen_ball (subset_univ _))
    ((locallyLipschitzOn_zorichPowerMap h (odd_hollowDeg 1)).mono (subset_univ _))
  have hBad1_null : ∀ m : ℕ, volume (Bad (g₁ (m + 1)) (U₁ (m + 1))) = 0 := fun m ↦ by
    set n := m + 1
    have hqr := isQuasiregularOn_interpMapGen h (odd_hollowDeg n) (hollowRadius_pos hR₁ n)
      (hollowCoeff_pos hR₁ n)
    obtain ⟨L, hL⟩ := lipschitzOnWith_interpMapGen h (odd_hollowDeg n) (hollowRadius_pos hR₁ n)
      (hollowCoeff_pos hR₁ n)
    rw [← hollowOuterRadius_eq_mul_exp] at hqr hL
    exact volume_bad_distortion_hollow hqr fun _ hx ↦
      ⟨L, U₁ n, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx), hL.mono interior_subset⟩
  have hBad2_null : ∀ m : ℕ, volume (Bad (g₂ (m + 1)) (U₂ (m + 1))) = 0 := fun m ↦ by
    set n := m + 1; obtain ⟨L, hL⟩ := lipschitzOnWith_smul_zorichPowerMap h hR₁ n
    exact volume_bad_distortion_hollow
      ((((isQuasiregularOn_zorichPowerMap h (odd_hollowDeg (n + 1))).comp_smul_left
        (hollowCoeff_pos hR₁ (n + 1))).mono_dilatation hpow_le hpow_le).mono_open
        isOpen_interior (subset_univ _))
      fun _ hx ↦ ⟨L, U₂ n, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx),
        hL.mono fun _ hy ↦ mem_closedBall_zero_iff.mpr (interior_subset hy).2⟩
  let Z : Set E3 := Sph ∪ Bad g₀ U₀ ∪ ⋃ m : ℕ, (Bad (g₁ (m + 1)) (U₁ (m + 1)) ∪
    Bad (g₂ (m + 1)) (U₂ (m + 1)))
  have hZ_null : volume Z = 0 := measure_union_null (measure_union_null hSph_null hBad0_null)
    (measure_iUnion_null fun m ↦ measure_union_null (hBad1_null m) (hBad2_null m))
  refine isQuasiregularOn_of_locallyLipschitzOn_off_null hK1 hK1 isOpen_univ
    (locallyLipschitzOn_hollowMap h hR₁) hZ_null fun x ⟨_, hxZ⟩ ↦ ?_
  have hx_no_sph : ∀ n ≥ 1, ‖x‖ ≠ hollowRadius R₁ n ∧ ‖x‖ ≠ hollowOuterRadius R₁ n := by
    intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨fun hr ↦ hxZ (Or.inl (Or.inl (mem_iUnion.mpr ⟨m, Or.inl (by simpa using hr)⟩))),
      fun hs ↦ hxZ (Or.inl (Or.inl (mem_iUnion.mpr ⟨m, Or.inr (by simpa using hs)⟩)))⟩
  by_cases hx1 : ‖x‖ ≤ hollowRadius R₁ 1
  · have hxU₀ : x ∈ U₀ := mem_ball_zero_iff.mpr (lt_of_le_of_ne hx1 (hx_no_sph 1 le_rfl).1)
    have hgood : DifferentiableAt ℝ g₀ x ∧ HasDistortionHollow K (fderiv ℝ g₀ x) :=
      by_contra fun hb ↦ hxZ (Or.inl (Or.inr ⟨hxU₀, hb⟩))
    exact ⟨fderiv ℝ g₀ x, hgood.1.hasFDerivAt.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hxU₀) fun _ hy ↦
        hollowMap_eq_on_ball h hR₁ (mem_ball_zero_iff.mp hy).le), hgood.2.1, hgood.2.2⟩
  · obtain ⟨hn1, hgt_n, hle_succ⟩ := find_hollowShell_spec hR₁ (not_le.mp hx1)
    set n := Nat.find (exists_le_hollowRadius_succ hR₁ ‖x‖)
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hn1
    have hlt_succ := lt_of_le_of_ne hle_succ (hx_no_sph (n + 1) (by omega)).1
    by_cases hxS : ‖x‖ ≤ hollowOuterRadius R₁ n
    · have hxU₁ : x ∈ U₁ n := by
        dsimp only [U₁]; rw [interior_roundRing (hollowRadius_pos hR₁ n)]
        exact ⟨hgt_n, lt_of_le_of_ne hxS (hx_no_sph n hn1).2⟩
      have hgood : DifferentiableAt ℝ (g₁ n) x ∧ HasDistortionHollow K (fderiv ℝ (g₁ n) x) :=
        by_contra fun hb ↦ hxZ (Or.inr (mem_iUnion.mpr ⟨m, Or.inl (hm_eq ▸ ⟨hxU₁, hb⟩)⟩))
      exact ⟨_, hgood.1.hasFDerivAt.congr_of_eventuallyEq
        (eventually_of_mem (isOpen_interior.mem_nhds hxU₁) fun _ hy ↦
          hollowMap_eq_on_interp h hR₁ hn1 (interior_subset hy)), hgood.2.1, hgood.2.2⟩
    · have hS_pos := (hollowRadius_pos hR₁ n).trans (hollowOuterRadius_lt hR₁ hn1).1
      have hxU₂ : x ∈ U₂ n := by
        dsimp only [U₂]; rw [interior_roundRing hS_pos]; exact ⟨not_le.mp hxS, hlt_succ⟩
      have hgood : DifferentiableAt ℝ (g₂ n) x ∧ HasDistortionHollow K (fderiv ℝ (g₂ n) x) :=
        by_contra fun hb ↦ hxZ (Or.inr (mem_iUnion.mpr ⟨m, Or.inr (hm_eq ▸ ⟨hxU₂, hb⟩)⟩))
      exact ⟨_, hgood.1.hasFDerivAt.congr_of_eventuallyEq
        (eventually_of_mem (isOpen_interior.mem_nhds hxU₂) fun _ hy ↦
          hollowMap_eq_on_power h hR₁ hn1 (interior_subset hy)), hgood.2.1, hgood.2.2⟩

/-- For $R_1 > 2$, `hollowMap h R₁` is an entire quasiregular mapping on $\mathbb{R}^3$. -/
theorem isQuasiregular_hollowMap (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) :
    MeasureTheory.IsQuasiregular (hollowMap h R₁) univ :=
  ⟨interpDilatation h, isQuasiregularOn_hollowMap h hR₁⟩

end HollowMapAndQuasiregularity

/-! ### Vertical half-axis homeomorphism -/

section ZAxisDynamics

/-- Radial profile $\rho_{R_1} : \mathbb{R} \to \mathbb{R}$ governing the restriction of
`hollowMap h R₁` to $L$: $t^{d_1}$ for $t \le R_1$, and $c_{n+1} t^{d_{n+1}}$ on $(R_n, R_{n+1}]$
for each $n \ge 1$. -/
noncomputable def hollowRadialMap (R₁ : ℝ) (t : ℝ) : ℝ :=
  if hR₁ : 2 < R₁ then
    if t ≤ hollowRadius R₁ 1 then t ^ hollowDeg 1
    else hollowCoeff R₁ (Nat.find (exists_le_hollowRadius_succ hR₁ t) + 1) *
      t ^ hollowDeg (Nat.find (exists_le_hollowRadius_succ hR₁ t) + 1)
  else t ^ hollowDeg 1
/-- Definitional equation for `hollowRadialMap`. -/
lemma hollowRadialMap_def (R₁ : ℝ) (t : ℝ) :
    hollowRadialMap R₁ t =
      if hR₁ : 2 < R₁ then
        if t ≤ hollowRadius R₁ 1 then t ^ hollowDeg 1
        else hollowCoeff R₁ (Nat.find (exists_le_hollowRadius_succ hR₁ t) + 1) *
          t ^ hollowDeg (Nat.find (exists_le_hollowRadius_succ hR₁ t) + 1)
      else t ^ hollowDeg 1 := rfl

private lemma hollowRadialMap_eq_on_Iic {R₁ t : ℝ} (hR₁ : 2 < R₁) (ht : t ≤ hollowRadius R₁ 1) :
    hollowRadialMap R₁ t = t ^ hollowDeg 1 := by
  rw [hollowRadialMap_def, dite_eq_left hR₁, ite_eq_left ht]
private lemma hollowRadialMap_eq_on_Icc {R₁ t : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n)
    (ht : t ∈ Icc (hollowRadius R₁ n) (hollowRadius R₁ (n + 1))) :
    hollowRadialMap R₁ t = hollowCoeff R₁ (n + 1) * t ^ hollowDeg (n + 1) := by
  rcases ht.1.eq_or_lt with heq | hgt
  · rw [← heq, ← hollowCoeff_mul_hollowRadius_pow hR₁ hn]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [hollowRadialMap_eq_on_Iic hR₁ le_rfl, hollowCoeff_one, one_mul]
    · set m := n - 1; have hm : 1 ≤ m := by omega
      have hmn : m + 1 = n := by omega
      have hnot1 := not_le.mpr (hollowRadius_strictMono hR₁ le_rfl hn2)
      have hfind := find_hollowShell_eq hR₁ hm (hmn ▸ hollowRadius_lt_succ hR₁ hm) (by rw [hmn])
      rw [hollowRadialMap_def, dite_eq_left hR₁, ite_eq_right hnot1, hfind, hmn]
  · have hnot1 := not_le.mpr ((hollowRadius_mono hR₁ le_rfl hn).trans_lt hgt)
    rw [hollowRadialMap_def, dite_eq_left hR₁, ite_eq_right hnot1,
      find_hollowShell_eq hR₁ hn hgt ht.2]

/-- Vertical-axis action of `hollowMap`: for $R_1 > 2$ and $t \ge 0$,
`hollowMap h R₁ (0, 0, t) = (0, 0, hollowRadialMap R₁ t)`. -/
theorem hollowMap_zaxis (h : ZorichBaseMap) {R₁ t : ℝ} (hR₁ : 2 < R₁) (ht : 0 ≤ t) :
    hollowMap h R₁ (WithLp.toLp 2 ![0, 0, t]) = WithLp.toLp 2 ![0, 0, hollowRadialMap R₁ t] := by
  set x : E3 := WithLp.toLp 2 ![0, 0, t]; have hnx : ‖x‖ = t := norm_zaxis_vec ht
  by_cases ht1 : t ≤ hollowRadius R₁ 1
  · rw [hollowMap_eq_on_ball h hR₁ (hnx ▸ ht1), zorichPowerMap_zaxis h (odd_hollowDeg 1) ht,
      hollowRadialMap_eq_on_Iic hR₁ ht1]
  · obtain ⟨hn1, hgt, hle⟩ := find_hollowShell_spec hR₁ (not_le.mp ht1)
    set n := Nat.find (exists_le_hollowRadius_succ hR₁ t)
    rw [hollowRadialMap_eq_on_Icc hR₁ hn1 ⟨hgt.le, hle⟩]
    by_cases htS : t ≤ hollowOuterRadius R₁ n
    · rw [hollowMap_eq_on_interp h hR₁ hn1 ⟨hnx ▸ hgt.le, hnx ▸ htS⟩,
        interpMapGen_zaxis h (odd_hollowDeg n) (hollowRadius_pos hR₁ n) hgt.le
          (htS.trans_eq (hollowOuterRadius_eq_mul_exp R₁ n)),
        interpCoeffNext_hollow R₁ hn1, ← hollowDeg_succ]
    · rw [hollowMap_eq_on_power h hR₁ hn1 ⟨hnx ▸ (not_le.mp htS).le, hnx ▸ hle⟩,
        zorichPowerMap_zaxis h (odd_hollowDeg (n + 1)) ht]
      ext j; fin_cases j <;> simp

/-- `hollowRadialMap R₁` fixes $0$ when $R_1 > 2$. -/
@[simp] theorem hollowRadialMap_zero {R₁ : ℝ} (hR₁ : 2 < R₁) : hollowRadialMap R₁ 0 = 0 := by
  rw [hollowRadialMap_eq_on_Iic hR₁ (hollowRadius_pos hR₁ 1).le, zero_pow (hollowDeg_pos 1).ne']

/-- Strict monotonicity of `hollowRadialMap R₁` on $[0, \infty)$ when $R_1 > 2$. -/
theorem strictMonoOn_hollowRadialMap {R₁ : ℝ} (hR₁ : 2 < R₁) :
    StrictMonoOn (hollowRadialMap R₁) (Ici 0) := by
  have hstep : ∀ N : ℕ, StrictMonoOn (hollowRadialMap R₁) (Icc 0 (hollowRadius R₁ (N + 1))) := by
    intro N; induction N with
    | zero =>
      intro a ha b hb hab
      rw [hollowRadialMap_eq_on_Iic hR₁ ha.2, hollowRadialMap_eq_on_Iic hR₁ hb.2]
      exact pow_lt_pow_left₀ hab ha.1 (hollowDeg_pos 1).ne'
    | succ N ih =>
      set n := N + 1; have hn : 1 ≤ n := Nat.le_add_left 1 N
      have hshell : StrictMonoOn (hollowRadialMap R₁)
          (Icc (hollowRadius R₁ n) (hollowRadius R₁ (n + 1))) := fun a ha b hb hab ↦ by
        rw [hollowRadialMap_eq_on_Icc hR₁ hn ha, hollowRadialMap_eq_on_Icc hR₁ hn hb]
        exact mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hab ((hollowRadius_pos hR₁ n).le.trans ha.1)
            (hollowDeg_pos (n + 1)).ne') (hollowCoeff_pos hR₁ (n + 1))
      intro a ha b hb hab; by_cases hbn : b ≤ hollowRadius R₁ n
      · exact ih ⟨ha.1, hab.le.trans hbn⟩ ⟨hb.1, hbn⟩ hab
      · by_cases han : hollowRadius R₁ n ≤ a
        · exact hshell ⟨han, ha.2⟩ ⟨(not_le.mp hbn).le, hb.2⟩ hab
        · exact (ih ⟨ha.1, (not_le.mp han).le⟩ ⟨(hollowRadius_pos hR₁ n).le, le_rfl⟩
            (not_le.mp han)).trans
            (hshell ⟨le_rfl, (hollowRadius_lt_succ hR₁ hn).le⟩ ⟨(not_le.mp hbn).le, hb.2⟩
              (not_le.mp hbn))
  intro a ha b hb hab; obtain ⟨N, _, hN⟩ := exists_le_hollowRadius_succ hR₁ b
  exact hstep N ⟨ha, hab.le.trans hN⟩ ⟨hb, hN⟩ hab

private lemma hollowRadialMap_nonneg {R₁ t : ℝ} (hR₁ : 2 < R₁) (ht : 0 ≤ t) :
    0 ≤ hollowRadialMap R₁ t :=
  ht.eq_or_lt.elim (fun h0 ↦ h0 ▸ (hollowRadialMap_zero hR₁).ge) fun ht_pos ↦
    (hollowRadialMap_zero hR₁).symm.le.trans
      (strictMonoOn_hollowRadialMap hR₁ (le_refl 0) ht ht_pos).le

/-- Continuity of `hollowRadialMap R₁` on $[0, \infty)$ when $R_1 > 2$. -/
theorem continuousOn_hollowRadialMap {R₁ : ℝ} (hR₁ : 2 < R₁) :
    ContinuousOn (hollowRadialMap R₁) (Ici 0) := by
  have hcont : Continuous (fun t : ℝ ↦
      (hollowMap stdZorichBaseMap R₁ (t • EuclideanSpace.single (2 : Fin 3) 1)) 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp
      ((continuous_hollowMap stdZorichBaseMap hR₁).comp (continuous_id.smul continuous_const))
  refine hcont.continuousOn.congr fun t ht ↦ ?_
  have hvec : (t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = WithLp.toLp 2 ![0, 0, t] := by
    ext j; fin_cases j <;> simp
  dsimp only; rw [hvec, hollowMap_zaxis stdZorichBaseMap hR₁ ht]; simp

/-- Divergence $\rho_{R_1}(t) \to +\infty$ as $t \to +\infty$ when $R_1 > 2$. -/
theorem tendsto_hollowRadialMap_atTop {R₁ : ℝ} (hR₁ : 2 < R₁) :
    Tendsto (hollowRadialMap R₁) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((tendsto_hollowRadius hR₁).eventually (eventually_ge_atTop b))
  set n := max 1 N; have hn : 1 ≤ n := le_max_left 1 N
  refine ⟨2 * hollowRadius R₁ n, fun t ht ↦ ?_⟩
  have h2R_pos : 0 ≤ 2 * hollowRadius R₁ n := by positivity [hollowRadius_pos hR₁ n]
  have h2R_val : hollowRadialMap R₁ (2 * hollowRadius R₁ n) = hollowRadius R₁ (n + 1) := by
    rw [hollowRadialMap_eq_on_Icc hR₁ hn ⟨by linarith [hollowRadius_pos hR₁ n],
        by linarith [sixteen_mul_hollowRadius_lt hR₁ hn, hollowRadius_pos hR₁ n]⟩,
      ← hollowRadius_succ R₁ hn]
  exact (hN (n + 1) (by omega)).trans
    (h2R_val ▸ (strictMonoOn_hollowRadialMap hR₁).monotoneOn h2R_pos (h2R_pos.trans ht) ht)

/-- `hollowRadialMap R₁` maps $[0, \infty)$ bijectively onto $[0, \infty)$ when $R_1 > 2$. -/
theorem bijOn_hollowRadialMap {R₁ : ℝ} (hR₁ : 2 < R₁) :
    BijOn (hollowRadialMap R₁) (Ici 0) (Ici 0) := by
  refine ⟨fun t ht ↦ hollowRadialMap_nonneg hR₁ ht, (strictMonoOn_hollowRadialMap hR₁).injOn,
    fun s hs ↦ ?_⟩
  obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp (tendsto_hollowRadialMap_atTop hR₁)) s
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (le_max_left 0 T)
    ((continuousOn_hollowRadialMap hR₁).mono Icc_subset_Ici_self)
    ⟨by rwa [hollowRadialMap_zero hR₁], hT (max 0 T) (le_max_right 0 T)⟩
  exact ⟨t, ht.1, hft⟩

/-- Odd order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$ extending `hollowRadialMap R₁` from
$[0, \infty)$ to $\mathbb{R}$ when $R_1 > 2$. -/
noncomputable def hollowRadialOrderIso {R₁ : ℝ} (hR₁ : 2 < R₁) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective
    (fun t ↦ if 0 ≤ t then hollowRadialMap R₁ t else -hollowRadialMap R₁ (-t))
    (fun a b hab ↦ by
      dsimp only; by_cases ha : 0 ≤ a
      · rw [ite_eq_left ha, ite_eq_left (ha.trans hab.le)]
        exact strictMonoOn_hollowRadialMap hR₁ ha (ha.trans hab.le) hab
      · have ha' : a < 0 := not_le.mp ha
        by_cases hb : 0 ≤ b
        · rw [ite_eq_right ha, ite_eq_left hb]
          have hpos : 0 < hollowRadialMap R₁ (-a) := (hollowRadialMap_zero hR₁).symm ▸
            strictMonoOn_hollowRadialMap hR₁ (le_refl 0) (mem_Ici.mpr (by linarith)) (by linarith)
          linarith [hollowRadialMap_nonneg hR₁ hb]
        · have hb' : b < 0 := not_le.mp hb
          rw [ite_eq_right ha, ite_eq_right hb, neg_lt_neg_iff]
          exact strictMonoOn_hollowRadialMap hR₁ (mem_Ici.mpr (by linarith))
            (mem_Ici.mpr (by linarith)) (by linarith))
    (fun s ↦ by
      dsimp only; by_cases hs : 0 ≤ s
      · obtain ⟨t, ht, rfl⟩ := (bijOn_hollowRadialMap hR₁).surjOn hs; exact ⟨t, ite_eq_left ht⟩
      · have hs' : s < 0 := not_le.mp hs
        obtain ⟨t, ht, hft⟩ :=
          (bijOn_hollowRadialMap hR₁).surjOn (mem_Ici.mpr (by linarith : 0 ≤ -s))
        have ht_pos : 0 < t := lt_of_le_of_ne ht fun h0 ↦ by
          rw [← h0, hollowRadialMap_zero hR₁] at hft; linarith
        exact ⟨-t, by
          rw [ite_eq_right (not_le.mpr (neg_lt_zero.mpr ht_pos)), neg_neg, hft, neg_neg]⟩)

private lemma hollowRadialOrderIso_apply_of_nonneg {R₁ t : ℝ} (hR₁ : 2 < R₁) (ht : 0 ≤ t) :
    hollowRadialOrderIso hR₁ t = hollowRadialMap R₁ t :=
  ite_eq_left (α := ℝ) ht

/-- Non-negativity of `(hollowRadialOrderIso hR₁).symm s` for $s \ge 0$ when $R_1 > 2$. -/
lemma hollowRadialOrderIso_symm_nonneg {R₁ s : ℝ} (hR₁ : 2 < R₁) (hs : 0 ≤ s) :
    0 ≤ (hollowRadialOrderIso hR₁).symm s :=
  (hollowRadialOrderIso hR₁).le_symm_apply.mpr <|
    ((hollowRadialOrderIso_apply_of_nonneg hR₁ le_rfl).trans (hollowRadialMap_zero hR₁)).trans_le hs

/-- Explicit homeomorphism `nonnegZAxis ≃ₜ nonnegZAxis` induced by `hollowMap h R₁` on the
non-negative vertical half-axis $L$ when $R_1 > 2$. -/
noncomputable def hollowMapZAxisHomeomorph (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) :
    nonnegZAxis ≃ₜ nonnegZAxis where
  toFun x := ⟨hollowMap h R₁ x.1, by
    rw [eq_zaxis_vec x.2, hollowMap_zaxis h hR₁ x.2.2.2]
    exact ⟨rfl, rfl, hollowRadialMap_nonneg hR₁ x.2.2.2⟩⟩
  invFun y := ⟨WithLp.toLp 2 ![0, 0, (hollowRadialOrderIso hR₁).symm (y.1 2)],
    ⟨rfl, rfl, hollowRadialOrderIso_symm_nonneg hR₁ y.2.2.2⟩⟩
  left_inv x := Subtype.ext <| by
    have hfx : (hollowMap h R₁ x.1) 2 = hollowRadialOrderIso hR₁ (x.1 2) := by
      conv_lhs => rw [eq_zaxis_vec x.2, hollowMap_zaxis h hR₁ x.2.2.2]
      exact (hollowRadialOrderIso_apply_of_nonneg hR₁ x.2.2.2).symm
    dsimp only; rw [hfx, OrderIso.symm_apply_apply, ← eq_zaxis_vec x.2]
  right_inv y := Subtype.ext <| by
    have ht0 := hollowRadialOrderIso_symm_nonneg hR₁ y.2.2.2
    dsimp only; rw [hollowMap_zaxis h hR₁ ht0, ← hollowRadialOrderIso_apply_of_nonneg hR₁ ht0,
      OrderIso.apply_symm_apply, ← eq_zaxis_vec y.2]
  continuous_toFun := Continuous.subtype_mk
    ((continuous_hollowMap h hR₁).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (by
    rw [show (fun y : nonnegZAxis ↦
        (WithLp.toLp 2 ![0, 0, (hollowRadialOrderIso hR₁).symm (y.1 2)] : E3)) =
        fun y ↦ (hollowRadialOrderIso hR₁).toHomeomorph.symm (y.1 2) •
          EuclideanSpace.single (2 : Fin 3) 1 by funext y; ext j; fin_cases j <;> simp]
    exact (((hollowRadialOrderIso hR₁).toHomeomorph.symm.continuous.comp
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val))).smul
      continuous_const) _

/-- Evaluation formula for `hollowMapZAxisHomeomorph`. -/
@[simp] lemma hollowMapZAxisHomeomorph_apply (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁)
    (x : nonnegZAxis) :
    (hollowMapZAxisHomeomorph h hR₁ x : EuclideanSpace ℝ (Fin 3)) = hollowMap h R₁ x := rfl

/-- For $R_1 > 2$, `hollowMap h R₁` sends $L$ homeomorphically onto $L$. -/
theorem hollowMap_homeomorph_zaxis (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) :
    ∃ φ : nonnegZAxis ≃ₜ nonnegZAxis, ∀ x, (φ x : EuclideanSpace ℝ (Fin 3)) = hollowMap h R₁ x :=
  ⟨hollowMapZAxisHomeomorph h hR₁, fun _ ↦ rfl⟩

private lemma hollowRadialMap_iterate_nonneg {R₁ t : ℝ} (hR₁ : 2 < R₁) (m : ℕ) (ht : 0 ≤ t) :
    0 ≤ (hollowRadialMap R₁)^[m] t := by
  induction m with
  | zero => exact ht
  | succ m ih => rw [Function.iterate_succ_apply']; exact hollowRadialMap_nonneg hR₁ ih

/-- Iterated action of `hollowMap h R₁` on the non-negative vertical half-axis $L$. -/
theorem hollowMap_iterate_zaxis (h : ZorichBaseMap) {R₁ t : ℝ} (hR₁ : 2 < R₁) (m : ℕ)
    (ht : 0 ≤ t) :
    (hollowMap h R₁)^[m] (WithLp.toLp 2 ![0, 0, t]) =
      WithLp.toLp 2 ![0, 0, (hollowRadialMap R₁)^[m] t] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      hollowMap_zaxis h hR₁ (hollowRadialMap_iterate_nonneg hR₁ m ht)]

/-- For $R_1 > 2$, $m \in \mathbb{N}$, and $0 \le a \le b$, `hollowMap h R₁` iterated $m$ times
maps $\{(0, 0, t) : t \in [a, b]\}$ onto
$\{(0, 0, s) : s \in [\rho_{R_1}^{[m]}(a), \rho_{R_1}^{[m]}(b)]\}$. -/
theorem hollowMap_iterate_zaxis_segment (h : ZorichBaseMap) {R₁ a b : ℝ} (hR₁ : 2 < R₁) (m : ℕ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (hollowMap h R₁)^[m] '' {WithLp.toLp 2 ![0, 0, t] | t ∈ Icc a b} =
      {WithLp.toLp 2 ![0, 0, s] |
        s ∈ Icc ((hollowRadialMap R₁)^[m] a) ((hollowRadialMap R₁)^[m] b)} := by
  have hmc : MonotoneOn ((hollowRadialMap R₁)^[m]) (Ici 0) ∧
      ContinuousOn ((hollowRadialMap R₁)^[m]) (Ici 0) := by
    induction m with
    | zero => exact ⟨monotoneOn_id, continuousOn_id⟩
    | succ m ih =>
      refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (strictMonoOn_hollowRadialMap hR₁).monotoneOn
          (hollowRadialMap_iterate_nonneg hR₁ m hx)
          (hollowRadialMap_iterate_nonneg hR₁ m hy) (ih.1 hx hy hxy)
      · rw [Function.iterate_succ']
        exact (continuousOn_hollowRadialMap hR₁).comp ih.2 fun x hx ↦
          hollowRadialMap_iterate_nonneg hR₁ m hx
  ext z; simp only [mem_image, mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [hollowMap_iterate_zaxis h hR₁ m (ha.trans ht.1)]
    exact ⟨(hollowRadialMap R₁)^[m] t,
      ⟨hmc.1 ha (ha.trans ht.1) ht.1, hmc.1 (ha.trans ht.1) (ha.trans hab) ht.2⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab (hmc.2.mono fun x hx ↦ ha.trans hx.1) hs
    exact ⟨WithLp.toLp 2 ![0, 0, t], ⟨t, ht, rfl⟩,
      hollowMap_iterate_zaxis h hR₁ m (ha.trans ht.1)⟩

end ZAxisDynamics

/-! ### Round rings $A_k, B_k, V_k$ and covering properties -/

section CoveringProperties

/-- Concentric round ring $A_k = A(\frac{1}{4} R_k, 4 R_k)$. -/
noncomputable def hollowRingA (R₁ : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  roundRing ((1 / 4) * hollowRadius R₁ k) (4 * hollowRadius R₁ k)
/-- Definitional equation for `hollowRingA`. -/
lemma hollowRingA_def (R₁ : ℝ) (k : ℕ) :
    hollowRingA R₁ k = roundRing ((1 / 4) * hollowRadius R₁ k) (4 * hollowRadius R₁ k) := rfl
/-- Concentric round ring $B_k = A(4 R_k, \frac{1}{4} R_{k+1})$. -/
noncomputable def hollowRingB (R₁ : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  roundRing (4 * hollowRadius R₁ k) ((1 / 4) * hollowRadius R₁ (k + 1))
/-- Definitional equation for `hollowRingB`. -/
lemma hollowRingB_def (R₁ : ℝ) (k : ℕ) :
    hollowRingB R₁ k = roundRing (4 * hollowRadius R₁ k) ((1 / 4) * hollowRadius R₁ (k + 1)) := rfl
/-- Concentric round ring $V_k = A(\frac{3}{2} R_k, \frac{5}{2} R_k)$. -/
noncomputable def hollowRingV (R₁ : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  roundRing ((3 / 2) * hollowRadius R₁ k) ((5 / 2) * hollowRadius R₁ k)
/-- Definitional equation for `hollowRingV`. -/
lemma hollowRingV_def (R₁ : ℝ) (k : ℕ) :
    hollowRingV R₁ k = roundRing ((3 / 2) * hollowRadius R₁ k) ((5 / 2) * hollowRadius R₁ k) := rfl

/-- Inclusion $V_k \subseteq A_k$ for $k \ge 1$ when $R_1 > 2$. -/
theorem hollowRingV_subset_hollowRingA {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    hollowRingV R₁ k ⊆ hollowRingA R₁ k := by
  intro x hx; have := two_lt_hollowRadius hR₁ hk; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma hollowMap_image_roundRing_power (h : ZorichBaseMap) {R₁ r s : ℝ} (hR₁ : 2 < R₁)
    {k : ℕ} (hk : 1 ≤ k) (hr1 : hollowOuterRadius R₁ k ≤ r) (hrs : r ≤ s)
    (hs2 : s ≤ hollowRadius R₁ (k + 1)) :
    hollowMap h R₁ '' roundRing r s =
      roundRing (hollowRadialPow R₁ k r) (hollowRadialPow R₁ k s) := by
  have hr_pos := ((hollowRadius_pos hR₁ k).trans (hollowOuterRadius_lt hR₁ hk).1).trans_le hr1
  have hc_pos := hollowCoeff_pos hR₁ (k + 1)
  have heq : hollowMap h R₁ '' roundRing r s = (fun y : E3 ↦ hollowCoeff R₁ (k + 1) • y) ''
      (zorichPowerMap h (hollowDeg (k + 1)) '' roundRing r s) := by
    rw [← image_comp]
    exact image_congr fun x hx ↦ hollowMap_eq_on_power h hR₁ hk ⟨hr1.trans hx.1, hx.2.trans hs2⟩
  rw [heq, roundRing_def, zorichPowerMap_image_ring h (odd_hollowDeg (k + 1)) hr_pos.le hrs]
  ext y; simp only [mem_image, mem_ofPred_eq, mem_roundRing_iff, hollowRadialPow_def]
  refine ⟨?_, fun ⟨hy1, hy2⟩ ↦ ⟨(hollowCoeff R₁ (k + 1))⁻¹ • y, ?_, smul_inv_smul₀ hc_pos.ne' y⟩⟩
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    exact ⟨mul_le_mul_of_nonneg_left hw1 hc_pos.le, mul_le_mul_of_nonneg_left hw2 hc_pos.le⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc_pos]
    exact ⟨(le_inv_mul_iff₀ hc_pos).mpr hy1, (inv_mul_le_iff₀ hc_pos).mpr hy2⟩
private lemma hollowMap_image_sphere_power (h : ZorichBaseMap) {R₁ r : ℝ} (hR₁ : 2 < R₁)
    {k : ℕ} (hk : 1 ≤ k) (hr1 : hollowOuterRadius R₁ k ≤ r) (hr2 : r ≤ hollowRadius R₁ (k + 1)) :
    hollowMap h R₁ '' sphere 0 r = sphere 0 (hollowRadialPow R₁ k r) := by
  rw [sphere_eq_roundRing, sphere_eq_roundRing]
  exact hollowMap_image_roundRing_power h hR₁ hk hr1 le_rfl hr2

/-- Ball-covering property of $A_k$: for $R_1 > 2$ and $k \ge 1$, $B(0, 4 R_k) \subseteq f(A_k)$. -/
theorem hollowMap_akcovering (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    ball 0 (4 * hollowRadius R₁ k) ⊆ hollowMap h R₁ '' hollowRingA R₁ k := by
  have hsub : roundRing (hollowRadius R₁ k) (hollowOuterRadius R₁ k) ⊆ hollowRingA R₁ k :=
    fun x hx ↦ ⟨by linarith [hx.1, hollowRadius_pos hR₁ k],
      by linarith [hx.2, (hollowOuterRadius_lt hR₁ hk).2, hollowRadius_pos hR₁ k]⟩
  have himg : hollowMap h R₁ '' roundRing (hollowRadius R₁ k) (hollowOuterRadius R₁ k) =
      closedBall 0 (hollowCoeff R₁ k * hollowRadius R₁ k ^ hollowDeg k * Real.exp 3) := by
    rw [image_congr fun _ hx ↦ hollowMap_eq_on_interp h hR₁ hk hx, hollowOuterRadius_eq_mul_exp,
      interpMapGen_image_roundRing h (odd_hollowDeg k) (hollowRadius_pos hR₁ k)
        (hollowCoeff_pos hR₁ k), interpCoeffNext_mul_pow _ (hollowRadius_pos hR₁ k).ne']
  exact (closedBall_subset_closedBall (hollow_ak_bound hR₁ hk).le |>.trans_eq himg.symm).trans'
    ball_subset_closedBall |>.trans (image_mono hsub)

/-- Forward trapping of $B_k$: for $R_1 > 2$ and $k \ge 1$,
$f(B_k) \subseteq \mathrm{interior}(B_{k+1})$. -/
theorem hollowMap_bk (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    hollowMap h R₁ '' hollowRingB R₁ k ⊆ interior (hollowRingB R₁ (k + 1)) := by
  have hR := hollowRadius_pos hR₁ k; have hR1 := hollowRadius_pos hR₁ (k + 1)
  rw [hollowRingB_def,
    hollowMap_image_roundRing_power h hR₁ hk (by linarith [(hollowOuterRadius_lt hR₁ hk).2])
      (four_mul_hollowRadius_lt_quarter hR₁ hk).le (by linarith),
    hollowRingB_def, interior_roundRing (by positivity)]
  exact fun _ hy ↦ ⟨(hollow_bk_lower hR₁ hk).trans_le hy.1, hy.2.trans_lt (hollow_bk_upper hR₁ hk)⟩

/-- For $R_1 > 2$ and $k \ge 1$, `hollowMap h R₁` maps $S(0, \frac{3}{2} R_k)$ into $B_k$. -/
theorem hollowMap_vk_inner (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    hollowMap h R₁ '' sphere 0 ((3 / 2) * hollowRadius R₁ k) ⊆ hollowRingB R₁ k := by
  rw [hollowMap_image_sphere_power h hR₁ hk (hollowOuterRadius_lt hR₁ hk).2.le
    (by linarith [sixteen_mul_hollowRadius_lt hR₁ hk, hollowRadius_pos hR₁ k])]
  intro y hy; rw [mem_sphere_zero_iff_norm] at hy
  exact ⟨hy ▸ (hollow_vk_inner hR₁ hk).1.le, hy ▸ (hollow_vk_inner hR₁ hk).2.le⟩
/-- For $R_1 > 2$ and $k \ge 1$, `hollowMap h R₁` maps $S(0, \frac{5}{2} R_k)$ into $B_{k+1}$. -/
theorem hollowMap_vk_outer (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    hollowMap h R₁ '' sphere 0 ((5 / 2) * hollowRadius R₁ k) ⊆ hollowRingB R₁ (k + 1) := by
  rw [hollowMap_image_sphere_power h hR₁ hk
    (by linarith [(hollowOuterRadius_lt hR₁ hk).2, hollowRadius_pos hR₁ k])
    (by linarith [sixteen_mul_hollowRadius_lt hR₁ hk, hollowRadius_pos hR₁ k])]
  intro y hy; rw [mem_sphere_zero_iff_norm] at hy
  exact ⟨hy ▸ (hollow_vk_outer hR₁ hk).1.le, hy ▸ (hollow_vk_outer hR₁ hk).2.le⟩
/-- Annular covering property of $V_k$: for $R_1 > 2$ and $k \ge 1$, $A_{k+1} \subseteq f(V_k)$. -/
theorem hollowMap_vk_covering (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    hollowRingA R₁ (k + 1) ⊆ hollowMap h R₁ '' hollowRingV R₁ k := by
  have hR := hollowRadius_pos hR₁ k
  rw [hollowRingV_def,
    hollowMap_image_roundRing_power h hR₁ hk (hollowOuterRadius_lt hR₁ hk).2.le (by linarith)
      (by linarith [sixteen_mul_hollowRadius_lt hR₁ hk])]
  exact fun _ hy ↦
    ⟨(hollow_vk_inner hR₁ hk).2.le.trans hy.1, hy.2.trans (hollow_vk_outer hR₁ hk).1.le⟩

end CoveringProperties

/-! ### Nested round rings $\Gamma_{k, n}$ and limiting spheres $\Gamma_k$ -/

section NestedRingsAndSpheres

/-- Nested pre-Julia ring $\Gamma_{k, n} = \{x \in \mathbb{R}^3 : \forall j \le n,\;
f^{[j]}(x) \in V_{k + j}\}$. -/
def hollowGammaN (h : ZorichBaseMap) (R₁ : ℝ) (k n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ j ≤ n, (hollowMap h R₁)^[j] x ∈ hollowRingV R₁ (k + j)}
/-- Definitional equation for `hollowGammaN`. -/
lemma hollowGammaN_def (h : ZorichBaseMap) (R₁ : ℝ) (k n : ℕ) :
    hollowGammaN h R₁ k n = {x | ∀ j ≤ n, (hollowMap h R₁)^[j] x ∈ hollowRingV R₁ (k + j)} := rfl
/-- Limiting intersection $\Gamma_k = \bigcap_{n \ge 1} \Gamma_{k, n}$. -/
def hollowGamma (h : ZorichBaseMap) (R₁ : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋂ n : ℕ, hollowGammaN h R₁ k (n + 1)
/-- Definitional equation for `hollowGamma`. -/
lemma hollowGamma_def (h : ZorichBaseMap) (R₁ : ℝ) (k : ℕ) :
    hollowGamma h R₁ k = ⋂ n : ℕ, hollowGammaN h R₁ k (n + 1) := rfl
/-- Equivalent indexing $\Gamma_k = \bigcap_{n = 0}^\infty \Gamma_{k, n}$ by monotonicity in $n$. -/
theorem hollowGamma_eq_iInter_nat (h : ZorichBaseMap) (R₁ : ℝ) (k : ℕ) :
    hollowGamma h R₁ k = ⋂ n : ℕ, hollowGammaN h R₁ k n := by
  ext x; simp only [hollowGamma_def, mem_iInter, hollowGammaN_def, mem_ofPred_eq]
  exact ⟨fun hx n j hj ↦ hx n j (by omega), fun hx n j hj ↦ hx (n + 1) j hj⟩
/-- Logarithmic ring modulus $\mathrm{mod}\, A(r, s) = \log(s / r)$. -/
noncomputable def roundRingModulus (r s : ℝ) : ℝ := Real.log (s / r)
/-- Definitional equation for `roundRingModulus`. -/
lemma roundRingModulus_def (r s : ℝ) : roundRingModulus r s = Real.log (s / r) := rfl

private lemma mem_hollowGammaN_succ_iff (h : ZorichBaseMap) (R₁ : ℝ) (k n : ℕ) (x : E3) :
    x ∈ hollowGammaN h R₁ k (n + 1) ↔
      x ∈ hollowRingV R₁ k ∧ hollowMap h R₁ x ∈ hollowGammaN h R₁ (k + 1) n := by
  simp only [hollowGammaN_def, mem_ofPred_eq]
  refine ⟨fun hx ↦ ⟨by simpa using hx 0 (Nat.zero_le _), fun j hj ↦ ?_⟩, fun ⟨hx0, hxf⟩ j hj ↦ ?_⟩
  · have := hx (j + 1) (Nat.add_le_add_right hj 1)
    rwa [Function.iterate_succ_apply, show k + (j + 1) = k + 1 + j by omega] at this
  · cases j with
    | zero => simpa using hx0
    | succ j =>
      rw [Function.iterate_succ_apply, show k + (j + 1) = k + 1 + j by omega]
      exact hxf j (Nat.le_of_succ_le_succ hj)

/-- Exact round-ring identification $\Gamma_{k, n} = A(\mathrm{gammaInner}_{k, n},
\mathrm{gammaOuter}_{k, n})$ for $R_1 > 2$ and $k \ge 1$. -/
theorem hollowGammaN_eq_roundRing (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    hollowGammaN h R₁ k n = roundRing (gammaInner R₁ k n) (gammaOuter R₁ k n) := by
  induction n generalizing k with
  | zero => ext x; simp [hollowGammaN_def, hollowRingV_def]
  | succ n ih =>
    ext x; rw [mem_hollowGammaN_succ_iff, ih (by omega : 1 ≤ k + 1)]
    have hV_sub : ∀ y ∈ hollowRingV R₁ k, ‖hollowMap h R₁ y‖ = hollowRadialPow R₁ k ‖y‖ :=
      fun y hy ↦ by
        rw [hollowMap_eq_on_power h hR₁ hk ⟨(hollowOuterRadius_lt hR₁ hk).2.le.trans hy.1,
            hy.2.trans (by linarith [sixteen_mul_hollowRadius_lt hR₁ hk, hollowRadius_pos hR₁ k])⟩,
          norm_smul, Real.norm_eq_abs, abs_of_pos (hollowCoeff_pos hR₁ (k + 1)),
          norm_zorichPowerMap h (odd_hollowDeg (k + 1)), hollowRadialPow_def]
    refine ⟨fun ⟨hxV, hfx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [mem_roundRing_iff, hV_sub x hxV] at hfx
      have hpow_nn : 0 ≤ hollowRadialPow R₁ k ‖x‖ := by
        rw [hollowRadialPow_def]
        exact mul_nonneg (hollowCoeff_pos hR₁ (k + 1)).le (pow_nonneg (norm_nonneg x) _)
      rw [mem_roundRing_iff, gammaInner_succ, gammaOuter_succ]
      refine ⟨?_, ?_⟩ <;> rw [← hollowRadialInv_hollowRadialPow hR₁ k (norm_nonneg x)]
      · exact hfx.1.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) fun hlt ↦
          (hollowRadialInv_lt_hollowRadialInv hR₁ k (gammaInner_pos hR₁ (k + 1) n).le hlt).le
      · exact hfx.2.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) fun hlt ↦
          (hollowRadialInv_lt_hollowRadialInv hR₁ k hpow_nn hlt).le
    · have hxV : x ∈ hollowRingV R₁ k := ⟨(gammaInner_mem_V hR₁ hk (n + 1)).1.trans hx.1,
        hx.2.trans (gammaOuter_mem_V hR₁ hk (n + 1)).2⟩
      refine ⟨hxV, ?_⟩
      rw [mem_roundRing_iff, hV_sub x hxV, ← hollowRadialPow_gammaInner hR₁ k n,
        ← hollowRadialPow_gammaOuter hR₁ k n, hollowRadialPow_def, hollowRadialPow_def,
        hollowRadialPow_def]
      have hc := (hollowCoeff_pos hR₁ (k + 1)).le
      exact ⟨mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (gammaInner_pos hR₁ k (n + 1)).le hx.1 _) hc,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx.2 _) hc⟩

/-- One-step image identity $f(\Gamma_{k, n}) = \Gamma_{k + 1, n - 1}$ for $R_1 > 2$, $k \ge 1$,
and $n \ge 1$. -/
theorem hollowMap_image_gammaN (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    hollowMap h R₁ '' hollowGammaN h R₁ k n = hollowGammaN h R₁ (k + 1) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, hollowGammaN_eq_roundRing h hR₁ hk (m + 1),
    hollowGammaN_eq_roundRing h hR₁ (by omega : 1 ≤ k + 1) m,
    hollowMap_image_roundRing_power h hR₁ hk
      ((hollowOuterRadius_lt hR₁ hk).2.le.trans (gammaInner_mem_V hR₁ hk (m + 1)).1)
      (gammaInner_lt_gammaOuter hR₁ k (m + 1)).le
      ((gammaOuter_mem_V hR₁ hk (m + 1)).2.trans
        (by linarith [sixteen_mul_hollowRadius_lt hR₁ hk, hollowRadius_pos hR₁ k])),
    hollowRadialPow_gammaInner hR₁ k m, hollowRadialPow_gammaOuter hR₁ k m]
/-- Iterated surjectivity $f^{[n]}(\Gamma_{k, n}) = V_{k + n}$ for $R_1 > 2$, $k \ge 1$, and all
$n \in \mathbb{N}$. -/
theorem hollowMap_iterate_gammaN (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (hollowMap h R₁)^[n] '' hollowGammaN h R₁ k n = hollowRingV R₁ (k + n) := by
  induction n generalizing k with
  | zero =>
    rw [Function.iterate_zero, image_id, Nat.add_zero, hollowGammaN_eq_roundRing h hR₁ hk 0]; rfl
  | succ n ih =>
    rw [Function.iterate_succ, image_comp, hollowMap_image_gammaN h hR₁ hk (Nat.le_add_left 1 n),
      Nat.add_sub_cancel, ih (by omega : 1 ≤ k + 1), show k + 1 + n = k + (n + 1) by omega]

private lemma hollowMap_iterate_sphere_gammaInner (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (hollowMap h R₁)^[n] '' sphere 0 (gammaInner R₁ k n) =
      sphere 0 ((3 / 2) * hollowRadius R₁ (k + n)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, image_comp, hollowMap_image_sphere_power h hR₁ hk
        ((hollowOuterRadius_lt hR₁ hk).2.le.trans (gammaInner_mem_V hR₁ hk (n + 1)).1)
        ((gammaInner_mem_V hR₁ hk (n + 1)).2.le.trans
          (by linarith [sixteen_mul_hollowRadius_lt hR₁ hk, hollowRadius_pos hR₁ k])),
      hollowRadialPow_gammaInner hR₁ k n, ih (by omega), show k + 1 + n = k + (n + 1) by omega]
private lemma hollowMap_iterate_sphere_gammaOuter (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (hollowMap h R₁)^[n] '' sphere 0 (gammaOuter R₁ k n) =
      sphere 0 ((5 / 2) * hollowRadius R₁ (k + n)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, image_comp, hollowMap_image_sphere_power h hR₁ hk
        ((hollowOuterRadius_lt hR₁ hk).2.le.trans (gammaOuter_mem_V hR₁ hk (n + 1)).1.le)
        ((gammaOuter_mem_V hR₁ hk (n + 1)).2.trans
          (by linarith [sixteen_mul_hollowRadius_lt hR₁ hk, hollowRadius_pos hR₁ k])),
      hollowRadialPow_gammaOuter hR₁ k n, ih (by omega), show k + 1 + n = k + (n + 1) by omega]

/-- Exact ring modulus formula $\mathrm{mod}\, \Gamma_{k, n} = \log(5 / 3) / \prod_{j = 1}^n
d_{k + j}$ for $R_1 > 2$. -/
theorem roundRingModulus_gammaN {R₁ : ℝ} (hR₁ : 2 < R₁) (k n : ℕ) :
    roundRingModulus (gammaInner R₁ k n) (gammaOuter R₁ k n) =
      Real.log (5 / 3) / ∏ j ∈ Finset.Icc 1 n, (hollowDeg (k + j) : ℝ) :=
  log_gammaOuter_div_gammaInner hR₁ k n
/-- Vanishing of the ring moduli $\mathrm{mod}\, \Gamma_{k, n} \to 0$ as $n \to \infty$ for
$R_1 > 2$ and $k \ge 1$. -/
theorem tendsto_roundRingModulus_gammaN {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n ↦ roundRingModulus (gammaInner R₁ k n) (gammaOuter R₁ k n)) atTop (𝓝 0) := by
  have ht := (gammaRadius_pos hR₁ hk).ne'
  have hdiv : Tendsto (fun n ↦ gammaOuter R₁ k n / gammaInner R₁ k n) atTop (𝓝 1) :=
    div_self ht ▸ (tendsto_gammaOuter hR₁ hk).div (tendsto_gammaInner hR₁ hk) ht
  exact Real.log_one ▸ ((Real.continuousAt_log one_ne_zero).tendsto.comp hdiv).congr fun _ ↦ rfl
/-- The nested intersection $\Gamma_k$ equals the sphere $S(0, t_k)$ of radius `gammaRadius R₁ k`
for $R_1 > 2$ and $k \ge 1$. -/
theorem hollowGamma_eq_sphere (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    hollowGamma h R₁ k = sphere 0 (gammaRadius R₁ k) := by
  rw [hollowGamma_eq_iInter_nat]; ext x
  simp only [mem_iInter, hollowGammaN_eq_roundRing h hR₁ hk, mem_roundRing_iff,
    mem_sphere_zero_iff_norm]
  exact ⟨fun hx ↦ le_antisymm
      (ge_of_tendsto (tendsto_gammaOuter hR₁ hk) (Eventually.of_forall fun n ↦ (hx n).2))
      (le_of_tendsto (tendsto_gammaInner hR₁ hk) (Eventually.of_forall fun n ↦ (hx n).1)),
    fun hx n ↦ ⟨hx ▸ (gammaInner_lt_gammaRadius hR₁ hk n).le,
      hx ▸ (gammaRadius_lt_gammaOuter hR₁ hk n).le⟩⟩

end NestedRingsAndSpheres

/-! ### Blow-up, spherical Julia components, hollow quasi-Fatou components, and main theorem -/

section BlowupJuliaAndHollowComponents

private def prodHollowDeg (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => hollowDeg (k + 1) * prodHollowDeg (k + 1) n
private lemma three_pow_le_prodHollowDeg (k n : ℕ) : 3 ^ n ≤ prodHollowDeg k n := by
  induction n generalizing k with
  | zero => simp [prodHollowDeg]
  | succ n ih =>
    rw [pow_succ', prodHollowDeg]; exact Nat.mul_le_mul (hollowDeg_def (k + 1) ▸
      Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_add_left 1 k)) (ih (k + 1))
private noncomputable def shiftHollowZ (R₁ : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (prodHollowDeg (k + 1) n : ℝ) * Real.log (hollowCoeff R₁ (k + 1)) +
      shiftHollowZ R₁ (k + 1) n

private lemma hollowMap_iterate_zorichMap_gammaN (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {w : E3} (hw : zorichMap h w ∈ hollowGammaN h R₁ k n) :
    (hollowMap h R₁)^[n] (zorichMap h w) =
      zorichMap h ((prodHollowDeg k n : ℝ) • w + WithLp.toLp 2 ![0, 0, shiftHollowZ R₁ k n]) := by
  induction n generalizing k w with
  | zero =>
    have h0 : (WithLp.toLp 2 ![0, 0, (0 : ℝ)] : E3) = 0 := by ext j; fin_cases j <;> simp
    simp [prodHollowDeg, shiftHollowZ, h0]
  | succ n ih =>
    obtain ⟨hwV, hfw⟩ := (mem_hollowGammaN_succ_iff h R₁ k n (zorichMap h w)).mp hw
    let w' : E3 := (hollowDeg (k + 1) : ℝ) • w +
      WithLp.toLp 2 ![0, 0, Real.log (hollowCoeff R₁ (k + 1))]
    have hstep : hollowMap h R₁ (zorichMap h w) = zorichMap h w' := by
      rw [hollowMap_eq_on_power h hR₁ hk ⟨(hollowOuterRadius_lt hR₁ hk).2.le.trans hwV.1,
          hwV.2.trans (by linarith [sixteen_mul_hollowRadius_lt hR₁ hk, hollowRadius_pos hR₁ k])⟩,
        zorichPowerMap_comp_smul_zorichMap h (odd_hollowDeg (k + 1))
          (hollowCoeff_pos hR₁ (k + 1)) w]
    rw [Function.iterate_succ_apply, hstep, ih (by omega) (hstep ▸ hfw)]
    congr 1; ext j; fin_cases j <;> simp [w', prodHollowDeg, shiftHollowZ] <;> ring

/-- Local annular blow-up on $\Gamma_k$: for $R_1 > 2$, $k \ge 1$, $x_0 \in \Gamma_k$, and every
neighborhood $U \in \mathcal{N}_{x_0}$, there exists $N \in \mathbb{N}$ such that
$V_{k + n} \subseteq f^{[n]}(U)$ for all $n \ge N$. -/
theorem hollowMap_blowup (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ hollowGamma h R₁ k)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ∈ 𝓝 x₀) :
    ∃ N : ℕ, ∀ n ≥ N, hollowRingV R₁ (k + n) ⊆ (hollowMap h R₁)^[n] '' U := by
  set tk := gammaRadius R₁ k; have htk_pos : 0 < tk := gammaRadius_pos hR₁ hk
  have hx₀_norm : ‖x₀‖ = tk := by
    rwa [hollowGamma_eq_sphere h hR₁ hk, mem_sphere_zero_iff_norm] at hx₀
  obtain ⟨y₀, rfl⟩ := surjOn_zorichMap h (norm_pos_iff.mp (hx₀_norm.symm ▸ htk_pos))
  have hy₀2 : y₀ 2 = Real.log tk :=
    Real.exp_injective (by rw [← norm_zorichMap h, hx₀_norm, Real.exp_log htk_pos])
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp ((continuous_zorichMap h).continuousAt.preimage_mem_nhds hU)
  let ε : ℝ := δ / 2; have hε : 0 < ε := half_pos hδ
  have ha_lim : Tendsto (fun n ↦ Real.log (gammaInner R₁ k n)) atTop (𝓝 (y₀ 2)) :=
    hy₀2 ▸ (Real.continuousAt_log htk_pos.ne').tendsto.comp (tendsto_gammaInner hR₁ hk)
  have hb_lim : Tendsto (fun n ↦ Real.log (gammaOuter R₁ k n)) atTop (𝓝 (y₀ 2)) :=
    hy₀2 ▸ (Real.continuousAt_log htk_pos.ne').tendsto.comp (tendsto_gammaOuter hR₁ hk)
  have hIcc : Icc (y₀ 2 - ε) (y₀ 2 + ε) ∈ 𝓝 (y₀ 2) := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((ha_lim.eventually hIcc).and (hb_lim.eventually hIcc))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp <|
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually
      (eventually_ge_atTop (2 / ε))
  refine ⟨max N₁ N₂, fun n hn v hv ↦ ?_⟩
  obtain ⟨x, hxΓ, rfl⟩ := (hollowMap_iterate_gammaN h hR₁ hk n).symm ▸ hv
  have hx_rr : gammaInner R₁ k n ≤ ‖x‖ ∧ ‖x‖ ≤ gammaOuter R₁ k n := by
    rwa [hollowGammaN_eq_roundRing h hR₁ hk n, mem_roundRing_iff] at hxΓ
  obtain ⟨z, rfl⟩ :=
    surjOn_zorichMap h (norm_pos_iff.mp ((gammaInner_pos hR₁ k n).trans_le hx_rr.1))
  have hz2_lo : Real.log (gammaInner R₁ k n) ≤ z 2 := by
    rw [← Real.exp_le_exp, Real.exp_log (gammaInner_pos hR₁ k n), ← norm_zorichMap h]; exact hx_rr.1
  have hz2_hi : z 2 ≤ Real.log (gammaOuter R₁ k n) := by
    rw [← Real.exp_le_exp, Real.exp_log (gammaOuter_pos hR₁ k n), ← norm_zorichMap h]; exact hx_rr.2
  obtain ⟨ha_n, hb_n⟩ := hN₁ n (le_of_max_le_left hn)
  have hz2_dist : |z 2 - y₀ 2| ≤ ε := abs_le.mpr ⟨by linarith [ha_n.1], by linarith [hb_n.2]⟩
  let D : ℝ := (prodHollowDeg k n : ℝ)
  have hD_ge3 : (3 : ℝ) ^ n ≤ D := by dsimp only [D]; exact_mod_cast three_pow_le_prodHollowDeg k n
  have hD_pos : 0 < D := (pow_pos (by norm_num : (0 : ℝ) < 3) n).trans_le hD_ge3
  have hDε : 2 ≤ D * ε := (div_le_iff₀ hε).mp ((hN₂ n (le_of_max_le_right hn)).trans hD_ge3)
  let p₀ : ℤ := ⌊(D * z 0 - D * (y₀ 0 - ε)) / 4⌋; let p₁ : ℤ := ⌊(D * z 1 - D * (y₀ 1 - ε)) / 4⌋
  let w : E3 := WithLp.toLp 2 ![(D * z 0 - 4 * (p₀ : ℝ)) / D, (D * z 1 - 4 * (p₁ : ℝ)) / D, z 2]
  have hw_coord : ∀ (i : Fin 2), |w i.castSucc - y₀ i.castSucc| ≤ ε := fun i ↦ by
    have hmod : ∀ (t c : ℝ), let p : ℤ := ⌊(D * t - D * (c - ε)) / 4⌋
        |(D * t - 4 * (p : ℝ)) / D - c| ≤ ε := fun t c ↦ by
      intro p; have hp1 := Int.floor_le ((D * t - D * (c - ε)) / 4)
      have hp2 := Int.lt_floor_add_one ((D * t - D * (c - ε)) / 4)
      exact abs_le.mpr ⟨by rw [le_sub_iff_add_le, le_div_iff₀ hD_pos]; linarith,
        by rw [sub_le_iff_le_add, div_le_iff₀ hD_pos]; linarith⟩
    fin_cases i <;> [exact hmod (z 0) (y₀ 0); exact hmod (z 1) (y₀ 1)]
  have hw_ball : w ∈ ball y₀ δ := by
    rw [mem_ball]
    have s0 := sq_abs (w 0 - y₀ 0) ▸ pow_le_pow_left₀ (abs_nonneg _) (hw_coord 0) 2
    have s1 := sq_abs (w 1 - y₀ 1) ▸ pow_le_pow_left₀ (abs_nonneg _) (hw_coord 1) 2
    have s2 := sq_abs (w 2 - y₀ 2) ▸ pow_le_pow_left₀ (abs_nonneg _) hz2_dist 2
    have hsq : dist w y₀ ^ 2 < δ ^ 2 := by
      rw [dist_eq_norm, norm_sq_fin3]
      change (w 0 - y₀ 0) ^ 2 + (w 1 - y₀ 1) ^ 2 + (w 2 - y₀ 2) ^ 2 < δ ^ 2
      dsimp only [ε] at s0 s1 s2; nlinarith [hδ]
    nlinarith [dist_nonneg (x := w) (y := y₀), hδ]
  have hwΓ : zorichMap h w ∈ hollowGammaN h R₁ k n := by
    rw [hollowGammaN_eq_roundRing h hR₁ hk n, mem_roundRing_iff, norm_zorichMap h]
    simpa [w, norm_zorichMap h] using hx_rr
  refine ⟨zorichMap h w, hball hw_ball, ?_⟩
  rw [hollowMap_iterate_zorichMap_gammaN h hR₁ hk n hwΓ,
    hollowMap_iterate_zorichMap_gammaN h hR₁ hk n hxΓ,
    show D • w + WithLp.toLp 2 ![0, 0, shiftHollowZ R₁ k n] =
      (D • z + WithLp.toLp 2 ![0, 0, shiftHollowZ R₁ k n]) +
        WithLp.toLp 2 ![4 * ((-p₀ : ℤ) : ℝ), 4 * ((-p₁ : ℤ) : ℝ), 0] by
      ext j; fin_cases j <;> simp [w] <;> field_simp [hD_pos.ne'] <;> ring,
    zorichMap_add_four_mul]

/-- Every sphere $\Gamma_k$ ($k \ge 1$, $R_1 > 2$) is contained in `Dynamics.blowupJuliaSet`. -/
theorem hollowGamma_subset_blowupJuliaSet (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ}
    (hk : 1 ≤ k) :
    hollowGamma h R₁ k ⊆ Dynamics.blowupJuliaSet (hollowMap h R₁) := fun x₀ hx₀ ↦ by
  refine Dynamics.mem_blowupJuliaSet_of_forall_nhds_iUnion_eq_univ (by decide : 0 < 3) fun U hU ↦ ?_
  ext z; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨N, hN⟩ := hollowMap_blowup h hR₁ hk hx₀ hU
  obtain ⟨M, hM⟩ := eventually_atTop.mp <|
    (tendsto_hollowRadius hR₁).eventually (eventually_gt_atTop ‖z‖)
  set n := max N M
  have hlt : ‖z‖ < 4 * hollowRadius R₁ (k + n + 1) := by
    linarith [hM (k + n + 1) (by omega), hollowRadius_pos hR₁ (k + n + 1)]
  exact ⟨n + 1, ((hollowMap_akcovering h hR₁ (by omega)).trans <|
    (image_mono (hollowMap_vk_covering h hR₁ (by omega))).trans <|
      (image_mono (image_mono (hN n (le_max_left N M)))).trans_eq <| by
        rw [Function.iterate_succ', Function.iterate_succ', image_comp, image_comp])
    (mem_ball_zero_iff.mpr hlt)⟩

/-- Every closed ring $B_k$ ($k \ge 1$, $R_1 > 2$) is contained in `Dynamics.quasiFatouSet`. -/
theorem hollowRingB_subset_quasiFatouSet (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ}
    (hk : 1 ≤ k) :
    hollowRingB R₁ k ⊆ Dynamics.quasiFatouSet (hollowMap h R₁) := by
  have hiter_B : ∀ (m : ℕ), 1 ≤ m → ∀ j : ℕ,
      (hollowMap h R₁)^[j] '' hollowRingB R₁ m ⊆ hollowRingB R₁ (m + j) := fun m hm j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ', image_comp]
      exact (image_mono ih).trans ((hollowMap_bk h hR₁ (by omega)).trans interior_subset)
  have hint_QF : interior (hollowRingB R₁ (k + 1)) ⊆ Dynamics.quasiFatouSet (hollowMap h R₁) :=
    fun y hy ↦ Dynamics.mem_quasiFatouSet_of_nhds_disjoint_ball (x₀ := 0) (by decide : 2 ≤ 3)
      (by positivity [hollowRadius_pos hR₁ 1] : 0 < 4 * hollowRadius R₁ 1)
      (isOpen_interior.mem_nhds hy) fun j ↦ disjoint_left.mpr fun w hw hball ↦ by
        have hwB := hiter_B (k + 1) (by omega) (j + 1) (image_mono interior_subset hw)
        linarith [hwB.1, mem_ball_zero_iff.mp hball,
          hollowRadius_mono hR₁ le_rfl (by omega : 1 ≤ k + 1 + (j + 1))]
  exact fun x hx ↦ (continuous_hollowMap h hR₁).preimage_quasiFatouSet_subset (by decide : 2 ≤ 3)
    (hint_QF (hollowMap_bk h hR₁ hk (mem_image_of_mem _ hx)))

private lemma preimage_iterate_quasiFatouSet_subset (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁)
    (m : ℕ) :
    ((hollowMap h R₁)^[m]) ⁻¹' Dynamics.quasiFatouSet (hollowMap h R₁) ⊆
      Dynamics.quasiFatouSet (hollowMap h R₁) := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ, preimage_comp]
    exact (preimage_mono ih).trans
      ((continuous_hollowMap h hR₁).preimage_quasiFatouSet_subset (by decide : 2 ≤ 3))

private lemma sphere_gammaInner_subset_quasiFatouSet (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    sphere 0 (gammaInner R₁ k n) ⊆ Dynamics.quasiFatouSet (hollowMap h R₁) := by
  refine (image_subset_iff.mp ?_).trans (preimage_iterate_quasiFatouSet_subset h hR₁ (n + 1))
  rw [Function.iterate_succ', image_comp, hollowMap_iterate_sphere_gammaInner h hR₁ hk n]
  exact (hollowMap_vk_inner h hR₁ (by omega)).trans
    (hollowRingB_subset_quasiFatouSet h hR₁ (by omega))
private lemma sphere_gammaOuter_subset_quasiFatouSet (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    sphere 0 (gammaOuter R₁ k n) ⊆ Dynamics.quasiFatouSet (hollowMap h R₁) := by
  refine (image_subset_iff.mp ?_).trans (preimage_iterate_quasiFatouSet_subset h hR₁ (n + 1))
  rw [Function.iterate_succ', image_comp, hollowMap_iterate_sphere_gammaOuter h hR₁ hk n]
  exact (hollowMap_vk_outer h hR₁ (by omega)).trans
    (hollowRingB_subset_quasiFatouSet h hR₁ (by omega))

/-- Every sphere $\Gamma_k$ ($k \ge 1$, $R_1 > 2$) is a connected component of
`Dynamics.blowupJuliaSet (hollowMap h R₁)`. -/
theorem hollowGamma_connectedComponentIn_blowupJuliaSet (h : ZorichBaseMap) {R₁ : ℝ}
    (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ hollowGamma h R₁ k) :
    connectedComponentIn (Dynamics.blowupJuliaSet (hollowMap h R₁)) x = hollowGamma h R₁ k := by
  let A (m : ℕ) : Set E3 := interior (roundRing (gammaInner R₁ k (m + 1)) (gammaOuter R₁ k (m + 1)))
  have hΓ_pre : IsPreconnected (hollowGamma h R₁ k) :=
    hollowGamma_eq_sphere h hR₁ hk ▸ isPreconnected_sphere_fin3 0 _
  have hΓ_int : ∀ m : ℕ, hollowGamma h R₁ k ⊆ interior (A m) := fun m y hy ↦ by
    rw [hollowGamma_eq_sphere h hR₁ hk, mem_sphere_zero_iff_norm] at hy
    rw [interior_interior, interior_roundRing (gammaInner_pos hR₁ k (m + 1))]
    exact ⟨hy ▸ gammaInner_lt_gammaRadius hR₁ hk (m + 1),
      hy ▸ gammaRadius_lt_gammaOuter hR₁ hk (m + 1)⟩
  have hΓ_eq : (⋂ m : ℕ, closure (A m)) = hollowGamma h R₁ k :=
    Subset.antisymm (hollowGamma_def h R₁ k ▸ iInter_mono fun m ↦
      hollowGammaN_eq_roundRing h hR₁ hk (m + 1) ▸
        (isClosed_roundRing _ _).closure_subset_iff.mpr interior_subset)
      (subset_iInter fun m ↦ (hΓ_int m).trans interior_subset_closure)
  have hfr_disj : ∀ m : ℕ,
      Disjoint (frontier (A m)) (Dynamics.blowupJuliaSet (hollowMap h R₁)) := fun m ↦
    (Dynamics.disjoint_quasiFatouSet_blowupJuliaSet (hollowMap h R₁)).mono_left <|
      (frontier_interior_roundRing_subset (gammaInner_pos hR₁ k (m + 1))).trans
        (union_subset (sphere_gammaInner_subset_quasiFatouSet h hR₁ hk (m + 1))
          (sphere_gammaOuter_subset_quasiFatouSet h hR₁ hk (m + 1)))
  exact Dynamics.connectedComponentIn_eq_self_of_iInter_disjoint_frontier hΓ_pre hx
    (hollowGamma_subset_blowupJuliaSet h hR₁ hk) hΓ_eq hΓ_int hfr_disj

/-- Distinct rings $B_j$ and $B_k$ ($1 \le j < k$, $R_1 > 2$) lie in disjoint quasi-Fatou
components of `hollowMap h R₁`. -/
theorem disjoint_quasiFatouComponent_hollowRingB (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ hollowRingB R₁ j) (hy : y ∈ hollowRingB R₁ k) :
    Disjoint (Dynamics.quasiFatouComponent (hollowMap h R₁) x)
      (Dynamics.quasiFatouComponent (hollowMap h R₁) y) := by
  have hk : 1 ≤ k := by omega
  have hsphere : sphere 0 (gammaRadius R₁ k) ⊆ (Dynamics.quasiFatouSet (hollowMap h R₁))ᶜ := by
    rw [Dynamics.compl_quasiFatouSet, ← hollowGamma_eq_sphere h hR₁ hk]
    exact hollowGamma_subset_blowupJuliaSet h hR₁ hk
  have hx_ball : x ∈ ball 0 (gammaRadius R₁ k) := mem_ball_zero_iff.mpr <| by
    linarith [hx.2, hollowRadius_mono hR₁ (by omega : 1 ≤ j + 1) hjk,
      (gammaRadius_mem_V hR₁ hk).1, hollowRadius_pos hR₁ k]
  have hy_out : gammaRadius R₁ k < dist y 0 := by
    rw [dist_zero_right]; linarith [hy.1, (gammaRadius_mem_V hR₁ hk).2, hollowRadius_pos hR₁ k]
  exact Dynamics.disjoint_connectedComponentIn_of_sphere_subset_compl hsphere hx_ball hy_out

/-- The $k$-th hollow quasi-Fatou component $\Omega_k$ of `hollowMap h R₁`, defined as the
quasi-Fatou component containing $(0, 0, 4 R_k) \in B_k$. -/
noncomputable def hollowOmega (h : ZorichBaseMap) (R₁ : ℝ) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  Dynamics.quasiFatouComponent (hollowMap h R₁) (WithLp.toLp 2 ![0, 0, 4 * hollowRadius R₁ k])
/-- Definitional equation for `hollowOmega`. -/
lemma hollowOmega_def (h : ZorichBaseMap) (R₁ : ℝ) (k : ℕ) :
    hollowOmega h R₁ k = Dynamics.quasiFatouComponent (hollowMap h R₁)
      (WithLp.toLp 2 ![0, 0, 4 * hollowRadius R₁ k]) := rfl

private lemma basePt_mem_hollowRingB {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    (WithLp.toLp 2 ![0, 0, 4 * hollowRadius R₁ k] : E3) ∈ hollowRingB R₁ k := by
  rw [hollowRingB_def, mem_roundRing_iff, norm_zaxis_vec (by positivity [hollowRadius_pos hR₁ k])]
  exact ⟨le_rfl, (four_mul_hollowRadius_lt_quarter hR₁ hk).le⟩
private lemma zaxis_gammaRadius_mem (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ}
    (hk : 1 ≤ k) : WithLp.toLp 2 ![0, 0, gammaRadius R₁ k] ∈ hollowGamma h R₁ k := by
  rw [hollowGamma_eq_sphere h hR₁ hk, mem_sphere_zero_iff_norm,
    norm_zaxis_vec (gammaRadius_pos hR₁ hk).le]

/-- For $R_1 > 2$ and $k \ge 1$, the ring $B_k$ is contained in `hollowOmega h R₁ k`. -/
theorem hollowRingB_subset_hollowOmega (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ}
    (hk : 1 ≤ k) : hollowRingB R₁ k ⊆ hollowOmega h R₁ k :=
  (isPreconnected_roundRing (by positivity [hollowRadius_pos hR₁ k]) _).subset_connectedComponentIn
    (basePt_mem_hollowRingB hR₁ hk) (hollowRingB_subset_quasiFatouSet h hR₁ hk)

/-- For $R_1 > 2$ and $k \ge 1$, `hollowOmega h R₁ k` is a quasi-Fatou component of
`hollowMap h R₁`. -/
theorem isQuasiFatouComponent_hollowOmega (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ}
    (hk : 1 ≤ k) : Dynamics.IsQuasiFatouComponent (hollowMap h R₁) (hollowOmega h R₁ k) :=
  ⟨WithLp.toLp 2 ![0, 0, 4 * hollowRadius R₁ k],
    hollowRingB_subset_quasiFatouSet h hR₁ hk (basePt_mem_hollowRingB hR₁ hk), rfl⟩

/-- Pairwise disjointness of `hollowOmega h R₁ j` and `hollowOmega h R₁ k` for $j \ne k$
($j, k \ge 1$, $R_1 > 2$). -/
theorem ne_hollowOmega_of_ne (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hne : j ≠ k) :
    Disjoint (hollowOmega h R₁ j) (hollowOmega h R₁ k) :=
  (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ disjoint_quasiFatouComponent_hollowRingB h hR₁ hj hlt
      (basePt_mem_hollowRingB hR₁ hj) (basePt_mem_hollowRingB hR₁ hk))
    (fun hgt ↦ (disjoint_quasiFatouComponent_hollowRingB h hR₁ hk hgt
      (basePt_mem_hollowRingB hR₁ hk) (basePt_mem_hollowRingB hR₁ hj)).symm)

/-- `hollowMap h R₁` maps $\Gamma_k$ onto $\Gamma_{k+1}$ for $R_1 > 2$ and $k \ge 1$. -/
theorem hollowGamma_image (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    hollowMap h R₁ '' hollowGamma h R₁ k = hollowGamma h R₁ (k + 1) := by
  rw [hollowGamma_eq_sphere h hR₁ hk, hollowGamma_eq_sphere h hR₁ (by omega : 1 ≤ k + 1),
    hollowMap_image_sphere_power h hR₁ hk
      ((hollowOuterRadius_lt hR₁ hk).2.le.trans (gammaRadius_mem_V hR₁ hk).1.le)
      ((gammaRadius_mem_V hR₁ hk).2.le.trans
        (by linarith [sixteen_mul_hollowRadius_lt hR₁ hk, hollowRadius_pos hR₁ k])),
    hollowRadialPow_gammaRadius hR₁ hk]

/-- For $R_1 > 2$ and $k \ge 1$, `hollowOmega h R₁ k` is bounded. -/
theorem isBounded_hollowOmega (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    Bornology.IsBounded (hollowOmega h R₁ k) := by
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hdisj : Disjoint (hollowOmega h R₁ k) (sphere 0 (gammaRadius R₁ (k + 1))) :=
    hollowGamma_eq_sphere h hR₁ hk1 ▸
      (Dynamics.disjoint_quasiFatouSet_blowupJuliaSet (hollowMap h R₁)).mono
        (Dynamics.quasiFatouComponent_subset_quasiFatouSet _ _)
        (hollowGamma_subset_blowupJuliaSet h hR₁ hk1)
  have hx_ball : (WithLp.toLp 2 ![0, 0, 4 * hollowRadius R₁ k] : E3) ∈
      ball 0 (gammaRadius R₁ (k + 1)) := by
    rw [mem_ball_zero_iff, norm_zaxis_vec (by positivity [hollowRadius_pos hR₁ k])]
    linarith [four_mul_hollowRadius_lt_quarter hR₁ hk, (gammaRadius_mem_V hR₁ hk1).1,
      hollowRadius_pos hR₁ (k + 1)]
  exact Dynamics.isBounded_of_disjoint_sphere_of_mem_ball isPreconnected_connectedComponentIn
    hdisj (hollowRingB_subset_hollowOmega h hR₁ hk (basePt_mem_hollowRingB hR₁ hk)) hx_ball

/-- For $R_1 > 2$ and $k \ge 1$, `hollowOmega h R₁ k` is hollow. -/
theorem isHollow_hollowOmega (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    Dynamics.IsHollow (hollowOmega h R₁ k) := by
  let p : E3 := WithLp.toLp 2 ![0, 0, gammaRadius R₁ k]
  have hsphere : sphere (0 : E3) (4 * hollowRadius R₁ k) ⊆ hollowOmega h R₁ k := fun x hx ↦
    hollowRingB_subset_hollowOmega h hR₁ hk ⟨(mem_sphere_zero_iff_norm.mp hx).ge,
      (mem_sphere_zero_iff_norm.mp hx).le.trans (four_mul_hollowRadius_lt_quarter hR₁ hk).le⟩
  have hp_ball : p ∈ ball 0 (4 * hollowRadius R₁ k) := by
    rw [mem_ball_zero_iff, norm_zaxis_vec (gammaRadius_pos hR₁ hk).le]
    linarith [(gammaRadius_mem_V hR₁ hk).2, hollowRadius_pos hR₁ k]
  have hp_not : p ∉ hollowOmega h R₁ k := fun hpΩ ↦
    disjoint_left.mp (Dynamics.disjoint_quasiFatouSet_blowupJuliaSet (hollowMap h R₁))
      (Dynamics.quasiFatouComponent_subset_quasiFatouSet _ _ hpΩ)
      (hollowGamma_subset_blowupJuliaSet h hR₁ hk (zaxis_gammaRadius_mem h hR₁ hk))
  exact Dynamics.isHollow_of_subset_sphere_of_notMem_ball hsphere hp_ball hp_not

private lemma zaxis_segment_and_spheres_subset_hollowOmega (h : ZorichBaseMap) {R₁ : ℝ}
    (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    {WithLp.toLp 2 ![0, 0, t] | t ∈ Icc (gammaOuter R₁ k n) (gammaInner R₁ (k + 1) n)} ⊆
        hollowOmega h R₁ k ∧
      sphere 0 (gammaOuter R₁ k n) ⊆ hollowOmega h R₁ k ∧
      sphere 0 (gammaInner R₁ (k + 1) n) ⊆ hollowOmega h R₁ k := by
  set a := gammaOuter R₁ k n; set b := gammaInner R₁ (k + 1) n
  have ha0 : 0 ≤ a := (gammaOuter_pos hR₁ k n).le; have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have ha_lt : a < 4 * hollowRadius R₁ k := by
    linarith [(gammaOuter_mem_V hR₁ hk n).2, hollowRadius_pos hR₁ k]
  have hb_gt : 4 * hollowRadius R₁ k < b := by
    linarith [four_mul_hollowRadius_lt_quarter hR₁ hk, (gammaInner_mem_V hR₁ hk1 n).1,
      hollowRadius_pos hR₁ (k + 1)]
  have hab : a ≤ b := (ha_lt.trans hb_gt).le
  let Lkn : Set E3 := {WithLp.toLp 2 ![0, 0, t] | t ∈ Icc a b}
  have hL_QF : Lkn ⊆ Dynamics.quasiFatouSet (hollowMap h R₁) := by
    refine (image_subset_iff.mp ?_).trans (preimage_iterate_quasiFatouSet_subset h hR₁ (n + 1))
    rw [hollowMap_iterate_zaxis_segment h hR₁ (n + 1) ha0 hab]
    have ha_img : (hollowMap h R₁)^[n + 1] (WithLp.toLp 2 ![0, 0, a]) ∈
        hollowRingB R₁ (k + n + 1) := by
      have hsp : (hollowMap h R₁)^[n + 1] '' sphere 0 a ⊆ hollowRingB R₁ (k + n + 1) := by
        rw [Function.iterate_succ', image_comp, hollowMap_iterate_sphere_gammaOuter h hR₁ hk n]
        exact hollowMap_vk_outer h hR₁ (by omega)
      exact hsp (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr (norm_zaxis_vec ha0)))
    have hb_img : (hollowMap h R₁)^[n + 1] (WithLp.toLp 2 ![0, 0, b]) ∈
        hollowRingB R₁ (k + n + 1) := by
      have hsp : (hollowMap h R₁)^[n + 1] '' sphere 0 b ⊆ hollowRingB R₁ (k + n + 1) := by
        rw [Function.iterate_succ', image_comp, hollowMap_iterate_sphere_gammaInner h hR₁ hk1 n,
          show k + 1 + n = k + n + 1 by omega]
        exact hollowMap_vk_inner h hR₁ (by omega)
      exact hsp (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr
        (norm_zaxis_vec (gammaInner_pos hR₁ (k + 1) n).le)))
    rw [hollowMap_iterate_zaxis h hR₁ (n + 1) ha0, hollowRingB_def, mem_roundRing_iff,
      norm_zaxis_vec (hollowRadialMap_iterate_nonneg hR₁ (n + 1) ha0)] at ha_img
    rw [hollowMap_iterate_zaxis h hR₁ (n + 1) (gammaInner_pos hR₁ (k + 1) n).le, hollowRingB_def,
      mem_roundRing_iff, norm_zaxis_vec
        (hollowRadialMap_iterate_nonneg hR₁ (n + 1) (gammaInner_pos hR₁ (k + 1) n).le)] at hb_img
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine hollowRingB_subset_quasiFatouSet h hR₁ (by omega : 1 ≤ k + n + 1) ?_
    rw [hollowRingB_def, mem_roundRing_iff, norm_zaxis_vec
      ((hollowRadialMap_iterate_nonneg hR₁ (n + 1) ha0).trans hs1)]
    exact ⟨ha_img.1.trans hs1, hs2.trans hb_img.2⟩
  have hL_pre : IsPreconnected Lkn := by
    rw [show Lkn = (fun t : ℝ ↦ t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) '' Icc a b by
      ext x; simp only [Lkn, mem_ofPred_eq, mem_image]
      refine ⟨?_, ?_⟩ <;> (rintro ⟨t, ht, rfl⟩; refine ⟨t, ht, ?_⟩; ext j; fin_cases j <;> simp)]
    exact isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
  have hL_Ω : Lkn ⊆ hollowOmega h R₁ k :=
    hL_pre.subset_connectedComponentIn ⟨4 * hollowRadius R₁ k, ⟨ha_lt.le, hb_gt.le⟩, rfl⟩ hL_QF
  have hsp : ∀ (r : ℝ), 0 ≤ r → r ∈ Icc a b →
      sphere 0 r ⊆ Dynamics.quasiFatouSet (hollowMap h R₁) → sphere 0 r ⊆ hollowOmega h R₁ k :=
    fun r hr0 hrI hQF ↦ by
      have hp : WithLp.toLp 2 ![0, 0, r] ∈
          connectedComponentIn (Dynamics.quasiFatouSet (hollowMap h R₁))
            (WithLp.toLp 2 ![0, 0, 4 * hollowRadius R₁ k]) := hL_Ω ⟨r, hrI, rfl⟩
      rw [hollowOmega_def, Dynamics.quasiFatouComponent_def, connectedComponentIn_eq hp]
      exact (isPreconnected_sphere_fin3 0 r).subset_connectedComponentIn
        (mem_sphere_zero_iff_norm.mpr (norm_zaxis_vec hr0)) hQF
  exact ⟨hL_Ω, hsp a ha0 ⟨le_rfl, hab⟩ (sphere_gammaOuter_subset_quasiFatouSet h hR₁ hk n),
    hsp b (gammaInner_pos hR₁ (k + 1) n).le ⟨hab, le_rfl⟩
      (sphere_gammaInner_subset_quasiFatouSet h hR₁ hk1 n)⟩

private lemma sphere_subset_closure_of_tendsto {S : Set E3} {r : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hr_pos : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 t))
    (hsub : ∀ n, sphere 0 (r n) ⊆ S) : sphere 0 t ⊆ closure S := fun y hy ↦ by
  rw [mem_sphere_zero_iff_norm] at hy
  have h1 : Tendsto (fun n ↦ r n / t) atTop (𝓝 1) := by
    simpa [div_self ht.ne'] using hlim.div_const t
  refine mem_closure_of_tendsto (by simpa [one_smul] using h1.smul_const y)
    (Eventually.of_forall fun n ↦ hsub n ?_)
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hr_pos n) ht),
    hy, div_mul_cancel₀ _ ht.ne']

/-- For $R_1 > 2$ and $k \ge 1$, $\Gamma_k$ is a boundary component of `hollowOmega h R₁ k`. -/
theorem isBoundaryComponent_hollowGamma_hollowOmega (h : ZorichBaseMap) {R₁ : ℝ} (hR₁ : 2 < R₁)
    {k : ℕ} (hk : 1 ≤ k) :
    Dynamics.IsBoundaryComponent (hollowGamma h R₁ k) (hollowOmega h R₁ k) := by
  have hx₀Γ := zaxis_gammaRadius_mem h hR₁ hk
  exact Dynamics.isBoundaryComponent_quasiFatouComponent_of_connectedComponentIn_blowupJuliaSet
    (hollowGamma_subset_blowupJuliaSet h hR₁ hk hx₀Γ)
    (hollowGamma_connectedComponentIn_blowupJuliaSet h hR₁ hk hx₀Γ).symm
    (hollowGamma_eq_sphere h hR₁ hk ▸ sphere_subset_closure_of_tendsto (gammaRadius_pos hR₁ hk)
      (gammaOuter_pos hR₁ k) (tendsto_gammaOuter hR₁ hk)
      fun n ↦ (zaxis_segment_and_spheres_subset_hollowOmega h hR₁ hk n).2.1)

/-- For $R_1 > 2$ and $k \ge 1$, $\Gamma_{k+1}$ is a boundary component of `hollowOmega h R₁ k`. -/
theorem isBoundaryComponent_hollowGamma_succ_hollowOmega (h : ZorichBaseMap) {R₁ : ℝ}
    (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    Dynamics.IsBoundaryComponent (hollowGamma h R₁ (k + 1)) (hollowOmega h R₁ k) := by
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hx₀Γ := zaxis_gammaRadius_mem h hR₁ hk1
  exact Dynamics.isBoundaryComponent_quasiFatouComponent_of_connectedComponentIn_blowupJuliaSet
    (hollowGamma_subset_blowupJuliaSet h hR₁ hk1 hx₀Γ)
    (hollowGamma_connectedComponentIn_blowupJuliaSet h hR₁ hk1 hx₀Γ).symm
    (hollowGamma_eq_sphere h hR₁ hk1 ▸ sphere_subset_closure_of_tendsto (gammaRadius_pos hR₁ hk1)
      (gammaInner_pos hR₁ (k + 1)) (tendsto_gammaInner hR₁ hk1)
      fun n ↦ (zaxis_segment_and_spheres_subset_hollowOmega h hR₁ hk n).2.2)

/-- Every vertical half-axis point $(0, 0, t)$ with $t \ge t_1$ ($R_1 > 2$) belongs either to one
of the spherical Julia components $\Gamma_k$ ($k \ge 1$) or to `Dynamics.quasiFatouSet`. -/
theorem zaxis_mem_gamma_or_quasiFatouSet (h : ZorichBaseMap) {R₁ t : ℝ} (hR₁ : 2 < R₁)
    (ht : gammaRadius R₁ 1 ≤ t) :
    WithLp.toLp 2 ![0, 0, t] ∈
      (⋃ k ≥ 1, hollowGamma h R₁ k) ∪ Dynamics.quasiFatouSet (hollowMap h R₁) := by
  classical
  by_cases hmem : ∃ k ≥ 1, t = gammaRadius R₁ k
  · obtain ⟨k, hk, rfl⟩ := hmem
    exact Or.inl (mem_iUnion₂.mpr ⟨k, hk, zaxis_gammaRadius_mem h hR₁ hk⟩)
  · refine Or.inr ?_; push Not at hmem
    have hex : ∃ k : ℕ, 1 ≤ k ∧ t ≤ gammaRadius R₁ (k + 1) := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp <|
        (tendsto_gammaRadius hR₁).eventually (eventually_ge_atTop t)
      exact ⟨max 1 N, le_max_left 1 N, hN (max 1 N + 1) (by omega)⟩
    set k := Nat.find hex; obtain ⟨hk, hle_succ⟩ := Nat.find_spec hex
    have hlt_succ : t < gammaRadius R₁ (k + 1) :=
      lt_of_le_of_ne hle_succ (hmem (k + 1) (by omega))
    have hgt_k : gammaRadius R₁ k < t := by
      rcases eq_or_lt_of_le hk with heq | hk2
      · have hk1 : gammaRadius R₁ k = gammaRadius R₁ 1 := congrArg _ heq.symm
        exact lt_of_le_of_ne (hk1.trans_le ht) (hk1 ▸ (hmem 1 le_rfl).symm)
      · have hmin := Nat.find_min hex (show k - 1 < k by omega)
        rw [show k - 1 + 1 = k by omega] at hmin
        exact lt_of_not_ge fun hge ↦ hmin ⟨by omega, hge⟩
    obtain ⟨n, hn⟩ := eventually_atTop.mp <|
      ((tendsto_gammaOuter hR₁ hk).eventually (eventually_le_nhds hgt_k)).and
        ((tendsto_gammaInner hR₁ (by omega : 1 ≤ k + 1)).eventually (eventually_ge_nhds hlt_succ))
    obtain ⟨hn_out, hn_in⟩ := hn n le_rfl
    exact Dynamics.quasiFatouComponent_subset_quasiFatouSet _ _ <|
      (zaxis_segment_and_spheres_subset_hollowOmega h hR₁ hk n).1 ⟨t, ⟨hn_out, hn_in⟩, rfl⟩

/-- Existence of an entire quasiregular mapping $f : \mathbb{R}^3 \to \mathbb{R}^3$ possessing a
sequence of bounded, hollow quasi-Fatou components $(\Omega_k)_{k \ge 1}$ separated by concentric
spherical Julia components $(\Gamma_k)_{k \ge 1}$ whose radii tend to $+\infty$, with
$f(\Gamma_k) = \Gamma_{k+1}$ and $\Gamma_k, \Gamma_{k+1}$ boundary components of $\Omega_k$. -/
theorem thm_hollow :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Ω Γ : ℕ → Set (EuclideanSpace ℝ (Fin 3))) (t : ℕ → ℝ),
      MeasureTheory.IsQuasiregular f univ ∧ Tendsto t atTop atTop ∧
      ∀ k ≥ 1, 0 < t k ∧ Γ k = sphere 0 (t k) ∧
        (∃ x ∈ Dynamics.blowupJuliaSet f,
          Γ k = connectedComponentIn (Dynamics.blowupJuliaSet f) x) ∧
        f '' Γ k = Γ (k + 1) ∧ Dynamics.IsQuasiFatouComponent f (Ω k) ∧
        Bornology.IsBounded (Ω k) ∧ Dynamics.IsHollow (Ω k) ∧
        Dynamics.IsBoundaryComponent (Γ k) (Ω k) ∧
        Dynamics.IsBoundaryComponent (Γ (k + 1)) (Ω k) := by
  have hR₁ : (2 : ℝ) < 3 := by norm_num
  refine ⟨hollowMap stdZorichBaseMap 3, hollowOmega stdZorichBaseMap 3,
    hollowGamma stdZorichBaseMap 3, gammaRadius 3,
    isQuasiregular_hollowMap stdZorichBaseMap hR₁, tendsto_gammaRadius hR₁, fun k hk ↦ ?_⟩
  have hx₀Γ := zaxis_gammaRadius_mem stdZorichBaseMap hR₁ hk
  exact ⟨gammaRadius_pos hR₁ hk, hollowGamma_eq_sphere stdZorichBaseMap hR₁ hk,
    ⟨_, hollowGamma_subset_blowupJuliaSet stdZorichBaseMap hR₁ hk hx₀Γ,
      (hollowGamma_connectedComponentIn_blowupJuliaSet stdZorichBaseMap hR₁ hk hx₀Γ).symm⟩,
    hollowGamma_image stdZorichBaseMap hR₁ hk,
    isQuasiFatouComponent_hollowOmega stdZorichBaseMap hR₁ hk,
    isBounded_hollowOmega stdZorichBaseMap hR₁ hk,
    isHollow_hollowOmega stdZorichBaseMap hR₁ hk,
    isBoundaryComponent_hollowGamma_hollowOmega stdZorichBaseMap hR₁ hk,
    isBoundaryComponent_hollowGamma_succ_hollowOmega stdZorichBaseMap hR₁ hk⟩

/-- Zero-indexed formulation of `thm_hollow`, shifting $(\Omega_{k+1}, \Gamma_{k+1}, t_{k+1})$ to
all $k \in \mathbb{N}$. -/
theorem thm_hollow_nat :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Ω Γ : ℕ → Set (EuclideanSpace ℝ (Fin 3))) (t : ℕ → ℝ),
      MeasureTheory.IsQuasiregular f univ ∧ Tendsto t atTop atTop ∧
      ∀ k : ℕ, 0 < t k ∧ Γ k = sphere 0 (t k) ∧
        (∃ x ∈ Dynamics.blowupJuliaSet f,
          Γ k = connectedComponentIn (Dynamics.blowupJuliaSet f) x) ∧
        f '' Γ k = Γ (k + 1) ∧ Dynamics.IsQuasiFatouComponent f (Ω k) ∧
        Bornology.IsBounded (Ω k) ∧ Dynamics.IsHollow (Ω k) ∧
        Dynamics.IsBoundaryComponent (Γ k) (Ω k) ∧
        Dynamics.IsBoundaryComponent (Γ (k + 1)) (Ω k) := by
  obtain ⟨f, Ω, Γ, t, hqr, ht, hall⟩ := thm_hollow
  exact ⟨f, fun k ↦ Ω (k + 1), fun k ↦ Γ (k + 1), fun k ↦ t (k + 1), hqr,
    ht.comp (tendsto_add_atTop_nat 1), fun k ↦ hall (k + 1) (Nat.le_add_left 1 k)⟩

end BlowupJuliaAndHollowComponents

end Papers.arxiv_2411_10190
