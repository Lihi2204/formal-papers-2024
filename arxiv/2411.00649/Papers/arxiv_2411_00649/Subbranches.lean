module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Busenhart, "Geometric Aspects to
   Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings", arXiv:2411.00649,
   https://arxiv.org/abs/2411.00649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2411_00649.ZRings

import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Order.IntermediateValue

/-!
# Imaginary-Unit Operators, Subbranches, and Closed Branches

Formalization of Section 4.2 (from `\label{fact_area}` onward) and Section 4.3 up to
`\label{lem_sub_closed_branch}` of Chris Busenhart, *Geometric Aspects to Diophantine Equations of
the Form $x^2 + zxy + y^2 = M$ and $z$-Rings* (`arXiv:2411.00649v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2411.00649».fact_area`, `Papers.«arxiv-2411.00649».proposition_prop_iz`,
  `Papers.«arxiv-2411.00649».ex_mult_with_imaginary_unit`,
  `Papers.«arxiv-2411.00649».ex_properties_In`, `Papers.«arxiv-2411.00649».coro_In`: area
  scaling and six-part properties of $\mathrm{I}_+$ and $\mathrm{I}_-$.
- `Papers.«arxiv-2411.00649».subbranch`, `Papers.«arxiv-2411.00649».example_subbranch_s10`,
  `Papers.«arxiv-2411.00649».closedBranch`, `Papers.«arxiv-2411.00649».abs_realOrientedArea_add_le`,
  `Papers.«arxiv-2411.00649».fact_ineq_concave`,
  `Papers.«arxiv-2411.00649».example_fact_ineq_eq_of_two`: subbranches, closed branch segments,
  and the oriented-area concavity inequality.
- `Papers.«arxiv-2411.00649».lem_branch_rules`, `Papers.«arxiv-2411.00649».lem_sub_closed_branch`:
  equivariance under $\mathrm{I}_\pm^n$ and $\Phi$, and subbranch/closed-branch containment.

## Source correspondence

- Sec. 4.2, Fact 4.10 (`\label{fact_area}`, line 901): `fact_area`.
- Sec. 4.2, Prop. 4.11 (`\label{proposition_prop_iz}`, line 905): `norm_Ipos`,
  `Ipos_image_levelSet`, `IsBranch.Ipos_image`, `volume_toPlane_image_Ipos`,
  `realOrientedArea_Ipos`, `realOrientedArea_self_Ipos`, `Ipos_image_range_toRealZRing`,
  `Ipos_image_compl_range_toRealZRing`, `dvd_re_and_im_omega_mul_iff`, `proposition_prop_iz`.
- Sec. 4.2, Exs. 4.12–4.13 (`\label{ex_mult_with_imaginary_unit}`, `\label{ex_properties_In}`):
  `ex_mult_with_imaginary_unit`, `ex_properties_In`.
- Sec. 4.2, Cor. 4.14 (`\label{coro_In}`, line 1156): `norm_Ineg`, `Ineg_image_levelSet`,
  `IsBranch.Ineg_image`, `volume_toPlane_image_Ineg`, `realOrientedArea_Ineg`,
  `realOrientedArea_Ineg_self`, `Ineg_image_range_toRealZRing`,
  `Ineg_image_compl_range_toRealZRing`, `dvd_re_and_im_neg_omega_mul_iff`, `coro_In`.
- Sec. 4.3, Defs. 4.15 & 4.17, Exs. 4.16 & 4.19, Fact 4.18 (`\label{fact_ineq_concave}`, line
  1379): `subbranch`, `example_subbranch_s10`, `closedBranch`, `abs_realOrientedArea_add_le`,
  `fact_ineq_concave`, `example_fact_ineq_eq_of_two`.
- Sec. 4.3, Lems. 4.20–4.21 (`\label{lem_branch_rules}`, `\label{lem_sub_closed_branch}`, lines
  1487–1561): `lem_branch_rules`, `lem_sub_closed_branch`.
-/

public section

namespace Papers.arxiv_2411_00649

open scoped QuadraticAlgebra unitInterval

/-! ### Polarized bilinear form, permutation helpers, and path-connected branch classification -/

private theorem perm_apply_inv_self {α : Type*} (e : Equiv.Perm α) (x : α) : e (e⁻¹ x) = x :=
  e.apply_symm_apply x
private theorem perm_zpow_cancel {α : Type*} (e : Equiv.Perm α) (n : ℤ) (x : α) :
    (e ^ n) ((e ^ (-n)) x) = x := by
  rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
private theorem perm_zpow_inv_of_eq₂ {α β : Type*} (e : Equiv.Perm α) (f : α → α → β)
    (hf : ∀ x y, f (e x) (e y) = f x y) (n : ℤ) (x y : α) :
    f ((e ^ n) x) ((e ^ n) y) = f x y := by
  have hinv : ∀ u v, f (e⁻¹ u) (e⁻¹ v) = f u v := fun u v ↦ by
    have h := hf (e⁻¹ u) (e⁻¹ v); rw [perm_apply_inv_self, perm_apply_inv_self] at h; exact h.symm
  induction n using Int.induction_on generalizing x y with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hf]
  | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hinv]
private theorem perm_zpow_inv_of_eq {α β : Type*} (e : Equiv.Perm α) (f : α → β)
    (hf : ∀ x, f (e x) = f x) (n : ℤ) (x : α) : f ((e ^ n) x) = f x :=
  perm_zpow_inv_of_eq₂ e (fun u _ ↦ f u) (fun u _ ↦ hf u) n x x
private theorem perm_zpow_mem_of_image_eq {α : Type*} (e : Equiv.Perm α) {S : Set α}
    (hS : e '' S = S) (n : ℤ) {x : α} (hx : x ∈ S) : (e ^ n) x ∈ S := by
  have hiff : ∀ y, (e y ∈ S) = (y ∈ S) := fun y ↦ propext
    ⟨fun h ↦ by rw [← hS] at h; obtain ⟨u, hu, hu'⟩ := h; rwa [e.injective hu'] at hu,
     fun h ↦ by rw [← hS]; exact ⟨y, h, rfl⟩⟩
  exact (perm_zpow_inv_of_eq e (· ∈ S) hiff n x).symm ▸ hx
private theorem perm_image_eq_of_mem_iff {α : Type*} (e : Equiv.Perm α) {S : Set α}
    (hiff : ∀ x, e x ∈ S ↔ x ∈ S) : e '' S = S := by
  ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact (hiff y).mpr hy,
    fun hx ↦ ⟨e⁻¹ x, (hiff _).mp (by rwa [perm_apply_inv_self]), perm_apply_inv_self e x⟩⟩
private theorem perm_zpow_image_of_iff {α : Type*} (e : Equiv.Perm α) (S : α → Set α) (n : ℤ)
    (hiff : ∀ x y, (e ^ n) y ∈ S ((e ^ n) x) ↔ y ∈ S x) (x : α) :
    (e ^ n) '' S x = S ((e ^ n) x) := by
  ext y; exact ⟨by rintro ⟨u, hu, rfl⟩; exact (hiff x u).mpr hu,
    fun hy ↦ ⟨(e ^ (-n)) y, (hiff x _).mp (by rwa [perm_zpow_cancel]), perm_zpow_cancel e n y⟩⟩
private theorem two_le_abs_of_notMem_three {z : ℤ} (hz : z ∉ ({-1, 0, 1} : Set ℤ)) : 2 ≤ |z| := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz; exact le_abs.mpr (by omega)
/-- `Ipos z` commutes with negation. -/
theorem Ipos_neg (z : ℤ) (α : RealZRing z) : Ipos z (-α) = -Ipos z α := by
  rw [Ipos_apply, mul_neg, ← Ipos_apply]
/-- `Ipos z` applied to `(Ipos z ^ n) α` equals `(Ipos z ^ (n + 1)) α`. -/
theorem Ipos_apply_zpow (z n : ℤ) (α : RealZRing z) :
    Ipos z ((Ipos z ^ n) α) = (Ipos z ^ (n + 1)) α := by
  change ((Ipos z ^ (1 : ℤ)) * (Ipos z ^ n)) α = _; rw [← zpow_add, add_comm]

private def bForm {z : ℤ} (u v : RealZRing z) : ℝ :=
  2 * u.re * v.re + (z : ℝ) * (u.re * v.im + u.im * v.re) + 2 * u.im * v.im
private theorem bForm_comm {z : ℤ} (u v : RealZRing z) : bForm u v = bForm v u := by
  dsimp only [bForm]; ring
private theorem bForm_neg_left {z : ℤ} (u v : RealZRing z) : bForm (-u) v = -bForm u v := by
  dsimp only [bForm]; simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring
private theorem bForm_Phi {z : ℤ} (u v : RealZRing z) : bForm (Phi z u) (Phi z v) = bForm u v := by
  dsimp only [bForm]; simp only [re_Phi, im_Phi, Int.cast_neg]; ring
private theorem bForm_sq_ge {z M : ℤ} (hz : 2 ≤ |z|) {u v : RealZRing z}
    (hu : u ∈ levelSet z M) (hv : v ∈ levelSet z M) : 4 * (M : ℝ) ^ 2 ≤ bForm u v ^ 2 := by
  have hz_sq : 0 ≤ (z : ℝ) ^ 2 - 4 := by
    have : (2 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hz
    nlinarith [sq_abs (z : ℝ)]
  have hid :
      bForm u v ^ 2 - ((z : ℝ) ^ 2 - 4) * realOrientedArea u v ^ 2 = 4 * u.norm * v.norm := by
    dsimp only [bForm]; rw [realOrientedArea_def, realZRing_norm_eq, realZRing_norm_eq]; ring
  rw [mem_levelSet_iff.mp hu, mem_levelSet_iff.mp hv] at hid
  nlinarith [sq_nonneg (realOrientedArea u v)]
private theorem two_mul_norm_mul_orientedArea {z : ℤ} (α₁ α₂ δ : RealZRing z) :
    2 * δ.norm * realOrientedArea α₁ α₂ =
      bForm α₂ δ * realOrientedArea α₁ δ + bForm α₁ δ * realOrientedArea δ α₂ := by
  dsimp only [bForm]
  rw [realZRing_norm_eq, realOrientedArea_def, realOrientedArea_def, realOrientedArea_def]; ring
private theorem bForm_eq_sub_Ipos {z : ℤ} (α γ : RealZRing z) :
    bForm α γ = (z : ℝ) * realOrientedArea α γ - 2 * realOrientedArea (Ipos z α) γ := by
  dsimp only [bForm]; simp only [realOrientedArea_def, re_Ipos, im_Ipos]; ring
private theorem bForm_self_Ipos {z : ℤ} (α : RealZRing z) :
    bForm α (Ipos z α) = (z : ℝ) * α.norm := by
  dsimp only [bForm]; rw [re_Ipos, im_Ipos, realZRing_norm_eq]; ring

private theorem joinedIn_of_curve {F : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : Continuous γ) (hmem : ∀ s : ℝ, s ∈ I → γ ((1 - s) * a + s * b) ∈ F) :
    JoinedIn F (γ a) (γ b) :=
  JoinedIn.ofLine (f := fun s ↦ γ ((1 - s) * a + s * b)) (hγ.comp (by fun_prop)).continuousOn
    (by simp) (by simp) (by rintro _ ⟨s, hs, rfl⟩; exact hmem s hs)

private theorem same_sign_of_joinedIn {F : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ p ∈ F, f p ≠ 0) {x y : ℝ × ℝ} (h : JoinedIn F x y) : 0 < f x * f y := by
  obtain ⟨hx, _⟩ := h.mem
  have hconn := ((isPathConnected_pathComponentIn hx).image hf).isConnected
  have hfx : f x ∈ f '' pathComponentIn F x := ⟨x, mem_pathComponentIn_self hx, rfl⟩
  have hfy : f y ∈ f '' pathComponentIn F x := ⟨y, h, rfl⟩
  by_contra hle; push Not at hle
  obtain ⟨p, hp, hfp⟩ : (0 : ℝ) ∈ f '' pathComponentIn F x := by
    rcases lt_or_gt_of_ne (h0 x hx) with hneg | hpos
    · exact hconn.Icc_subset hfx hfy ⟨hneg.le, by nlinarith⟩
    · exact hconn.Icc_subset hfy hfx ⟨by nlinarith, hpos.le⟩
  exact h0 p (pathComponentIn_subset hp) hfp

private theorem mem_branchOf_iff_of_hyperbola {z M : ℤ} {u v : ℝ × ℝ → ℝ}
    (hu : Continuous u) {inv : ℝ → ℝ → RealZRing z}
    (hinv_c : Continuous fun p : ℝ × ℝ ↦ toPlane z (inv p.1 p.2))
    (hinv_eq : ∀ γ, inv (u (toPlane z γ)) (v (toPlane z γ)) = γ)
    (hinv_uv : ∀ s t, u (toPlane z (inv s t)) = s ∧ v (toPlane z (inv s t)) = t)
    {A B C : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C)
    (hEq : ∀ γ, γ ∈ levelSet z M ↔ A * (u (toPlane z γ)) ^ 2 - B * (v (toPlane z γ)) ^ 2 = C)
    {α β : RealZRing z} (hα : α ∈ levelSet z M) (hβ : β ∈ levelSet z M) :
    β ∈ branchOf z M α ↔
      0 < A * u (toPlane z α) * u (toPlane z β) - B * v (toPlane z α) * v (toPlane z β) := by
  have hu_ne : ∀ p ∈ toPlane z '' levelSet z M, u p ≠ 0 := by
    rintro _ ⟨γ, hγ, rfl⟩ h0; have h := (hEq γ).mp hγ; rw [h0] at h
    nlinarith [sq_nonneg (v (toPlane z γ))]
  let rad : ℝ → ℝ := fun t ↦ Real.sqrt ((C + B * t ^ 2) / A)
  let γp : ℝ → ℝ × ℝ := fun t ↦ toPlane z (inv (rad t) t)
  let γn : ℝ → ℝ × ℝ := fun t ↦ toPlane z (inv (-rad t) t)
  have hrad_sq : ∀ t, A * rad t ^ 2 = C + B * t ^ 2 := fun t ↦ by
    dsimp only [rad]
    rw [Real.sq_sqrt (div_nonneg (by nlinarith [sq_nonneg t]) hA.le), mul_div_cancel₀ _ hA.ne']
  have hmem : ∀ t, γp t ∈ toPlane z '' levelSet z M ∧ γn t ∈ toPlane z '' levelSet z M := fun t ↦
    ⟨⟨_, (hEq _).mpr (by rw [(hinv_uv _ _).1, (hinv_uv _ _).2, hrad_sq]; ring), rfl⟩,
     ⟨_, (hEq _).mpr (by rw [(hinv_uv _ _).1, (hinv_uv _ _).2, neg_sq, hrad_sq]; ring), rfl⟩⟩
  have hpt : ∀ γ ∈ levelSet z M, (0 < u (toPlane z γ) → toPlane z γ = γp (v (toPlane z γ))) ∧
      (u (toPlane z γ) < 0 → toPlane z γ = γn (v (toPlane z γ))) := fun γ hγ ↦ by
    have hsq : u (toPlane z γ) ^ 2 = rad (v (toPlane z γ)) ^ 2 := by
      have h1 := (hEq γ).mp hγ; have h2 := hrad_sq (v (toPlane z γ)); nlinarith
    have hnn := Real.sqrt_nonneg ((C + B * (v (toPlane z γ)) ^ 2) / A)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
    · exact ⟨fun _ ↦ by dsimp only [γp]; rw [← heq, hinv_eq], fun h ↦ by linarith⟩
    · exact ⟨fun h ↦ by linarith, fun _ ↦ by dsimp only [γn]; rw [← heq, hinv_eq]⟩
  have hiff_u : β ∈ branchOf z M α ↔ 0 < u (toPlane z α) * u (toPlane z β) := by
    refine ⟨fun h ↦ same_sign_of_joinedIn hu hu_ne (mem_branchOf_iff.mp h),
      fun hprod ↦ mem_branchOf_iff.mpr ?_⟩
    have hrad_c : Continuous rad := by dsimp only [rad]; fun_prop
    rcases lt_or_gt_of_ne (hu_ne _ ⟨α, hα, rfl⟩) with hneg | hpos
    · rw [(hpt α hα).2 hneg, (hpt β hβ).2 (by nlinarith)]
      exact joinedIn_of_curve (hinv_c.comp (hrad_c.neg.prodMk continuous_id)) fun s _ ↦ (hmem _).2
    · rw [(hpt α hα).1 hpos, (hpt β hβ).1 (by nlinarith)]
      exact joinedIn_of_curve (hinv_c.comp (hrad_c.prodMk continuous_id)) fun s _ ↦ (hmem _).1
  rw [hiff_u]
  set x := A * u (toPlane z α) * u (toPlane z β); set y := B * v (toPlane z α) * v (toPlane z β)
  have hlt : y ^ 2 < x ^ 2 := by
    have hαe := (hEq α).mp hα; have hβe := (hEq β).mp hβ
    have hdiff : x ^ 2 - y ^ 2 =
        C ^ 2 + C * B * (v (toPlane z α) ^ 2 + v (toPlane z β) ^ 2) := by
      have hx2 : x ^ 2 = (A * u (toPlane z α) ^ 2) * (A * u (toPlane z β) ^ 2) := by ring
      rw [hx2, show A * u (toPlane z α) ^ 2 = C + B * v (toPlane z α) ^ 2 by linarith,
        show A * u (toPlane z β) ^ 2 = C + B * v (toPlane z β) ^ 2 by linarith]; ring
    nlinarith [sq_pos_of_pos hC, mul_nonneg (mul_nonneg hC.le hB)
      (add_nonneg (sq_nonneg (v (toPlane z α))) (sq_nonneg (v (toPlane z β))))]
  have habs : |y| < |x| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg y) hlt
  rw [show (0 < u (toPlane z α) * u (toPlane z β)) ↔ 0 < x by
    dsimp only [x]; rw [mul_assoc]; exact (mul_pos_iff_of_pos_left hA).symm]
  refine ⟨fun hx ↦ by rw [abs_of_pos hx] at habs; linarith [le_abs_self y], fun hxy ↦ ?_⟩
  by_contra hle; push Not at hle; rw [abs_of_nonpos hle] at habs; linarith [neg_le_abs y]

private theorem branchOf_zero_eq_levelSet (z : ℤ) {α : RealZRing z} (hα : α ∈ levelSet z 0) :
    branchOf z 0 α = levelSet z 0 := by
  have hjoin : ∀ β ∈ levelSet z 0, JoinedIn (toPlane z '' levelSet z 0) (0, 0) (toPlane z β) := by
    intro β hβ; rw [mem_levelSet_iff] at hβ
    simpa [toPlane_apply] using joinedIn_of_curve (F := toPlane z '' levelSet z 0)
      (γ := fun t : ℝ ↦ (t * β.re, t * β.im)) (a := 0) (b := 1) (by fun_prop) fun s _ ↦
        ⟨((1 - s) * 0 + s * 1) • β, by
          rw [mem_levelSet_iff, QuadraticAlgebra.norm_smul, smul_eq_mul, hβ]; simp,
          by ext <;> simp⟩
  ext β; exact ⟨(branchOf_subset_levelSet z 0 α ·),
    fun hβ ↦ mem_branchOf_iff.mpr ((hjoin α hα).symm.trans (hjoin β hβ))⟩

/-- For $|z| \le 1$ and $M > 0$, `levelSet z M` consists of a single path-connected branch. -/
theorem branchOf_eq_levelSet_of_abs_le_one {z M : ℤ} (hz : |z| ≤ 1) (hM : 0 < M)
    {α : RealZRing z} (hα : α ∈ levelSet z M) : branchOf z M α = levelSet z M := by
  have hz_sq : (z : ℝ) ^ 2 ≤ 1 := by
    have hz_int : z ^ 2 ≤ 1 := by have := abs_le.mp hz; nlinarith
    exact_mod_cast hz_int
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let c2 : ℝ := (4 - (z : ℝ) ^ 2) / 4; have hc2_pos : 0 < c2 := by dsimp only [c2]; linarith
  let ymax : ℝ := Real.sqrt ((M : ℝ) / c2)
  have hymax_sq : c2 * ymax ^ 2 = (M : ℝ) := by
    dsimp only [ymax]; rw [Real.sq_sqrt (div_nonneg hM_pos.le hc2_pos.le)]; field_simp [hc2_pos.ne']
  let γp : ℝ → ℝ × ℝ := fun y ↦ (Real.sqrt ((M : ℝ) - c2 * y ^ 2) - (z : ℝ) / 2 * y, y)
  let γn : ℝ → ℝ × ℝ := fun y ↦ (-Real.sqrt ((M : ℝ) - c2 * y ^ 2) - (z : ℝ) / 2 * y, y)
  have hmem_curve : ∀ y : ℝ, y ^ 2 ≤ ymax ^ 2 →
      γp y ∈ toPlane z '' levelSet z M ∧ γn y ∈ toPlane z '' levelSet z M := fun y hy ↦ by
    have hsq := Real.sq_sqrt (show 0 ≤ (M : ℝ) - c2 * y ^ 2 by nlinarith)
    refine ⟨⟨⟨(γp y).1, y⟩, ?_, by rw [toPlane_apply]⟩, ⟨⟨(γn y).1, y⟩, ?_, by rw [toPlane_apply]⟩⟩
      <;> (rw [mem_levelSet_iff, realZRing_norm_eq]; dsimp only [γp, γn, c2] at hsq ⊢; nlinarith)
  have hmeet : γp ymax = γn ymax := by
    dsimp only [γp, γn]; rw [hymax_sq, sub_self, Real.sqrt_zero, neg_zero]
  have hjoin_top : ∀ β ∈ levelSet z M,
      JoinedIn (toPlane z '' levelSet z M) (toPlane z β) (γp ymax) := fun β hβ ↦ by
    rw [mem_levelSet_iff, realZRing_norm_eq] at hβ
    have hcomp : (β.re + (z : ℝ) / 2 * β.im) ^ 2 = (M : ℝ) - c2 * β.im ^ 2 := by
      dsimp only [c2]; linarith
    have hrad : 0 ≤ (M : ℝ) - c2 * β.im ^ 2 := hcomp ▸ sq_nonneg _
    have hy_sq : β.im ^ 2 ≤ ymax ^ 2 := le_of_mul_le_mul_left (by linarith) hc2_pos
    have hy_abs : -ymax ≤ β.im ∧ β.im ≤ ymax := by
      have hyn : 0 ≤ ymax := Real.sqrt_nonneg _
      refine abs_le.mp (le_of_not_gt fun hgt ↦ ?_)
      have hlt : ymax ^ 2 < |β.im| ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hyn, abs_abs])
      rw [sq_abs] at hlt; linarith
    have hseg : ∀ s : ℝ, s ∈ I → ((1 - s) * β.im + s * ymax) ^ 2 ≤ ymax ^ 2 := fun s ⟨_, _⟩ ↦ by
      have : -ymax ≤ (1 - s) * β.im + s * ymax := by nlinarith [hy_abs.1]
      have : (1 - s) * β.im + s * ymax ≤ ymax := by nlinarith [hy_abs.2]
      nlinarith
    have hsqrt_sq : (β.re + (z : ℝ) / 2 * β.im) ^ 2 = (Real.sqrt ((M : ℝ) - c2 * β.im ^ 2)) ^ 2 :=
      by rw [Real.sq_sqrt hrad, hcomp]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqrt_sq with hpos | hneg
    · rw [show toPlane z β = γp β.im by
        rw [toPlane_apply]; dsimp only [γp]; ext <;> [linarith; rfl]]
      exact joinedIn_of_curve (by dsimp only [γp]; fun_prop) fun s hs ↦ (hmem_curve _ (hseg s hs)).1
    · rw [show toPlane z β = γn β.im by
        rw [toPlane_apply]; dsimp only [γn]; ext <;> [linarith; rfl], hmeet]
      exact joinedIn_of_curve (by dsimp only [γn]; fun_prop) fun s hs ↦ (hmem_curve _ (hseg s hs)).2
  ext β; exact ⟨(branchOf_subset_levelSet z M α ·),
    fun hβ ↦ mem_branchOf_iff.mpr ((hjoin_top α hα).trans (hjoin_top β hβ).symm)⟩

private theorem mem_branchOf_iff_bForm_pos {z M : ℤ} (hz : 2 ≤ |z|) (hM : M ≠ 0)
    {α β : RealZRing z} (hα : α ∈ levelSet z M) (hβ : β ∈ levelSet z M) :
    β ∈ branchOf z M α ↔ 0 < (M : ℝ) * bForm α β := by
  have hpos_z : ∀ {z' : ℤ}, 2 ≤ z' → ∀ {α' β' : RealZRing z'},
      α' ∈ levelSet z' M → β' ∈ levelSet z' M →
      (β' ∈ branchOf z' M α' ↔ 0 < (M : ℝ) * bForm α' β') := fun {z'} hz' α' β' hα' hβ' ↦ by
    have hzR : (2 : ℝ) ≤ (z' : ℝ) := by exact_mod_cast hz'
    rcases lt_trichotomy M 0 with hM_neg | rfl | hM_pos
    · rcases eq_or_lt_of_le hz' with rfl | hz3
      · rw [(ex_non_neg_sol (by decide : |(2 : ℤ)| ≤ 2) hM_neg).1] at hα'; exact False.elim hα'
      · have hz3R : (3 : ℝ) ≤ (z' : ℝ) := by exact_mod_cast hz3
        have hM' : (M : ℝ) < 0 := by exact_mod_cast hM_neg
        have hiff := mem_branchOf_iff_of_hyperbola (z := z') (M := M) (u := fun p ↦ p.1 - p.2)
          (v := fun p ↦ p.1 + p.2) (by fun_prop) (inv := fun s t ↦ ⟨(t + s) / 2, (t - s) / 2⟩)
          (by simp only [toPlane_apply]; fun_prop)
          (fun γ ↦ by ext <;> (simp only [fst_toPlane, snd_toPlane]; ring))
          (fun s t ↦ ⟨by simp only [fst_toPlane, snd_toPlane]; ring,
            by simp only [fst_toPlane, snd_toPlane]; ring⟩)
          (A := (z' : ℝ) - 2) (B := (z' : ℝ) + 2) (C := -4 * (M : ℝ))
          (by linarith) (by linarith) (by linarith)
          (fun γ ↦ by rw [mem_levelSet_iff, realZRing_norm_eq]; simp only [fst_toPlane, snd_toPlane]
                      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩) hα' hβ'
        rw [hiff]; simp only [fst_toPlane, snd_toPlane]
        rw [show ((z' : ℝ) - 2) * (α'.re - α'.im) * (β'.re - β'.im) -
            ((z' : ℝ) + 2) * (α'.re + α'.im) * (β'.re + β'.im) = -2 * bForm α' β' by
          dsimp only [bForm]; ring]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    · exact absurd rfl hM
    · have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hiff := mem_branchOf_iff_of_hyperbola (z := z') (M := M)
        (u := fun p ↦ 2 * p.1 + (z' : ℝ) * p.2) (v := fun p ↦ p.2) (by fun_prop)
        (inv := fun s t ↦ ⟨(s - (z' : ℝ) * t) / 2, t⟩)
        (by simp only [toPlane_apply]; fun_prop)
        (fun γ ↦ QuadraticAlgebra.ext (by simp only [fst_toPlane, snd_toPlane]; ring)
          (snd_toPlane z' γ))
        (fun s t ↦ ⟨by simp only [fst_toPlane, snd_toPlane]; ring, snd_toPlane z' _⟩)
        (A := 1) (B := (z' : ℝ) ^ 2 - 4) (C := 4 * (M : ℝ))
        (by norm_num) (by nlinarith) (by linarith)
        (fun γ ↦ by rw [mem_levelSet_iff, realZRing_norm_eq]; simp only [fst_toPlane, snd_toPlane]
                    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩) hα' hβ'
      rw [hiff]; simp only [fst_toPlane, snd_toPlane]
      rw [show 1 * (2 * α'.re + (z' : ℝ) * α'.im) * (2 * β'.re + (z' : ℝ) * β'.im) -
          ((z' : ℝ) ^ 2 - 4) * α'.im * β'.im = 2 * bForm α' β' by dsimp only [bForm]; ring]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rcases le_abs.mp hz with hz_ge | hz_le
  · exact hpos_z hz_ge hα hβ
  · have hmem : β ∈ branchOf z M α ↔ Phi z β ∈ branchOf (-z) M (Phi z α) := by
      rw [← Phi_image_branchOf, (Phi z).injective.mem_set_image]
    rw [hmem, hpos_z hz_le (by simpa using hα) (by simpa using hβ), bForm_Phi]

/-- For $z \ge 0$ and $M < 0$, every element of `levelSet z M` lies strictly in the second or
fourth quadrant (`re * im < 0`). -/
theorem re_mul_im_neg_of_mem_levelSet_neg {z M : ℤ} (hz : 0 ≤ z) (hM : M < 0)
    {γ : RealZRing z} (hγ : γ ∈ levelSet z M) : γ.re * γ.im < 0 := by
  have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hMR : (M : ℝ) < 0 := by exact_mod_cast hM
  have hnorm : γ.re ^ 2 + (z : ℝ) * γ.re * γ.im + γ.im ^ 2 = (M : ℝ) := by
    rwa [mem_levelSet_iff, realZRing_norm_eq] at hγ
  set x := γ.re; set y := γ.im; set zR : ℝ := (z : ℝ); set MR : ℝ := (M : ℝ)
  by_contra hge; push Not at hge
  have : 0 ≤ zR * (x * y) := mul_nonneg hzR hge
  nlinarith [sq_nonneg x, sq_nonneg y]

private theorem bForm_real_neg_of_quadrant {zR MR x₁ y₁ x₂ y₂ : ℝ} (hzR : 0 ≤ zR) (hMR : MR < 0)
    (hu : x₁ ^ 2 + zR * x₁ * y₁ + y₁ ^ 2 = MR) (hv : x₂ ^ 2 + zR * x₂ * y₂ + y₂ ^ 2 = MR)
    (hui : x₁ * y₁ < 0) (hvi : x₂ * y₂ < 0) (huv : 0 < x₁ * x₂) :
    2 * x₁ * x₂ + zR * (x₁ * y₂ + y₁ * x₂) + 2 * y₁ * y₂ < 0 := by
  have hx1_ne : x₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hui; exact lt_irrefl 0 hui
  have hsum_neg : x₁ * y₂ + y₁ * x₂ < 0 := by
    rcases lt_or_gt_of_ne hx1_ne with h1 | h1
    · have : 0 < y₁ := by nlinarith
      have : x₂ < 0 := by nlinarith
      have : 0 < y₂ := by nlinarith
      nlinarith
    · have : y₁ < 0 := by nlinarith
      have : 0 < x₂ := by nlinarith
      have : y₂ < 0 := by nlinarith
      nlinarith
  have hid : (2 * x₁ * x₂ + zR * (x₁ * y₂ + y₁ * x₂) + 2 * y₁ * y₂) * (-(x₁ * y₂ + y₁ * x₂)) =
      2 * (-x₁ * y₁) * (x₂ ^ 2 + zR * x₂ * y₂ + y₂ ^ 2) +
      2 * (-x₂ * y₂) * (x₁ ^ 2 + zR * x₁ * y₁ + y₁ ^ 2) -
      zR * (x₁ * y₂ - y₁ * x₂) ^ 2 := by ring
  rw [hu, hv] at hid
  have hrhs_neg :
      (2 * x₁ * x₂ + zR * (x₁ * y₂ + y₁ * x₂) + 2 * y₁ * y₂) * (-(x₁ * y₂ + y₁ * x₂)) < 0 := by
    nlinarith [mul_nonneg hzR (sq_nonneg (x₁ * y₂ - y₁ * x₂))]
  nlinarith

/-- For $z \ge 3$ and $M < 0$, two points of `levelSet z M` lie on the same branch iff their real
parts have the same sign (separating the second-quadrant and fourth-quadrant branches). -/
theorem mem_branchOf_iff_re_mul_pos_of_neg {z M : ℤ} (hz : 3 ≤ z) (hM : M < 0)
    {α β : RealZRing z} (hα : α ∈ levelSet z M) (hβ : β ∈ levelSet z M) :
    β ∈ branchOf z M α ↔ 0 < α.re * β.re := by
  have hz2 : 2 ≤ |z| := le_abs.mpr (Or.inl (by omega))
  rw [mem_branchOf_iff_bForm_pos hz2 hM.ne hα hβ]
  have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 0 ≤ z by omega)
  have hMR : (M : ℝ) < 0 := by exact_mod_cast hM
  have hα_neg := re_mul_im_neg_of_mem_levelSet_neg (by omega) hM hα
  have hβ_neg := re_mul_im_neg_of_mem_levelSet_neg (by omega) hM hβ
  have hα_eq : α.re ^ 2 + (z : ℝ) * α.re * α.im + α.im ^ 2 = (M : ℝ) := by
    rwa [mem_levelSet_iff, realZRing_norm_eq] at hα
  have hβ_eq : β.re ^ 2 + (z : ℝ) * β.re * β.im + β.im ^ 2 = (M : ℝ) := by
    rwa [mem_levelSet_iff, realZRing_norm_eq] at hβ
  by_cases hre : 0 < α.re * β.re
  · refine iff_of_true ?_ hre
    have hb : bForm α β < 0 := bForm_real_neg_of_quadrant hzR hMR hα_eq hβ_eq hα_neg hβ_neg hre
    exact mul_pos_of_neg_of_neg hMR hb
  · refine iff_of_false (fun hpos ↦ hre ?_) hre
    have hα_ne : α.re ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hα_neg; exact lt_irrefl 0 hα_neg
    have hβ_ne : β.re ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hβ_neg; exact lt_irrefl 0 hβ_neg
    have hneg_re : 0 < α.re * (-β.re) := by
      rcases lt_or_gt_of_ne (mul_ne_zero hα_ne hβ_ne) with hlt | hgt
      · linarith
      · exact False.elim (hre hgt)
    have hneg_eq : (-β.re) ^ 2 + (z : ℝ) * (-β.re) * (-β.im) + (-β.im) ^ 2 = (M : ℝ) := by linarith
    have hneg_im : (-β.re) * (-β.im) < 0 := by linarith
    have hb : bForm α (-β) < 0 :=
      bForm_real_neg_of_quadrant hzR hMR hα_eq hneg_eq hα_neg hneg_im hneg_re
    have hb' : bForm α (-β) = -bForm α β := by rw [bForm_comm, bForm_neg_left, bForm_comm]
    rw [hb'] at hb
    have hb_pos : 0 < bForm α β := neg_lt_zero.mp hb
    exact absurd hpos (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hMR.le hb_pos.le))

/-! ### Section 4.2: Properties of $\mathrm{I}_+$ and $\mathrm{I}_-$ -/

/-- Multiplicativity of the oriented parallelogram area in $\mathbb{R}^2$ under a $2 \times 2$
matrix: the oriented area spanned by $Ab$ and $Ac$ equals $\det(A)$ times the oriented area
spanned by $b$ and $c$. -/
theorem fact_area (A : Matrix (Fin 2) (Fin 2) ℝ) (b c : Fin 2 → ℝ) :
    Matrix.mulVec A b 0 * Matrix.mulVec A c 1 - Matrix.mulVec A b 1 * Matrix.mulVec A c 0 =
      A.det * (b 0 * c 1 - b 1 * c 0) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

@[simp, grind =] theorem norm_Ipos (z : ℤ) (α : RealZRing z) : (Ipos z α).norm = α.norm := by
  rw [Ipos_apply, map_mul, norm_omega_realZRing, one_mul]
@[simp, grind =] theorem norm_Ipos_zpow (z n : ℤ) (α : RealZRing z) :
    ((Ipos z ^ n) α).norm = α.norm :=
  perm_zpow_inv_of_eq (Ipos z) QuadraticAlgebra.norm (norm_Ipos z) n α
/-- `Ipos z α` belongs to `levelSet z M` iff `α` does. -/
theorem Ipos_mem_levelSet_iff {z M : ℤ} {α : RealZRing z} :
    Ipos z α ∈ levelSet z M ↔ α ∈ levelSet z M := by simp [mem_levelSet_iff]
/-- `(Ipos z ^ n) α` belongs to `levelSet z M` iff `α` does. -/
theorem Ipos_zpow_mem_levelSet_iff {z M n : ℤ} {α : RealZRing z} :
    (Ipos z ^ n) α ∈ levelSet z M ↔ α ∈ levelSet z M := by simp [mem_levelSet_iff]
/-- `Ipos z` maps every level set `levelSet z M` bijectively onto itself. -/
@[simp] theorem Ipos_image_levelSet (z M : ℤ) : Ipos z '' levelSet z M = levelSet z M :=
  perm_image_eq_of_mem_iff (Ipos z) fun _ ↦ Ipos_mem_levelSet_iff

/-- For $z \ge 0$, `Ipos z` maps every element of `levelSet z M` into its own branch. -/
theorem Ipos_mem_branchOf {z M : ℤ} (hz : 0 ≤ z) {α : RealZRing z} (hα : α ∈ levelSet z M) :
    Ipos z α ∈ branchOf z M α := by
  have hIα := Ipos_mem_levelSet_iff.mpr hα
  rcases eq_or_ne M 0 with rfl | hM
  · rw [branchOf_zero_eq_levelSet z hα]; exact hIα
  · by_cases hz2 : 2 ≤ z
    · rw [mem_branchOf_iff_bForm_pos (le_abs.mpr (Or.inl hz2)) hM hα hIα, bForm_self_Ipos,
        mem_levelSet_iff.mp hα]
      have hz' : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
      have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hM)
      nlinarith
    · have hz1 : |z| ≤ 1 := abs_le.mpr ⟨by omega, by omega⟩
      rcases lt_or_gt_of_ne hM with hM_neg | hM_pos
      · rw [(ex_non_neg_sol (hz1.trans (by omega)) hM_neg).1] at hα; exact False.elim hα
      · rw [branchOf_eq_levelSet_of_abs_le_one hz1 hM_pos hα]; exact hIα

/-- For $z \ge 0$, `Ipos z` preserves every branch of `levelSet z M`. -/
theorem IsBranch.Ipos_image {z M : ℤ} {B : Set (RealZRing z)} (hz : 0 ≤ z)
    (hB : IsBranch z M B) : Ipos z '' B = B := by
  obtain ⟨α, hα, rfl⟩ := isBranch_iff.mp hB
  rw [equiv_image_branchOf (Ipos z) (g := fun p ↦ (-p.2, p.1 + (z : ℝ) * p.2))
    (g' := fun p ↦ ((z : ℝ) * p.1 + p.2, -p.1)) (by fun_prop) (by fun_prop)
    (fun β ↦ by ext <;> simp) (fun β ↦ by ext <;> simp) (Ipos_image_levelSet z M) α,
    branchOf_eq_of_mem (Ipos_mem_branchOf hz hα)]
theorem IsBranch.Ipos_mem {z M : ℤ} {B : Set (RealZRing z)} (hz : 0 ≤ z) (hB : IsBranch z M B)
    {α : RealZRing z} (hα : α ∈ B) : Ipos z α ∈ B := by rw [← hB.Ipos_image hz]; exact ⟨α, hα, rfl⟩
theorem IsBranch.Ipos_zpow_mem {z M : ℤ} {B : Set (RealZRing z)} (hz : 0 ≤ z)
    (hB : IsBranch z M B) (n : ℤ) {α : RealZRing z} (hα : α ∈ B) : (Ipos z ^ n) α ∈ B :=
  perm_zpow_mem_of_image_eq (Ipos z) (hB.Ipos_image hz) n hα

private def planeFinEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun v := (v 0, v 1); invFun p := ![p.1, p.2]; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem volume_toPlane_image_of_matrix {z : ℤ} (f : RealZRing z → RealZRing z)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det = 1)
    (hmap : ∀ α, toPlane z (f α) =
      (Matrix.mulVec M ![α.re, α.im] 0, Matrix.mulVec M ![α.re, α.im] 1))
    (P : Set (RealZRing z)) :
    MeasureTheory.volume (toPlane z '' (f '' P)) = MeasureTheory.volume (toPlane z '' P) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (planeFinEquiv : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ) ∘ₗ
    Matrix.toLin' M ∘ₗ (planeFinEquiv.symm : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)
  have hLdet : LinearMap.det L = 1 := by
    dsimp only [L]; rw [LinearMap.det_conj, LinearMap.det_toLin', hdet]
  have hL_apply : ∀ α : RealZRing z, L (toPlane z α) = toPlane z (f α) := fun α ↦ by
    rw [hmap α]; dsimp only [L]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply, toPlane_apply]; rfl
  have himg : toPlane z '' (f '' P) = L '' (toPlane z '' P) := by
    ext p; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩; exact ⟨toPlane z α, ⟨α, hα, rfl⟩, hL_apply α⟩,
      by rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩; exact ⟨f α, ⟨α, hα, rfl⟩, (hL_apply α).symm⟩⟩
  rw [himg, MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.addHaar_image_linearMap,
    hLdet]; simp

/-- `Ipos z` preserves two-dimensional Lebesgue measure on $\mathbb{R}^2$ via `toPlane z`. -/
theorem volume_toPlane_image_Ipos (z : ℤ) (P : Set (RealZRing z)) :
    MeasureTheory.volume (toPlane z '' (Ipos z '' P)) = MeasureTheory.volume (toPlane z '' P) :=
  volume_toPlane_image_of_matrix (Ipos z) (Matrix.of ![![0, -1], ![1, (z : ℝ)]])
    (by rw [Matrix.det_fin_two]; simp)
    (fun α ↦ by ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]) P

@[simp, grind =] theorem realOrientedArea_Ipos (z : ℤ) (α β : RealZRing z) :
    realOrientedArea (Ipos z α) (Ipos z β) = realOrientedArea α β := by
  simp only [realOrientedArea_def, re_Ipos, im_Ipos]; ring
@[simp, grind =] theorem realOrientedArea_Ipos_zpow (z n : ℤ) (α β : RealZRing z) :
    realOrientedArea ((Ipos z ^ n) α) ((Ipos z ^ n) β) = realOrientedArea α β :=
  perm_zpow_inv_of_eq₂ (Ipos z) realOrientedArea (realOrientedArea_Ipos z) n α β
@[simp, grind =] theorem realOrientedArea_self_Ipos (z : ℤ) (α : RealZRing z) :
    realOrientedArea α (Ipos z α) = α.norm := by
  rw [realOrientedArea_def, re_Ipos, im_Ipos, realZRing_norm_eq]; ring
@[simp, grind =] theorem Ipos_toRealZRing (z : ℤ) (γ : ZRing z) :
    Ipos z (toRealZRing z γ) = toRealZRing z ((ω : ZRing z) * γ) := by
  rw [Ipos_apply, map_mul, toRealZRing_omega]
/-- `Ipos z α` lies in the integer subring `Set.range (toRealZRing z)` iff `α` does. -/
theorem Ipos_mem_range_toRealZRing_iff {z : ℤ} {α : RealZRing z} :
    Ipos z α ∈ Set.range (toRealZRing z) ↔ α ∈ Set.range (toRealZRing z) := by
  refine ⟨?_, by rintro ⟨γ, rfl⟩; exact ⟨(ω : ZRing z) * γ, (Ipos_toRealZRing z γ).symm⟩⟩
  rintro ⟨γ, hγ⟩; refine ⟨((unitOmega z)⁻¹ : (ZRing z)ˣ) * γ, (Ipos z).injective ?_⟩
  rw [Ipos_toRealZRing, ← mul_assoc, ← val_unitOmega z, (unitOmega z).mul_inv, one_mul, hγ]
/-- `(Ipos z ^ n) α` lies in `Set.range (toRealZRing z)` iff `α` does. -/
theorem Ipos_zpow_mem_range_toRealZRing_iff {z n : ℤ} {α : RealZRing z} :
    (Ipos z ^ n) α ∈ Set.range (toRealZRing z) ↔ α ∈ Set.range (toRealZRing z) :=
  iff_of_eq (perm_zpow_inv_of_eq (Ipos z) (fun β ↦ β ∈ Set.range (toRealZRing z))
    (fun _ ↦ propext Ipos_mem_range_toRealZRing_iff) n α)
/-- `Ipos z` maps the integer subring `Set.range (toRealZRing z)` into itself. -/
theorem Ipos_image_range_toRealZRing (z : ℤ) :
    Ipos z '' Set.range (toRealZRing z) ⊆ Set.range (toRealZRing z) := by
  rintro _ ⟨α, hα, rfl⟩; exact Ipos_mem_range_toRealZRing_iff.mpr hα
/-- `Ipos z` maps the non-integer complement `(Set.range (toRealZRing z))ᶜ` into itself. -/
theorem Ipos_image_compl_range_toRealZRing (z : ℤ) :
    Ipos z '' (Set.range (toRealZRing z))ᶜ ⊆ (Set.range (toRealZRing z))ᶜ := by
  rintro _ ⟨α, hα, rfl⟩ hmem; exact hα (Ipos_mem_range_toRealZRing_iff.mp hmem)

/-- Multiplication by $\omega$ in `ZRing z` preserves common divisors of real and imaginary
parts. -/
theorem dvd_re_and_im_omega_mul_iff {z d : ℤ} {γ : ZRing z} :
    (d ∣ γ.re ∧ d ∣ γ.im) ↔ (d ∣ ((ω : ZRing z) * γ).re ∧ d ∣ ((ω : ZRing z) * γ).im) := by
  have hre : ((ω : ZRing z) * γ).re = -γ.im := by rw [zRing_mul_re]; simp
  have him : ((ω : ZRing z) * γ).im = γ.re + z * γ.im := by rw [zRing_mul_im]; simp
  rw [hre, him, dvd_neg]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, dvd_add h1 (dvd_mul_of_dvd_right h2 z)⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h1⟩⟩
  rw [show γ.re = γ.re + z * γ.im - z * γ.im by ring]
  exact dvd_sub h2 (dvd_mul_of_dvd_right h1 z)

/-- Combined six-part statement of the algebraic, geometric, and arithmetic properties of
$\mathrm{I}_+$ on $\mathbb{R}[i_z]$. -/
theorem proposition_prop_iz (z M : ℤ) (α β : RealZRing z) (P B : Set (RealZRing z)) :
    (Ipos z '' levelSet z M = levelSet z M ∧ (Ipos z α).norm = α.norm) ∧
    (0 ≤ z → IsBranch z M B → Ipos z '' B = B) ∧
    (MeasureTheory.volume (toPlane z '' (Ipos z '' P)) =
        MeasureTheory.volume (toPlane z '' P) ∧
      realOrientedArea (Ipos z α) (Ipos z β) = realOrientedArea α β) ∧
    realOrientedArea α (Ipos z α) = α.norm ∧
    (Ipos z '' Set.range (toRealZRing z) ⊆ Set.range (toRealZRing z) ∧
      Ipos z '' (Set.range (toRealZRing z))ᶜ ⊆ (Set.range (toRealZRing z))ᶜ) ∧
    (∀ d : ℤ, ∀ γ : ZRing z,
      (d ∣ γ.re ∧ d ∣ γ.im) ↔ (d ∣ ((ω : ZRing z) * γ).re ∧ d ∣ ((ω : ZRing z) * γ).im)) :=
  ⟨⟨Ipos_image_levelSet z M, norm_Ipos z α⟩, fun hz hB ↦ hB.Ipos_image hz,
    ⟨volume_toPlane_image_Ipos z P, realOrientedArea_Ipos z α β⟩, realOrientedArea_self_Ipos z α,
    ⟨Ipos_image_range_toRealZRing z, Ipos_image_compl_range_toRealZRing z⟩,
    fun _ _ ↦ dvd_re_and_im_omega_mul_iff⟩

/-- Concrete line separation of $S_{19} \subset \mathbb{R}[i_3]$ by $l_{3,2}$ and branch
preservation under $\mathrm{I}_+$ on $S_{19}$ and $S_{-1}$. -/
theorem ex_mult_with_imaginary_unit :
    SeparatesLevelSet 3 19 3 2 ∧
    ((⟨3, 1⟩ : RealZRing 3) ∈ levelSet 3 19 ∧
      Ipos 3 ⟨3, 1⟩ = ⟨-1, 6⟩ ∧ Ipos 3 ⟨3, 1⟩ ∈ branchOf 3 19 ⟨3, 1⟩) ∧
    ((⟨-10, 3⟩ : RealZRing 3) ∈ levelSet 3 19 ∧
      Ipos 3 ⟨-10, 3⟩ = ⟨-3, -1⟩ ∧ Ipos 3 ⟨-10, 3⟩ ∈ branchOf 3 19 ⟨-10, 3⟩) ∧
    ((⟨-5, 2⟩ : RealZRing 3) ∈ levelSet 3 (-1) ∧
      Ipos 3 ⟨-5, 2⟩ = ⟨-2, 1⟩ ∧ Ipos 3 ⟨-5, 2⟩ ∈ branchOf 3 (-1) ⟨-5, 2⟩) ∧
    ((⟨2, -1⟩ : RealZRing 3) ∈ levelSet 3 (-1) ∧
      Ipos 3 ⟨2, -1⟩ = ⟨1, -1⟩ ∧ Ipos 3 ⟨2, -1⟩ ∈ branchOf 3 (-1) ⟨2, -1⟩) := by
  have hpt : ∀ (a b c d : ℝ) (M : ℤ), a ^ 2 + 3 * a * b + b ^ 2 = M → -b = c → a + 3 * b = d →
      (⟨a, b⟩ : RealZRing 3) ∈ levelSet 3 M ∧ Ipos 3 ⟨a, b⟩ = ⟨c, d⟩ ∧
        Ipos 3 ⟨a, b⟩ ∈ branchOf 3 M ⟨a, b⟩ := fun a b c d M hM hc hd ↦ by
    have hm : (⟨a, b⟩ : RealZRing 3) ∈ levelSet 3 M := by
      rw [mem_levelSet_iff, realZRing_norm_eq]; norm_num; exact hM
    exact ⟨hm, by rw [QuadraticAlgebra.ext_iff, re_Ipos, im_Ipos]; norm_num; exact ⟨hc, hd⟩,
      Ipos_mem_branchOf (by omega) hm⟩
  have h1 := hpt 3 1 (-1) 6 19 (by norm_num) (by norm_num) (by norm_num)
  have h2 := hpt (-10) 3 (-3) (-1) 19 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, h1, h2, hpt (-5) 2 (-2) 1 (-1) (by norm_num) (by norm_num) (by norm_num),
    hpt 2 (-1) 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num)⟩
  rw [separatesLevelSet_iff]
  refine ⟨?_, ⟨⟨3, 1⟩, h1.1, by rw [liesAbove_iff]; norm_num⟩,
    ⟨⟨-10, 3⟩, h2.1, by rw [liesBelow_iff]; norm_num⟩⟩
  ext γ; simp only [Set.mem_inter_iff, mem_origLine_iff, mem_levelSet_iff, realZRing_norm_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hline hnorm; norm_num at hline hnorm; nlinarith [sq_nonneg γ.re, sq_nonneg γ.im]

@[simp, grind =] theorem norm_Ineg (z : ℤ) (α : RealZRing z) : (Ineg z α).norm = α.norm := by
  rw [Ineg_eq_neg_Ipos, QuadraticAlgebra.norm_neg, norm_Ipos]
@[simp, grind =] theorem norm_Ineg_zpow (z n : ℤ) (α : RealZRing z) :
    ((Ineg z ^ n) α).norm = α.norm :=
  perm_zpow_inv_of_eq (Ineg z) QuadraticAlgebra.norm (norm_Ineg z) n α
/-- `Ineg z α` belongs to `levelSet z M` iff `α` does. -/
theorem Ineg_mem_levelSet_iff {z M : ℤ} {α : RealZRing z} :
    Ineg z α ∈ levelSet z M ↔ α ∈ levelSet z M := by simp [mem_levelSet_iff]
/-- `(Ineg z ^ n) α` belongs to `levelSet z M` iff `α` does. -/
theorem Ineg_zpow_mem_levelSet_iff {z M n : ℤ} {α : RealZRing z} :
    (Ineg z ^ n) α ∈ levelSet z M ↔ α ∈ levelSet z M := by simp [mem_levelSet_iff]
/-- `Ineg z` maps every level set `levelSet z M` bijectively onto itself. -/
@[simp] theorem Ineg_image_levelSet (z M : ℤ) : Ineg z '' levelSet z M = levelSet z M :=
  perm_image_eq_of_mem_iff (Ineg z) fun _ ↦ Ineg_mem_levelSet_iff
/-- For $z \le 0$, `Ineg z` maps every element of `levelSet z M` into its own branch. -/
theorem Ineg_mem_branchOf {z M : ℤ} (hz : z ≤ 0) {α : RealZRing z} (hα : α ∈ levelSet z M) :
    Ineg z α ∈ branchOf z M α := by
  have hmem : Ineg z α ∈ branchOf z M α ↔ Phi z (Ineg z α) ∈ branchOf (-z) M (Phi z α) := by
    rw [← Phi_image_branchOf, (Phi z).injective.mem_set_image]
  rw [hmem, Phi_Ineg]; exact Ipos_mem_branchOf (by omega) (by simpa using hα)
/-- For $z \le 0$, `Ineg z` preserves every branch of `levelSet z M`. -/
theorem IsBranch.Ineg_image {z M : ℤ} {B : Set (RealZRing z)} (hz : z ≤ 0)
    (hB : IsBranch z M B) : Ineg z '' B = B := by
  apply Set.image_injective.mpr (Phi z).injective
  have hcomm : Phi z '' (Ineg z '' B) = Ipos (-z) '' (Phi z '' B) := by
    ext γ; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩; exact ⟨Phi z α, ⟨α, hα, rfl⟩, (Phi_Ineg z α).symm⟩,
      by rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩; exact ⟨Ineg z α, ⟨α, hα, rfl⟩, Phi_Ineg z α⟩⟩
  rw [hcomm, hB.Phi_image.Ipos_image (by omega)]
theorem IsBranch.Ineg_mem {z M : ℤ} {B : Set (RealZRing z)} (hz : z ≤ 0) (hB : IsBranch z M B)
    {α : RealZRing z} (hα : α ∈ B) : Ineg z α ∈ B := by rw [← hB.Ineg_image hz]; exact ⟨α, hα, rfl⟩
theorem IsBranch.Ineg_zpow_mem {z M : ℤ} {B : Set (RealZRing z)} (hz : z ≤ 0)
    (hB : IsBranch z M B) (n : ℤ) {α : RealZRing z} (hα : α ∈ B) : (Ineg z ^ n) α ∈ B :=
  perm_zpow_mem_of_image_eq (Ineg z) (hB.Ineg_image hz) n hα

/-- In `RealZRing (-4)`, `Ipos (-4)` and `Ineg (-4)` preserve `levelSet (-4) 1`, whereas
`Ipos (-4)` switches branches of `1` while `Ineg (-4)` preserves the branches of `1` and $\omega$.
-/
theorem ex_properties_In :
    Ipos (-4) '' levelSet (-4) 1 = levelSet (-4) 1 ∧
    Ineg (-4) '' levelSet (-4) 1 = levelSet (-4) 1 ∧
    branchOf (-4) 1 1 ≠ branchOf (-4) 1 (Ipos (-4) 1) ∧
    (∀ n ∈ ({-1, 0, 1, 2} : Set ℤ), (Ineg (-4) ^ n) 1 ∈ branchOf (-4) 1 1) ∧
    (∀ n ∈ ({-2, -1, 0, 1} : Set ℤ), (Ineg (-4) ^ n) ω ∈ branchOf (-4) 1 ω) := by
  have h1 : (1 : RealZRing (-4)) ∈ levelSet (-4) 1 := by
    rw [mem_levelSet_iff, realZRing_norm_eq]; simp
  have hw : (ω : RealZRing (-4)) ∈ levelSet (-4) 1 := by
    rw [mem_levelSet_iff, norm_omega_realZRing]; simp
  refine ⟨Ipos_image_levelSet (-4) 1, Ineg_image_levelSet (-4) 1, ?_,
    fun n _ ↦ (isBranch_branchOf h1).Ineg_zpow_mem (by omega) n (mem_branchOf_self h1),
    fun n _ ↦ (isBranch_branchOf hw).Ineg_zpow_mem (by omega) n (mem_branchOf_self hw)⟩
  intro heq
  have hmem : Ipos (-4) 1 ∈ branchOf (-4) 1 1 :=
    heq ▸ mem_branchOf_self (Ipos_mem_levelSet_iff.mpr h1)
  rw [mem_branchOf_iff_bForm_pos (by decide) (by decide) h1 (Ipos_mem_levelSet_iff.mpr h1)] at hmem
  dsimp only [bForm] at hmem; simp only [re_Ipos, im_Ipos] at hmem; norm_num at hmem

/-- `Ineg z` preserves two-dimensional Lebesgue measure on $\mathbb{R}^2$ via `toPlane z`. -/
theorem volume_toPlane_image_Ineg (z : ℤ) (P : Set (RealZRing z)) :
    MeasureTheory.volume (toPlane z '' (Ineg z '' P)) = MeasureTheory.volume (toPlane z '' P) :=
  volume_toPlane_image_of_matrix (Ineg z) (Matrix.of ![![0, 1], ![-1, -(z : ℝ)]])
    (by rw [Matrix.det_fin_two]; simp) (fun α ↦ by
      ext
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring) P

@[simp, grind =] theorem realOrientedArea_Ineg (z : ℤ) (α β : RealZRing z) :
    realOrientedArea (Ineg z α) (Ineg z β) = realOrientedArea α β := by
  rw [Ineg_eq_neg_Ipos, Ineg_eq_neg_Ipos, realOrientedArea_neg_left, realOrientedArea_neg_right,
    neg_neg, realOrientedArea_Ipos]
@[simp, grind =] theorem realOrientedArea_Ineg_zpow (z n : ℤ) (α β : RealZRing z) :
    realOrientedArea ((Ineg z ^ n) α) ((Ineg z ^ n) β) = realOrientedArea α β :=
  perm_zpow_inv_of_eq₂ (Ineg z) realOrientedArea (realOrientedArea_Ineg z) n α β
@[simp, grind =] theorem realOrientedArea_Ineg_self (z : ℤ) (α : RealZRing z) :
    realOrientedArea (Ineg z α) α = α.norm := by
  rw [Ineg_eq_neg_Ipos, realOrientedArea_neg_left, realOrientedArea_swap, neg_neg,
    realOrientedArea_self_Ipos]
@[simp, grind =] theorem Ineg_toRealZRing (z : ℤ) (γ : ZRing z) :
    Ineg z (toRealZRing z γ) = toRealZRing z (-(ω : ZRing z) * γ) := by
  rw [Ineg_apply, map_mul, map_neg, toRealZRing_omega]
/-- `Ineg z α` lies in `Set.range (toRealZRing z)` iff `α` does. -/
theorem Ineg_mem_range_toRealZRing_iff {z : ℤ} {α : RealZRing z} :
    Ineg z α ∈ Set.range (toRealZRing z) ↔ α ∈ Set.range (toRealZRing z) := by
  rw [Ineg_eq_neg_Ipos]
  have hneg : ∀ β : RealZRing z, -β ∈ Set.range (toRealZRing z) ↔ β ∈ Set.range (toRealZRing z) :=
    fun β ↦ ⟨fun ⟨γ, hγ⟩ ↦ ⟨-γ, by rw [map_neg, hγ, neg_neg]⟩,
      fun ⟨γ, hγ⟩ ↦ ⟨-γ, by rw [map_neg, hγ]⟩⟩
  rw [hneg, Ipos_mem_range_toRealZRing_iff]
/-- `(Ineg z ^ n) α` lies in `Set.range (toRealZRing z)` iff `α` does. -/
theorem Ineg_zpow_mem_range_toRealZRing_iff {z n : ℤ} {α : RealZRing z} :
    (Ineg z ^ n) α ∈ Set.range (toRealZRing z) ↔ α ∈ Set.range (toRealZRing z) :=
  iff_of_eq (perm_zpow_inv_of_eq (Ineg z) (fun β ↦ β ∈ Set.range (toRealZRing z))
    (fun _ ↦ propext Ineg_mem_range_toRealZRing_iff) n α)
/-- `Ineg z` maps the integer subring `Set.range (toRealZRing z)` into itself. -/
theorem Ineg_image_range_toRealZRing (z : ℤ) :
    Ineg z '' Set.range (toRealZRing z) ⊆ Set.range (toRealZRing z) := by
  rintro _ ⟨α, hα, rfl⟩; exact Ineg_mem_range_toRealZRing_iff.mpr hα
/-- `Ineg z` maps the non-integer complement `(Set.range (toRealZRing z))ᶜ` into itself. -/
theorem Ineg_image_compl_range_toRealZRing (z : ℤ) :
    Ineg z '' (Set.range (toRealZRing z))ᶜ ⊆ (Set.range (toRealZRing z))ᶜ := by
  rintro _ ⟨α, hα, rfl⟩ hmem; exact hα (Ineg_mem_range_toRealZRing_iff.mp hmem)
/-- Multiplication by $-\omega$ in `ZRing z` preserves common divisors of real and imaginary
parts. -/
theorem dvd_re_and_im_neg_omega_mul_iff {z d : ℤ} {γ : ZRing z} :
    (d ∣ γ.re ∧ d ∣ γ.im) ↔ (d ∣ (-(ω : ZRing z) * γ).re ∧ d ∣ (-(ω : ZRing z) * γ).im) := by
  rw [neg_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, dvd_neg, dvd_neg]
  exact dvd_re_and_im_omega_mul_iff

/-- Combined six-part statement of the algebraic, geometric, and arithmetic properties of
$\mathrm{I}_-$ on $\mathbb{R}[i_z]$. -/
theorem coro_In (z M : ℤ) (α β : RealZRing z) (P B : Set (RealZRing z)) :
    (Ineg z '' levelSet z M = levelSet z M ∧ (Ineg z α).norm = α.norm) ∧
    (z ≤ 0 → IsBranch z M B → Ineg z '' B = B) ∧
    (MeasureTheory.volume (toPlane z '' (Ineg z '' P)) =
        MeasureTheory.volume (toPlane z '' P) ∧
      realOrientedArea (Ineg z α) (Ineg z β) = realOrientedArea α β) ∧
    realOrientedArea (Ineg z α) α = α.norm ∧
    (Ineg z '' Set.range (toRealZRing z) ⊆ Set.range (toRealZRing z) ∧
      Ineg z '' (Set.range (toRealZRing z))ᶜ ⊆ (Set.range (toRealZRing z))ᶜ) ∧
    (∀ d : ℤ, ∀ γ : ZRing z,
      (d ∣ γ.re ∧ d ∣ γ.im) ↔
        (d ∣ (-(ω : ZRing z) * γ).re ∧ d ∣ (-(ω : ZRing z) * γ).im)) :=
  ⟨⟨Ineg_image_levelSet z M, norm_Ineg z α⟩, fun hz hB ↦ hB.Ineg_image hz,
    ⟨volume_toPlane_image_Ineg z P, realOrientedArea_Ineg z α β⟩, realOrientedArea_Ineg_self z α,
    ⟨Ineg_image_range_toRealZRing z, Ineg_image_compl_range_toRealZRing z⟩,
    fun _ _ ↦ dvd_re_and_im_neg_omega_mul_iff⟩

/-! ### Section 4.3: Subbranches, closed branches, and concavity inequality -/

/-- The subbranch $B_\alpha \subseteq S_M$ associated with $\alpha \in \mathbb{R}[i_z]$. -/
def subbranch (z M : ℤ) (α : RealZRing z) : Set (RealZRing z) :=
  if 0 ≤ z then
    if 0 ≤ M then {β ∈ levelSet z M | 0 ≤ realOrientedArea α β ∧ realOrientedArea (Ipos z α) β < 0}
    else {β ∈ levelSet z M | realOrientedArea α β ≤ 0 ∧ 0 < realOrientedArea (Ipos z α) β}
  else
    if 0 ≤ M then {β ∈ levelSet z M | realOrientedArea α β ≤ 0 ∧ 0 < realOrientedArea (Ineg z α) β}
    else {β ∈ levelSet z M | 0 ≤ realOrientedArea α β ∧ realOrientedArea (Ineg z α) β < 0}

theorem subbranch_def (z M : ℤ) (α : RealZRing z) :
    subbranch z M α =
      if 0 ≤ z then
        if 0 ≤ M then
          {β ∈ levelSet z M | 0 ≤ realOrientedArea α β ∧ realOrientedArea (Ipos z α) β < 0}
        else {β ∈ levelSet z M | realOrientedArea α β ≤ 0 ∧ 0 < realOrientedArea (Ipos z α) β}
      else
        if 0 ≤ M then
          {β ∈ levelSet z M | realOrientedArea α β ≤ 0 ∧ 0 < realOrientedArea (Ineg z α) β}
        else {β ∈ levelSet z M | 0 ≤ realOrientedArea α β ∧ realOrientedArea (Ineg z α) β < 0} := by
  rfl

@[simp] theorem mem_subbranch_of_nonneg_of_nonneg {z M : ℤ} (hz : 0 ≤ z) (hM : 0 ≤ M)
    {α β : RealZRing z} :
    β ∈ subbranch z M α ↔
      β ∈ levelSet z M ∧ 0 ≤ realOrientedArea α β ∧ realOrientedArea (Ipos z α) β < 0 := by
  simp [subbranch_def, hz, hM]
theorem mem_subbranch_of_nonneg_of_pos {z M : ℤ} (hz : 0 ≤ z) (hM : 0 < M) {α β : RealZRing z} :
    β ∈ subbranch z M α ↔
      β ∈ levelSet z M ∧ 0 ≤ realOrientedArea α β ∧ realOrientedArea (Ipos z α) β < 0 :=
  mem_subbranch_of_nonneg_of_nonneg hz hM.le
@[simp] theorem mem_subbranch_of_nonneg_of_neg {z M : ℤ} (hz : 0 ≤ z) (hM : M < 0)
    {α β : RealZRing z} :
    β ∈ subbranch z M α ↔
      β ∈ levelSet z M ∧ realOrientedArea α β ≤ 0 ∧ 0 < realOrientedArea (Ipos z α) β := by
  simp [subbranch_def, hz, not_le.mpr hM]
@[simp] theorem mem_subbranch_of_neg_of_nonneg {z M : ℤ} (hz : z < 0) (hM : 0 ≤ M)
    {α β : RealZRing z} :
    β ∈ subbranch z M α ↔
      β ∈ levelSet z M ∧ realOrientedArea α β ≤ 0 ∧ 0 < realOrientedArea (Ineg z α) β := by
  simp [subbranch_def, not_le.mpr hz, hM]
theorem mem_subbranch_of_neg_of_pos {z M : ℤ} (hz : z < 0) (hM : 0 < M) {α β : RealZRing z} :
    β ∈ subbranch z M α ↔
      β ∈ levelSet z M ∧ realOrientedArea α β ≤ 0 ∧ 0 < realOrientedArea (Ineg z α) β :=
  mem_subbranch_of_neg_of_nonneg hz hM.le
@[simp] theorem mem_subbranch_of_neg_of_neg {z M : ℤ} (hz : z < 0) (hM : M < 0)
    {α β : RealZRing z} :
    β ∈ subbranch z M α ↔
      β ∈ levelSet z M ∧ 0 ≤ realOrientedArea α β ∧ realOrientedArea (Ineg z α) β < 0 := by
  simp [subbranch_def, not_le.mpr hz, not_le.mpr hM]
theorem subbranch_subset_levelSet (z M : ℤ) (α : RealZRing z) :
    subbranch z M α ⊆ levelSet z M := by
  intro β hβ; rw [subbranch_def] at hβ; split_ifs at hβ <;> exact hβ.1

/-- Every $\alpha \in S_M$ ($M \ne 0$) belongs to its own subbranch $B_\alpha$. -/
theorem self_mem_subbranch {z M : ℤ} (hM : M ≠ 0) {α : RealZRing z} (hα : α ∈ levelSet z M) :
    α ∈ subbranch z M α := by
  have hnorm : α.norm = (M : ℝ) := mem_levelSet_iff.mp hα
  rcases le_or_gt 0 z with hz | hz <;> rcases lt_or_gt_of_ne hM with hM' | hM'
  · rw [mem_subbranch_of_nonneg_of_neg hz hM', realOrientedArea_self, realOrientedArea_swap,
      realOrientedArea_self_Ipos, hnorm]; exact ⟨hα, le_rfl, by exact_mod_cast neg_pos.mpr hM'⟩
  · rw [mem_subbranch_of_nonneg_of_pos hz hM', realOrientedArea_self, realOrientedArea_swap,
      realOrientedArea_self_Ipos, hnorm]; exact ⟨hα, le_rfl, by exact_mod_cast neg_lt_zero.mpr hM'⟩
  · rw [mem_subbranch_of_neg_of_neg hz hM', realOrientedArea_self, realOrientedArea_Ineg_self,
      hnorm]; exact ⟨hα, le_rfl, by exact_mod_cast hM'⟩
  · rw [mem_subbranch_of_neg_of_pos hz hM', realOrientedArea_self, realOrientedArea_Ineg_self,
      hnorm]; exact ⟨hα, le_rfl, by exact_mod_cast hM'⟩

/-- Concrete subbranch check in $\mathbb{R}[i]$ ($z = 0, M = 10$) for
$\alpha = \sqrt{6} - 2i \in S_{10}$. -/
theorem example_subbranch_s10 :
    (⟨Real.sqrt 6, -2⟩ : RealZRing 0) ∈ levelSet 0 10 ∧
    (⟨Real.sqrt 6, -2⟩ : RealZRing 0) ∈ subbranch 0 10 ⟨Real.sqrt 6, -2⟩ ∧
    Ipos 0 ⟨Real.sqrt 6, -2⟩ = ⟨2, Real.sqrt 6⟩ ∧
    Ipos 0 ⟨Real.sqrt 6, -2⟩ ∉ subbranch 0 10 ⟨Real.sqrt 6, -2⟩ := by
  have hmem : (⟨Real.sqrt 6, -2⟩ : RealZRing 0) ∈ levelSet 0 10 := by
    rw [mem_levelSet_iff, realZRing_norm_eq]; simp only [Int.cast_zero, zero_mul, add_zero]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨hmem, self_mem_subbranch (by decide) hmem, by ext <;> simp, ?_⟩
  rw [mem_subbranch_of_nonneg_of_pos (by omega) (by omega), realOrientedArea_self]
  rintro ⟨_, _, hlt⟩; exact lt_irrefl 0 hlt

/-- The closed branch segment $B_{\alpha_1, \alpha_2} = \{\beta \in B \mid \langle \alpha_1, \beta
\rangle \langle \alpha_2, \beta \rangle \le 0\}$. -/
def closedBranch {z : ℤ} (B : Set (RealZRing z)) (α₁ α₂ : RealZRing z) : Set (RealZRing z) :=
  {β ∈ B | realOrientedArea α₁ β * realOrientedArea α₂ β ≤ 0}

theorem closedBranch_def {z : ℤ} (B : Set (RealZRing z)) (α₁ α₂ : RealZRing z) :
    closedBranch B α₁ α₂ = {β ∈ B | realOrientedArea α₁ β * realOrientedArea α₂ β ≤ 0} := by rfl
@[simp, grind =] theorem mem_closedBranch_iff {z : ℤ} {B : Set (RealZRing z)}
    {α₁ α₂ β : RealZRing z} :
    β ∈ closedBranch B α₁ α₂ ↔ β ∈ B ∧ realOrientedArea α₁ β * realOrientedArea α₂ β ≤ 0 := by rfl
theorem closedBranch_comm {z : ℤ} (B : Set (RealZRing z)) (α₁ α₂ : RealZRing z) :
    closedBranch B α₁ α₂ = closedBranch B α₂ α₁ := by ext β; simp [mul_comm]
theorem left_mem_closedBranch {z : ℤ} {B : Set (RealZRing z)} {α₁ α₂ : RealZRing z}
    (hα₁ : α₁ ∈ B) : α₁ ∈ closedBranch B α₁ α₂ := ⟨hα₁, by simp⟩
theorem right_mem_closedBranch {z : ℤ} {B : Set (RealZRing z)} {α₁ α₂ : RealZRing z}
    (hα₂ : α₂ ∈ B) : α₂ ∈ closedBranch B α₁ α₂ := ⟨hα₂, by simp⟩
theorem closedBranch_subset {z : ℤ} (B : Set (RealZRing z)) (α₁ α₂ : RealZRing z) :
    closedBranch B α₁ α₂ ⊆ B := fun _ h ↦ h.1

/-- For $z \notin \{-1, 0, 1\}$ and $M \ne 0$, every branch $B$ is disjoint from $-B$. -/
theorem IsBranch.disjoint_neg {z M : ℤ} (hz : z ∉ ({-1, 0, 1} : Set ℤ)) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) : Disjoint B ((- ·) '' B) := by
  obtain ⟨α, hα, rfl⟩ := isBranch_iff.mp hB
  rw [neg_image_branchOf, Set.disjoint_left]; intro β hβ₁ hβ₂
  have hβM := branchOf_subset_levelSet z M α hβ₁
  have h1 := (mem_branchOf_iff_bForm_pos (two_le_abs_of_notMem_three hz) hM hα hβM).mp hβ₁
  have h2 := (mem_branchOf_iff_bForm_pos (two_le_abs_of_notMem_three hz) hM
    (neg_mem_levelSet_iff.mpr hα) hβM).mp hβ₂
  rw [bForm_neg_left] at h2; linarith

/-- For $z \notin \{-1, 0, 1\}$ and $M \ne 0$, every branch $B$ is distinct from $-B$. -/
theorem IsBranch.ne_neg {z M : ℤ} (hz : z ∉ ({-1, 0, 1} : Set ℤ)) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) : B ≠ (- ·) '' B := fun heq ↦ by
  obtain ⟨α, hα⟩ := hB.nonempty
  exact Set.disjoint_left.mp (hB.disjoint_neg hz hM) hα (heq ▸ hα)

/-- For $z \notin \{-1, 0, 1\}$ and $M \ne 0$, `levelSet z M` equals $B \cup (-B)$. -/
theorem IsBranch.levelSet_eq_union_neg {z M : ℤ} (hz : z ∉ ({-1, 0, 1} : Set ℤ)) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) : levelSet z M = B ∪ (- ·) '' B := by
  obtain ⟨α, hα, rfl⟩ := isBranch_iff.mp hB
  rw [neg_image_branchOf]; ext β; simp only [Set.mem_union]
  refine ⟨fun hβ ↦ ?_,
    fun h ↦ h.elim (branchOf_subset_levelSet z M α ·) (branchOf_subset_levelSet z M (-α) ·)⟩
  have hz2 := two_le_abs_of_notMem_three hz; have hM_ne : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  have hbsq := bForm_sq_ge hz2 hα hβ
  have hb_ne : (M : ℝ) * bForm α β ≠ 0 := fun h0 ↦ (mul_eq_zero.mp h0).elim hM_ne fun h ↦ by
    rw [h] at hbsq; nlinarith [sq_pos_of_ne_zero hM_ne]
  rcases lt_or_gt_of_ne hb_ne with hneg | hpos
  · right; rw [mem_branchOf_iff_bForm_pos hz2 hM (neg_mem_levelSet_iff.mpr hα) hβ, bForm_neg_left]
    linarith
  · exact Or.inl ((mem_branchOf_iff_bForm_pos hz2 hM hα hβ).mpr hpos)

/-- Oriented-area concavity inequality on non-elliptic branches: for $z \notin \{-1, 0, 1\}$,
$M \ne 0$, $\alpha_1, \alpha_2 \in B$, and $\delta \in B_{\alpha_1, \alpha_2}$,
$|\langle \alpha_1, \delta \rangle| + |\langle \delta, \alpha_2 \rangle| \le
|\langle \alpha_1, \alpha_2 \rangle|$. -/
theorem abs_realOrientedArea_add_le {z M : ℤ} (hz : z ∉ ({-1, 0, 1} : Set ℤ)) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) {α₁ α₂ δ : RealZRing z}
    (hα₁ : α₁ ∈ B) (hα₂ : α₂ ∈ B) (hδ : δ ∈ closedBranch B α₁ α₂) :
    |realOrientedArea α₁ δ| + |realOrientedArea δ α₂| ≤ |realOrientedArea α₁ α₂| := by
  obtain ⟨hδB, hprod_le⟩ := mem_closedBranch_iff.mp hδ
  have hz2 := two_le_abs_of_notMem_three hz; have hM_ne : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  have hδM := hB.subset_levelSet hδB; have hB_eq := hB.eq_branchOf_of_mem hδB
  have hcoef : ∀ γ ∈ B, 1 ≤ bForm γ δ / (2 * (M : ℝ)) := fun γ hγ ↦ by
    have hγM := hB.subset_levelSet hγ
    have hpos : 0 < (M : ℝ) * bForm γ δ := by
      rw [bForm_comm]; exact (mem_branchOf_iff_bForm_pos hz2 hM hδM hγM).mp (hB_eq ▸ hγ)
    have hc_pos : 0 < bForm γ δ / (2 * (M : ℝ)) := by
      rw [div_pos_iff]; rcases lt_or_gt_of_ne hM_ne with _ | _
      · exact Or.inr ⟨by nlinarith, by linarith⟩
      · exact Or.inl ⟨by nlinarith, by linarith⟩
    have hc_sq : 1 ≤ (bForm γ δ / (2 * (M : ℝ))) ^ 2 := by
      rw [div_pow, one_le_div (by positivity)]; linarith [bForm_sq_ge hz2 hγM hδM]
    nlinarith
  set c₁ := bForm α₂ δ / (2 * (M : ℝ)); set c₂ := bForm α₁ δ / (2 * (M : ℝ))
  set u := realOrientedArea α₁ δ; set v := realOrientedArea δ α₂
  have hc₁ : 1 ≤ c₁ := hcoef α₂ hα₂; have hc₂ : 1 ≤ c₂ := hcoef α₁ hα₁
  have hlin : realOrientedArea α₁ α₂ = c₁ * u + c₂ * v := by
    have hid := two_mul_norm_mul_orientedArea α₁ α₂ δ; rw [mem_levelSet_iff.mp hδM] at hid
    have h2M : 2 * (M : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hM_ne
    apply mul_left_cancel₀ h2M; dsimp only [c₁, c₂, u, v]; rw [hid]; field_simp [h2M]
  have hsame : 0 ≤ u * v := by
    dsimp only [u, v]; rw [realOrientedArea_swap δ α₂, mul_neg] at hprod_le; linarith
  have habs_mul : |u| * |v| = u * v := by rw [← abs_mul, abs_of_nonneg hsame]
  have hdiff : (c₁ * u + c₂ * v) ^ 2 - (|u| + |v|) ^ 2 =
      (c₁ ^ 2 - 1) * u ^ 2 + (c₂ ^ 2 - 1) * v ^ 2 + 2 * (c₁ * c₂ - 1) * (u * v) := by
    linear_combination -sq_abs u - sq_abs v - 2 * habs_mul
  have hsq : (|u| + |v|) ^ 2 ≤ realOrientedArea α₁ α₂ ^ 2 := by
    rw [hlin]
    nlinarith [mul_nonneg (show 0 ≤ c₁ ^ 2 - 1 by nlinarith) (sq_nonneg u),
      mul_nonneg (show 0 ≤ c₂ ^ 2 - 1 by nlinarith) (sq_nonneg v),
      mul_nonneg (show 0 ≤ c₁ * c₂ - 1 by nlinarith) hsame]
  nlinarith [sq_abs (realOrientedArea α₁ α₂), abs_nonneg (realOrientedArea α₁ α₂),
    abs_nonneg u, abs_nonneg v]

/-- Two-branch decomposition of $S_M$ and oriented-area concavity inequality for
$z \notin \{-1, 0, 1\}$ and $M \ne 0$. -/
theorem fact_ineq_concave {z M : ℤ} (hz : z ∉ ({-1, 0, 1} : Set ℤ)) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) {α₁ α₂ δ : RealZRing z}
    (hα₁ : α₁ ∈ B) (hα₂ : α₂ ∈ B) (hδ : δ ∈ closedBranch B α₁ α₂) :
    (IsBranch z M ((- ·) '' B) ∧ B ≠ (- ·) '' B ∧ levelSet z M = B ∪ (- ·) '' B) ∧
    |realOrientedArea α₁ δ| + |realOrientedArea δ α₂| ≤ |realOrientedArea α₁ α₂| :=
  ⟨⟨hB.neg_image, hB.ne_neg hz hM, hB.levelSet_eq_union_neg hz hM⟩,
    abs_realOrientedArea_add_le hz hM hB hα₁ hα₂ hδ⟩

/-- At $z = 2$ ($M \ne 0$), the branches of $S_M$ are straight lines, so the concavity inequality
of `fact_ineq_concave` holds with equality on every closed branch segment. -/
theorem example_fact_ineq_eq_of_two {M : ℤ} (hM : M ≠ 0) {B : Set (RealZRing 2)}
    (hB : IsBranch 2 M B) {α₁ α₂ δ : RealZRing 2}
    (hα₁ : α₁ ∈ B) (hα₂ : α₂ ∈ B) (hδ : δ ∈ closedBranch B α₁ α₂) :
    |realOrientedArea α₁ δ| + |realOrientedArea δ α₂| = |realOrientedArea α₁ α₂| := by
  obtain ⟨hδB, hprod_le⟩ := mem_closedBranch_iff.mp hδ
  have hM_ne : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hM
  have hδM := hB.subset_levelSet hδB; have hB_eq := hB.eq_branchOf_of_mem hδB
  have hb_eq : ∀ γ ∈ B, bForm γ δ = 2 * (M : ℝ) := fun γ hγ ↦ by
    have hγM := hB.subset_levelSet hγ
    have hpos : 0 < (M : ℝ) * bForm γ δ := by
      rw [bForm_comm]; exact (mem_branchOf_iff_bForm_pos (by decide) hM hδM hγM).mp (hB_eq ▸ hγ)
    have hid : bForm γ δ ^ 2 = (2 * (M : ℝ)) ^ 2 := by
      dsimp only [bForm]
      have h1 := mem_levelSet_iff.mp hγM; have h2 := mem_levelSet_iff.mp hδM
      rw [realZRing_norm_eq] at h1 h2; simp only [Int.cast_ofNat] at h1 h2 ⊢
      calc _ = 4 * (γ.re ^ 2 + 2 * γ.re * γ.im + γ.im ^ 2) *
            (δ.re ^ 2 + 2 * δ.re * δ.im + δ.im ^ 2) := by ring
        _ = (2 * (M : ℝ)) ^ 2 := by rw [h1, h2]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hid with heq | heq
    · exact heq
    · exfalso; rw [heq] at hpos; nlinarith [sq_pos_of_ne_zero hM_ne]
  have hid := two_mul_norm_mul_orientedArea α₁ α₂ δ
  rw [mem_levelSet_iff.mp hδM, hb_eq α₂ hα₂, hb_eq α₁ hα₁] at hid
  have hsum : realOrientedArea α₁ α₂ = realOrientedArea α₁ δ + realOrientedArea δ α₂ :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hM_ne) (by linarith)
  have hsame : 0 ≤ realOrientedArea α₁ δ * realOrientedArea δ α₂ := by
    rw [realOrientedArea_swap δ α₂, mul_neg] at hprod_le; linarith
  rw [hsum]
  rcases le_or_gt 0 (realOrientedArea α₁ δ) with h1 | h1
  · rcases eq_or_lt_of_le h1 with h0 | h1'
    · simp [← h0]
    · have h2 : 0 ≤ realOrientedArea δ α₂ := by
        by_contra hlt; push Not at hlt; linarith [mul_neg_of_pos_of_neg h1' hlt]
      rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (add_nonneg h1 h2)]
  · have h2 : realOrientedArea δ α₂ ≤ 0 := by
      by_contra hgt; push Not at hgt; linarith [mul_neg_of_neg_of_pos h1 hgt]
    rw [abs_of_neg h1, abs_of_nonpos h2, abs_of_neg (add_neg_of_neg_of_nonpos h1 h2)]; ring

/-! ### Section 4.3 (cont.): Subbranch transformation rules and containment lemmas -/

@[simp, grind =] theorem neg_mem_subbranch_neg_iff {z M : ℤ} {α β : RealZRing z} :
    -β ∈ subbranch z M (-α) ↔ β ∈ subbranch z M α := by
  have hIneg : Ineg z (-α) = -Ineg z α := by simp [Ineg_apply]
  rw [subbranch_def, subbranch_def]; split_ifs <;> simp [Ipos_neg, hIneg]
theorem neg_image_subbranch (z M : ℤ) (α : RealZRing z) :
    (- ·) '' subbranch z M α = subbranch z M (-α) := by
  ext β; exact ⟨by rintro ⟨γ, hγ, rfl⟩; exact neg_mem_subbranch_neg_iff.mpr hγ,
    fun hβ ↦ ⟨-β, neg_mem_subbranch_neg_iff.mp (by simpa using hβ), neg_neg β⟩⟩
@[simp, grind =] theorem Ipos_zpow_mem_subbranch_iff {z M n : ℤ} {α β : RealZRing z} :
    (Ipos z ^ n) β ∈ subbranch z M ((Ipos z ^ n) α) ↔ β ∈ subbranch z M α := by
  have hcp : Ipos z ((Ipos z ^ n) α) = (Ipos z ^ n) (Ipos z α) := by
    change ((Ipos z ^ (1 : ℤ)) * (Ipos z ^ n)) α = ((Ipos z ^ n) * (Ipos z ^ (1 : ℤ))) α
    rw [← zpow_add, ← zpow_add, add_comm]
  have hcn : Ineg z ((Ipos z ^ n) α) = (Ipos z ^ n) (Ineg z α) := by
    simpa [Equiv.Perm.mul_apply] using
      congrArg (fun p : Equiv.Perm (RealZRing z) ↦ p α) ((Ipos_comm_Ineg z).zpow_left n).symm
  rw [subbranch_def, subbranch_def]; split_ifs <;> simp [hcp, hcn]
@[simp] theorem Ipos_zpow_image_subbranch (z M n : ℤ) (α₀ : RealZRing z) :
    (Ipos z ^ n) '' subbranch z M α₀ = subbranch z M ((Ipos z ^ n) α₀) :=
  perm_zpow_image_of_iff (Ipos z) (subbranch z M) n (fun _ _ ↦ Ipos_zpow_mem_subbranch_iff) α₀
@[simp, grind =] theorem Ineg_zpow_mem_subbranch_iff {z M n : ℤ} {α β : RealZRing z} :
    (Ineg z ^ n) β ∈ subbranch z M ((Ineg z ^ n) α) ↔ β ∈ subbranch z M α := by
  have hcp : Ipos z ((Ineg z ^ n) α) = (Ineg z ^ n) (Ipos z α) := by
    simpa [Equiv.Perm.mul_apply] using
      congrArg (fun p : Equiv.Perm (RealZRing z) ↦ p α) ((Ipos_comm_Ineg z).zpow_right n)
  have hcn : Ineg z ((Ineg z ^ n) α) = (Ineg z ^ n) (Ineg z α) := by
    change ((Ineg z ^ (1 : ℤ)) * (Ineg z ^ n)) α = ((Ineg z ^ n) * (Ineg z ^ (1 : ℤ))) α
    rw [← zpow_add, ← zpow_add, add_comm]
  rw [subbranch_def, subbranch_def]; split_ifs <;> simp [hcp, hcn]
@[simp] theorem Ineg_zpow_image_subbranch (z M n : ℤ) (α₀ : RealZRing z) :
    (Ineg z ^ n) '' subbranch z M α₀ = subbranch z M ((Ineg z ^ n) α₀) :=
  perm_zpow_image_of_iff (Ineg z) (subbranch z M) n (fun _ _ ↦ Ineg_zpow_mem_subbranch_iff) α₀

/-- For $z \ne 0$, `Phi z` maps `subbranch z M α₀` onto `subbranch (-z) M (Phi z α₀)`. -/
theorem Phi_image_subbranch {z : ℤ} (hz : z ≠ 0) (M : ℤ) (α₀ : RealZRing z) :
    Phi z '' subbranch z M α₀ = subbranch (-z) M (Phi z α₀) := by
  have hmem : ∀ β : RealZRing z,
      Phi z β ∈ subbranch (-z) M (Phi z α₀) ↔ β ∈ subbranch z M α₀ := fun β ↦ by
    rcases lt_or_gt_of_ne hz with hz_neg | hz_pos <;> rcases le_or_gt 0 M with hM | hM
    · rw [mem_subbranch_of_nonneg_of_nonneg (by omega) hM, mem_subbranch_of_neg_of_nonneg hz_neg hM,
        ← Phi_Ineg, realOrientedArea_Phi, realOrientedArea_Phi]; simp [mem_levelSet_iff]
    · rw [mem_subbranch_of_nonneg_of_neg (by omega) hM, mem_subbranch_of_neg_of_neg hz_neg hM,
        ← Phi_Ineg, realOrientedArea_Phi, realOrientedArea_Phi]; simp [mem_levelSet_iff]
    · rw [mem_subbranch_of_neg_of_nonneg (by omega) hM,
        mem_subbranch_of_nonneg_of_nonneg hz_pos.le hM,
        ← Phi_Ipos, realOrientedArea_Phi, realOrientedArea_Phi]; simp [mem_levelSet_iff]
    · rw [mem_subbranch_of_neg_of_neg (by omega) hM, mem_subbranch_of_nonneg_of_neg hz_pos.le hM,
        ← Phi_Ipos, realOrientedArea_Phi, realOrientedArea_Phi]; simp [mem_levelSet_iff]
  ext γ; exact ⟨by rintro ⟨β, hβ, rfl⟩; exact (hmem β).mpr hβ,
    fun hγ ↦ ⟨(Phi z).symm γ, (hmem _).mp (by simpa using hγ), (Phi z).apply_symm_apply γ⟩⟩

/-- `Phi z` maps `closedBranch B α₁ α₂` onto `closedBranch (Phi z '' B) (Phi z α₁) (Phi z α₂)`. -/
@[simp] theorem Phi_image_closedBranch (z : ℤ) (B : Set (RealZRing z)) (α₁ α₂ : RealZRing z) :
    Phi z '' closedBranch B α₁ α₂ = closedBranch (Phi z '' B) (Phi z α₁) (Phi z α₂) := by
  ext γ
  exact ⟨by rintro ⟨β, ⟨hβB, hp⟩, rfl⟩
            exact ⟨⟨β, hβB, rfl⟩,
              by rw [realOrientedArea_Phi, realOrientedArea_Phi, neg_mul_neg]; exact hp⟩,
    by rintro ⟨⟨β, hβB, rfl⟩, hp⟩
       rw [realOrientedArea_Phi, realOrientedArea_Phi, neg_mul_neg] at hp
       exact ⟨β, ⟨hβB, hp⟩, rfl⟩⟩

/-- Equivariance of subbranches and closed branches under $\mathrm{I}_+^n$, $\mathrm{I}_-^n$, and
the ring isomorphism $\Phi$. -/
theorem lem_branch_rules (z M : ℤ) (α₀ α₁ α₂ : RealZRing z) (B : Set (RealZRing z)) :
    (∀ n : ℤ, (Ipos z ^ n) '' subbranch z M α₀ = subbranch z M ((Ipos z ^ n) α₀) ∧
      (Ineg z ^ n) '' subbranch z M α₀ = subbranch z M ((Ineg z ^ n) α₀)) ∧
    (z ≠ 0 → Phi z '' subbranch z M α₀ = subbranch (-z) M (Phi z α₀)) ∧
    ((IsBranch z M B → IsBranch (-z) M (Phi z '' B)) ∧
      Phi z '' closedBranch B α₁ α₂ = closedBranch (Phi z '' B) (Phi z α₁) (Phi z α₂)) :=
  ⟨fun n ↦ ⟨Ipos_zpow_image_subbranch z M n α₀, Ineg_zpow_image_subbranch z M n α₀⟩,
    fun hz ↦ Phi_image_subbranch hz M α₀,
    ⟨fun hB ↦ hB.Phi_image, Phi_image_closedBranch z B α₁ α₂⟩⟩

/-- For $z \ge 2$ and $M \ne 0$, every subbranch $B_{\alpha_0}$ with $\alpha_0 \in B$ is contained
in $B_{\alpha_0, \mathrm{I}_+(\alpha_0)} \subseteq B$. -/
theorem subbranch_subset_closedBranch_Ipos {z M : ℤ} (hz : 2 ≤ z) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) {α₀ : RealZRing z} (hα₀ : α₀ ∈ B) :
    subbranch z M α₀ ⊆ closedBranch B α₀ (Ipos z α₀) := by
  intro γ hγ
  have hz' : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hz_abs : 2 ≤ |z| := le_abs.mpr (Or.inl hz)
  have hα₀M := hB.subset_levelSet hα₀; have hBeq := hB.eq_branchOf_of_mem hα₀
  have hb := bForm_eq_sub_Ipos α₀ γ
  rcases lt_or_gt_of_ne hM with hM_neg | hM_pos
  · obtain ⟨hγM, hle, hgt⟩ := (mem_subbranch_of_nonneg_of_neg (by omega) hM_neg).mp hγ
    have : (M : ℝ) < 0 := by exact_mod_cast hM_neg
    have : bForm α₀ γ < 0 := by nlinarith
    exact ⟨by rw [hBeq, mem_branchOf_iff_bForm_pos hz_abs hM hα₀M hγM]; nlinarith, by nlinarith⟩
  · obtain ⟨hγM, hge, hlt⟩ := (mem_subbranch_of_nonneg_of_pos (by omega) hM_pos).mp hγ
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have : 0 < bForm α₀ γ := by nlinarith
    exact ⟨by rw [hBeq, mem_branchOf_iff_bForm_pos hz_abs hM hα₀M hγM]; nlinarith, by nlinarith⟩

/-- For $z \le -2$ and $M \ne 0$, every subbranch $B_{\alpha_0}$ with $\alpha_0 \in B$ is contained
in $B_{\alpha_0, \mathrm{I}_-(\alpha_0)} \subseteq B$. -/
theorem subbranch_subset_closedBranch_Ineg {z M : ℤ} (hz : z ≤ -2) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) {α₀ : RealZRing z} (hα₀ : α₀ ∈ B) :
    subbranch z M α₀ ⊆ closedBranch B α₀ (Ineg z α₀) := fun γ hγ ↦ by
  have hcb := subbranch_subset_closedBranch_Ipos (z := -z) (M := M) (by omega) hM
    hB.Phi_image (α₀ := Phi z α₀) ⟨α₀, hα₀, rfl⟩
    (by rw [← Phi_image_subbranch (by omega)]; exact ⟨γ, hγ, rfl⟩)
  rwa [← Phi_Ineg, ← Phi_image_closedBranch, (Phi z).injective.mem_set_image] at hcb

/-- Monotonicity of closed branch segments: if $\gamma \in B_{\alpha_1, \alpha_2}$, then both
$B_{\alpha_1, \gamma}$ and $B_{\alpha_2, \gamma}$ are subsets of $B_{\alpha_1, \alpha_2}$. -/
theorem closedBranch_subset_of_mem {z M : ℤ} (hz : z ∉ ({-1, 0, 1} : Set ℤ)) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) {α₁ α₂ γ : RealZRing z}
    (hα₁ : α₁ ∈ B) (hα₂ : α₂ ∈ B) (hγ : γ ∈ closedBranch B α₁ α₂) :
    closedBranch B α₁ γ ⊆ closedBranch B α₁ α₂ ∧
    closedBranch B α₂ γ ⊆ closedBranch B α₁ α₂ := by
  have hleft : ∀ {u v : RealZRing z}, u ∈ B → v ∈ B → γ ∈ closedBranch B u v →
      closedBranch B u γ ⊆ closedBranch B u v := fun {u v} hu hv hγuv δ hδ ↦ by
    obtain ⟨hδB, hδ_le⟩ := mem_closedBranch_iff.mp hδ
    refine ⟨hδB, ?_⟩; by_contra hgt; push Not at hgt
    have hδ_vγ : δ ∈ closedBranch B v γ := ⟨hδB, by
      by_contra hpos; push Not at hpos
      nlinarith [mul_pos hgt hpos, sq_nonneg (realOrientedArea v δ)]⟩
    have hcycle : ∀ {a b : RealZRing z}, a ∈ B → b ∈ B → γ ∈ closedBranch B a b →
        δ ∈ closedBranch B a γ → realOrientedArea b a * realOrientedArea b δ ≤ 0 →
        realOrientedArea b δ = 0 := fun {a b} ha hb hγab hδa hba ↦ by
      have h1 := abs_realOrientedArea_add_le hz hM hB ha hδB
        ⟨hb, by rw [realOrientedArea_swap b a, realOrientedArea_swap b δ, neg_mul_neg]; exact hba⟩
      have h2 := abs_realOrientedArea_add_le hz hM hB ha hb hγab
      have h3 := abs_realOrientedArea_add_le hz hM hB ha hγab.1 hδa
      exact abs_nonpos_iff.mp (by
        linarith [abs_nonneg (realOrientedArea γ b), abs_nonneg (realOrientedArea δ γ)])
    have hdichot : realOrientedArea u v * realOrientedArea u δ ≤ 0 ∨
        realOrientedArea v u * realOrientedArea v δ ≤ 0 := by
      rw [realOrientedArea_swap u v]; by_contra hb; push Not at hb
      nlinarith [mul_pos hb.1 hb.2, sq_nonneg (realOrientedArea u v)]
    rcases hdichot with huv | hvu
    · have h0 := hcycle hv hu (closedBranch_comm B u v ▸ hγuv) hδ_vγ huv; simp [h0] at hgt
    · have h0 := hcycle hu hv hγuv hδ hvu; simp [h0] at hgt
  exact ⟨hleft hα₁ hα₂ hγ, by rw [closedBranch_comm B α₁ α₂] at hγ ⊢; exact hleft hα₂ hα₁ hγ⟩

/-- Containment of subbranches in closed branches and monotonicity of nested closed branches for
$z \notin \{-1, 0, 1\}$ and $M \ne 0$. -/
theorem lem_sub_closed_branch {z M : ℤ} (hz : z ∉ ({-1, 0, 1} : Set ℤ)) (hM : M ≠ 0)
    {B : Set (RealZRing z)} (hB : IsBranch z M B) {α₀ α₁ α₂ γ : RealZRing z}
    (hα₀ : α₀ ∈ B) (hα₁ : α₁ ∈ B) (hα₂ : α₂ ∈ B) :
    ((0 ≤ z →
        subbranch z M α₀ ⊆ closedBranch B α₀ (Ipos z α₀) ∧
          closedBranch B α₀ (Ipos z α₀) ⊆ B) ∧
      (z < 0 →
        subbranch z M α₀ ⊆ closedBranch B α₀ (Ineg z α₀) ∧
          closedBranch B α₀ (Ineg z α₀) ⊆ B)) ∧
    (γ ∈ closedBranch B α₁ α₂ →
      closedBranch B α₁ γ ⊆ closedBranch B α₁ α₂ ∧
        closedBranch B α₂ γ ⊆ closedBranch B α₁ α₂) := by
  have hz' := hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz'
  exact ⟨⟨fun _ ↦ ⟨subbranch_subset_closedBranch_Ipos (by omega) hM hB hα₀,
      closedBranch_subset B α₀ (Ipos z α₀)⟩,
    fun _ ↦ ⟨subbranch_subset_closedBranch_Ineg (by omega) hM hB hα₀,
      closedBranch_subset B α₀ (Ineg z α₀)⟩⟩,
    fun hγ ↦ closedBranch_subset_of_mem hz hM hB hα₁ hα₂ hγ⟩

end Papers.arxiv_2411_00649
