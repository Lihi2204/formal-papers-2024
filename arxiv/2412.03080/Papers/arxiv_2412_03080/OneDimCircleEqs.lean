module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.FiniteMassCenterBasic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Circle Parametrization, Equal-Mass Scaling Function $f$, and Functional Equations

Angular parametrization $\theta \mapsto (\cos \theta, \sin \theta)$ of $\mathbb{S}^1$, the
equal-mass scaling function $f(d)$ characterizing $\mathbf{u} \oplus \mathbf{v} =
f(d)(\mathbf{u} + \mathbf{v})$ for equal-mass material vectors on $\mathbb{S}^1$, continuity of
$f$ on $[0, \pi)$, and the functional equations $f(\pi - d) = f(d / 2) f(\pi - d / 2)$,
$f(\pi / 2) = 1$, and $f(d / 2) = 1 \iff f(d) = 1$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.ambient_one_ext`, `Papers.arxiv_2412_03080.scaleNonneg_congr`:
  shared 1D ambient extensionality and nonnegative-scaling congruence helpers.
* `Papers.arxiv_2412_03080.circlePoint`, `Papers.arxiv_2412_03080.circleUnitVec`,
  `Papers.arxiv_2412_03080.dist_circlePoint_eq_abs_sub`:
  angular parametrization of $\mathbb{S}^1$ and unit-mass circle material vectors.
* `Papers.arxiv_2412_03080.circleScaleFn`,
  `Papers.arxiv_2412_03080.MassCenterSystem.op_eq_circleScaleFn_scaleNonneg_add`,
  `Papers.arxiv_2412_03080.circleScaleFn_pi_sub`,
  `Papers.arxiv_2412_03080.circleScaleFn_pi_div_two`,
  `Papers.arxiv_2412_03080.circleScaleFn_half_eq_one_iff`:
  equal-mass scaling function $f$, continuity on $[0, \pi)$, and its functional equations.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  3.5.1 (`\label{s1}`, lines 904–980,
  Figure `circle1.tex`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Shared 1D Helpers and Circle Angular Parametrization -/

/-- Extensionality on `Ambient 1` via coordinates `0` and `1`. -/
theorem ambient_one_ext {u v : Ambient 1} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

/-- Congruence in the nonnegative scalar argument of `MaterialVec.scaleNonneg`. -/
theorem scaleNonneg_congr {G : GeometryKind} {n : ℕ} {r₁ r₂ : ℝ} (h : r₁ = r₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (a : MaterialVec G n) :
    MaterialVec.scaleNonneg r₁ hr₁ a = MaterialVec.scaleNonneg r₂ hr₂ a := by subst h; rfl

/-- Angular parametrization $\theta \mapsto (\cos \theta, \sin \theta)$ of $\mathbb{S}^1$. -/
def circlePoint (θ : ℝ) : ModelSpace .spherical 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_modelSet_spherical, ambientBilin_apply, deltaSign_spherical]
    simp only [Fin.sum_univ_one, Fin.castSucc_zero, Fin.last, Fin.mk_one, one_mul]
    change Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1
    linarith [Real.cos_sq_add_sin_sq θ]⟩

theorem val_circlePoint_def (θ : ℝ) :
    (circlePoint θ).val = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

@[simp, grind =] theorem val_circlePoint_zero (θ : ℝ) :
    (circlePoint θ).val 0 = Real.cos θ := by rfl

@[simp, grind =] theorem val_circlePoint_one (θ : ℝ) :
    (circlePoint θ).val 1 = Real.sin θ := by rfl

theorem continuous_circlePoint : Continuous circlePoint := by
  rw [ModelSpace.isInducing_val.continuous_iff]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin)

theorem ambientBilin_circlePoint (α β : ℝ) :
    ambientBilin .spherical 1 (circlePoint α).val (circlePoint β).val = Real.cos (α - β) := by
  rw [ambientBilin_apply, deltaSign_spherical, Real.cos_sub]; simp

/-- When $|\alpha - \beta| \le \pi$, `dist (circlePoint α) (circlePoint β) = |α - β|`. -/
theorem dist_circlePoint_eq_abs_sub {α β : ℝ} (h : |α - β| ≤ Real.pi) :
    dist (circlePoint α) (circlePoint β) = |α - β| := by
  apply Real.injOn_cos (ModelSpace.dist_spherical_mem_Icc _ _) ⟨abs_nonneg _, h⟩
  rw [ModelSpace.cos_dist_spherical, ambientBilin_circlePoint, Real.cos_abs]

/-- Ordered distance formula `dist (circlePoint α) (circlePoint β) = β - α` when
$0 \le \beta - \alpha \le \pi$. -/
theorem dist_circlePoint_of_le {α β : ℝ} (h1 : α ≤ β) (h2 : β - α ≤ Real.pi) :
    dist (circlePoint α) (circlePoint β) = β - α := by
  rw [dist_circlePoint_eq_abs_sub (by rw [abs_of_nonpos (by linarith)]; linarith),
    abs_of_nonpos (by linarith)]; ring

/-- Unit-mass circle material vector $(\cos \theta, \sin \theta) \in \mathbb{R}^+ \mathbb{S}^1$. -/
def circleUnitVec (θ : ℝ) : MaterialVec .spherical 1 :=
  MaterialVec.ofMassPoint 1 zero_le_one (circlePoint θ)

theorem circleUnitVec_def (θ : ℝ) :
    circleUnitVec θ = MaterialVec.ofMassPoint 1 zero_le_one (circlePoint θ) := by rfl

@[simp, grind =] theorem vec_circleUnitVec (θ : ℝ) :
    (circleUnitVec θ).vec = (circlePoint θ).val := by simp [circleUnitVec_def]

theorem mass_circleUnitVec (θ : ℝ) :
    (circleUnitVec θ).mass = 1 := by simp [circleUnitVec_def]

theorem circleUnitVec_ne_zero (θ : ℝ) : circleUnitVec θ ≠ 0 := by
  rw [← MaterialVec.mass_pos_iff, mass_circleUnitVec]; exact zero_lt_one

@[simp, grind =] theorem toModelSpace_circleUnitVec (θ : ℝ)
    (hne : circleUnitVec θ ≠ 0 := circleUnitVec_ne_zero θ) :
    (circleUnitVec θ).toModelSpace hne = circlePoint θ := by simp [circleUnitVec_def]

theorem continuous_circleUnitVec : Continuous circleUnitVec := by
  rw [(MaterialVec.isInducing_vec .spherical 1).continuous_iff,
    show MaterialVec.vec ∘ circleUnitVec = ModelSpace.val ∘ circlePoint from
      funext vec_circleUnitVec]
  exact ModelSpace.continuous_val.comp continuous_circlePoint

/-- Antipodal unit-mass vectors at angles `0` and `π` sum to `0`. -/
theorem circleUnitVec_zero_add_pi : circleUnitVec 0 + circleUnitVec Real.pi = 0 :=
  MaterialVec.ext (ambient_one_ext (by simp) (by simp))

/-- Sum of two unit-mass circle vectors when $\cos((\beta - \alpha)/2) \ge 0$. -/
theorem circleUnitVec_add_eq_scaleNonneg {α β : ℝ} (hcos : 0 ≤ Real.cos ((β - α) / 2)) :
    circleUnitVec α + circleUnitVec β = MaterialVec.scaleNonneg (2 * Real.cos ((β - α) / 2))
      (by positivity) (circleUnitVec ((α + β) / 2)) := by
  have h1 : (α + β) / 2 - (β - α) / 2 = α := by ring
  have h2 : (α + β) / 2 + (β - α) / 2 = β := by ring
  refine MaterialVec.ext (ambient_one_ext ?_ ?_) <;>
    simp only [MaterialVec.vec_add, MaterialVec.vec_scaleNonneg, vec_circleUnitVec, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, val_circlePoint_zero, val_circlePoint_one]
  · have := Real.cos_sub ((α + β) / 2) ((β - α) / 2)
    have := Real.cos_add ((α + β) / 2) ((β - α) / 2); rw [h1] at *; rw [h2] at *; linarith
  · have := Real.sin_sub ((α + β) / 2) ((β - α) / 2)
    have := Real.sin_add ((α + β) / 2) ((β - α) / 2); rw [h1] at *; rw [h2] at *; linarith

theorem mass_circleUnitVec_zero_add_of_mem_Icc {d : ℝ} (hd : d ∈ Icc 0 Real.pi) :
    (circleUnitVec 0 + circleUnitVec d).mass = 2 * Real.cos (d / 2) := by
  have hcos : 0 ≤ Real.cos ((d - 0) / 2) := by
    rw [sub_zero]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hd.1, Real.pi_pos], by linarith [hd.2]⟩
  rw [circleUnitVec_add_eq_scaleNonneg hcos, MaterialVec.mass_scaleNonneg, mass_circleUnitVec,
    sub_zero, mul_one]

theorem mass_circleUnitVec_zero_add_pos_of_mem_Ico {d : ℝ} (hd : d ∈ Ico 0 Real.pi) :
    0 < (circleUnitVec 0 + circleUnitVec d).mass := by
  rw [mass_circleUnitVec_zero_add_of_mem_Icc ⟨hd.1, hd.2.le⟩]
  linarith [Real.cos_pos_of_mem_Ioo (x := d / 2)
    ⟨by linarith [hd.1, Real.pi_pos], by linarith [hd.2, Real.pi_pos]⟩]

/-! ### 2. Equal-Mass Scaling Function $f$ and Functional Equations -/

/-- Equal-mass scaling function $f(d)$ on $\mathbb{S}^1$, with $f(\pi) = 1$. -/
def circleScaleFn (F : MassCenterSystem .spherical 1) (d : ℝ) : ℝ :=
  if (circleUnitVec 0 + circleUnitVec d).mass = 0 then 1
  else (F.op (circleUnitVec 0) (circleUnitVec d)).mass / (circleUnitVec 0 + circleUnitVec d).mass

theorem circleScaleFn_def (F : MassCenterSystem .spherical 1) (d : ℝ) :
    circleScaleFn F d = if (circleUnitVec 0 + circleUnitVec d).mass = 0 then 1
      else (F.op (circleUnitVec 0) (circleUnitVec d)).mass /
        (circleUnitVec 0 + circleUnitVec d).mass := by rfl

theorem circleScaleFn_nonneg (F : MassCenterSystem .spherical 1) (d : ℝ) :
    0 ≤ circleScaleFn F d := by
  rw [circleScaleFn_def]; split_ifs
  · exact zero_le_one
  · exact div_nonneg (MaterialVec.mass_nonneg _) (MaterialVec.mass_nonneg _)

theorem circleScaleFn_eq_div_of_mem_Ico (F : MassCenterSystem .spherical 1) {d : ℝ}
    (hd : d ∈ Ico 0 Real.pi) : circleScaleFn F d =
      (F.op (circleUnitVec 0) (circleUnitVec d)).mass / (2 * Real.cos (d / 2)) := by
  have hpos := mass_circleUnitVec_zero_add_pos_of_mem_Ico hd
  rw [circleScaleFn_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne',
    mass_circleUnitVec_zero_add_of_mem_Icc ⟨hd.1, hd.2.le⟩]

theorem circleScaleFn_pos_of_mem_Ico (F : MassCenterSystem .spherical 1) {d : ℝ}
    (hd : d ∈ Ico 0 Real.pi) : 0 < circleScaleFn F d := by
  have hpos := mass_circleUnitVec_zero_add_pos_of_mem_Ico hd
  rw [circleScaleFn_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']
  exact div_pos ((MaterialVec.mass_pos_iff _).mpr
    ((F.op_ne_zero_iff _ _).mpr ((MaterialVec.mass_pos_iff _).mp hpos))) hpos

theorem circleScaleFn_zero (F : MassCenterSystem .spherical 1) :
    circleScaleFn F 0 = 1 := by
  rw [circleScaleFn_eq_div_of_mem_Ico F ⟨le_rfl, Real.pi_pos⟩]
  have hop : F.op (circleUnitVec 0) (circleUnitVec 0) =
      MaterialVec.scaleNonneg 2 (by norm_num) (circleUnitVec 0) := by
    conv_lhs => rw [(MaterialVec.scaleNonneg_one_left (circleUnitVec 0)).symm]
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      F.op_overlapping 1 1 zero_le_one zero_le_one (circleUnitVec 0)
  rw [hop, MaterialVec.mass_scaleNonneg, mass_circleUnitVec, zero_div, Real.cos_zero]; norm_num

theorem circleScaleFn_pi (F : MassCenterSystem .spherical 1) :
    circleScaleFn F Real.pi = 1 := by
  rw [circleScaleFn_def, circleUnitVec_zero_add_pi, MaterialVec.mass_zero]; simp

theorem continuousOn_circleScaleFn_Ico (F : MassCenterSystem .spherical 1) :
    ContinuousOn (circleScaleFn F) (Ico 0 Real.pi) := by
  refine ((((MaterialVec.continuous_mass .spherical 1).comp (F.continuous_op_comp continuous_const
    continuous_circleUnitVec)).continuousOn (s := Ico 0 Real.pi)).div
    (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).continuousOn
    fun d hd ↦ mul_ne_zero two_ne_zero (Real.cos_pos_of_mem_Ioo (x := d / 2)
      ⟨by linarith [hd.1, Real.pi_pos], by linarith [hd.2, Real.pi_pos]⟩).ne').congr
    fun _ hd ↦ circleScaleFn_eq_div_of_mem_Ico F hd

/-- Existence of an intrinsic isometry on $\mathbb{S}^1$ sending `circlePoint 0` to `p` and
`circlePoint (dist p q)` to `q`. -/
theorem exists_isometry_circlePoint_pair (p q : ModelSpace .spherical 1) :
    ∃ g : ModelSpace .spherical 1 ≃ᵢ ModelSpace .spherical 1,
      g (circlePoint 0) = p ∧ g (circlePoint (dist p q)) = q := by
  set d := dist p q; have hd := ModelSpace.dist_spherical_mem_Icc p q
  have hsq : ∀ r : ModelSpace .spherical 1, r.val 0 ^ 2 + r.val 1 ^ 2 = 1 := fun r ↦ by
    have h := r.ambientBilin_val_self_spherical; rw [ambientBilin_apply, deltaSign_spherical] at h
    simp only [Fin.sum_univ_one, Fin.castSucc_zero, Fin.last, Fin.mk_one, one_mul] at h; linarith
  have hp_sq := hsq p; have hq_sq := hsq q
  have hpq : p.val 0 * q.val 0 + p.val 1 * q.val 1 = Real.cos d := by
    have h := ModelSpace.cos_dist_spherical p q
    rw [ambientBilin_apply, deltaSign_spherical, Fin.sum_univ_one, Fin.castSucc_zero, Fin.last,
      Fin.mk_one, one_mul] at h; exact h.symm
  set s := -p.val 1 * q.val 0 + p.val 0 * q.val 1
  have hs_sq : s ^ 2 = Real.sin d ^ 2 := by
    have hlag : (p.val 0 * q.val 0 + p.val 1 * q.val 1) ^ 2 + s ^ 2 =
        (p.val 0 ^ 2 + p.val 1 ^ 2) * (q.val 0 ^ 2 + q.val 1 ^ 2) := by dsimp [s]; ring
    rw [hpq, hp_sq, hq_sq, mul_one] at hlag; linarith [Real.sin_sq_add_cos_sq d]
  set ε : ℝ := if 0 ≤ s then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
  have hε_s : ε * s = Real.sin d := by
    have h1 : |s| = Real.sin d := by
      have h := congrArg Real.sqrt hs_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hd)] at h
    dsimp [ε]; split_ifs with hs0
    · rw [one_mul, ← h1, abs_of_nonneg hs0]
    · push Not at hs0; rw [neg_one_mul, ← h1, abs_of_neg hs0]
  set e₂ : Ambient 1 := WithLp.toLp 2 ![-ε * p.val 1, ε * p.val 0]
  let fwd : Ambient 1 → Ambient 1 := fun z ↦ z 0 • p.val + z 1 • e₂
  let bwd : Ambient 1 → Ambient 1 := fun w ↦
    WithLp.toLp 2 ![p.val 0 * w 0 + p.val 1 * w 1, e₂ 0 * w 0 + e₂ 1 * w 1]
  have hbilin : ∀ u v : Ambient 1,
      ambientBilin .spherical 1 (fwd u) (fwd v) = ambientBilin .spherical 1 u v := fun u v ↦ by
    rw [ambientBilin_apply, ambientBilin_apply, deltaSign_spherical]
    simp only [fwd, e₂, Fin.sum_univ_one, Fin.castSucc_zero, Fin.last, Fin.mk_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    linear_combination (u 0 * v 0 + u 1 * v 1 * ε ^ 2) * hp_sq + u 1 * v 1 * hε_sq
  have hleft : ∀ u, bwd (fwd u) = u := fun u ↦ ambient_one_ext
    (by simp [bwd, fwd, e₂]; linear_combination u 0 * hp_sq)
    (by simp [bwd, fwd, e₂]; linear_combination u 1 * ε ^ 2 * hp_sq + u 1 * hε_sq)
  have hright : ∀ w, fwd (bwd w) = w := fun w ↦ ambient_one_ext
    (by simp [bwd, fwd, e₂]
        linear_combination w 0 * hp_sq + (w 0 * p.val 1 ^ 2 - w 1 * p.val 0 * p.val 1) * hε_sq)
    (by simp [bwd, fwd, e₂]
        linear_combination w 1 * hp_sq + (w 1 * p.val 0 ^ 2 - w 0 * p.val 0 * p.val 1) * hε_sq)
  refine ⟨{
    toFun r :=
      ⟨fwd r.val, by rw [mem_modelSet_spherical, hbilin, r.ambientBilin_val_self_spherical]⟩
    invFun r := ⟨bwd r.val, by
      rw [mem_modelSet_spherical, ← hbilin, hright, r.ambientBilin_val_self_spherical]⟩
    left_inv r := ModelSpace.ext (hleft r.val), right_inv r := ModelSpace.ext (hright r.val)
    isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ by
      rw [ModelSpace.dist_spherical_eq, ModelSpace.dist_spherical_eq, hbilin] },
    ModelSpace.ext (by change fwd (circlePoint 0).val = p.val; simp [fwd]),
    ModelSpace.ext (ambient_one_ext
      (by
        change (fwd (circlePoint d).val) 0 = q.val 0
        simp only [fwd, e₂, val_circlePoint_zero, val_circlePoint_one, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, ← hpq, ← hε_s]
        dsimp [s]
        linear_combination
          q.val 0 * hp_sq + (q.val 0 * p.val 1 ^ 2 - q.val 1 * p.val 0 * p.val 1) * hε_sq)
      (by
        change (fwd (circlePoint d).val) 1 = q.val 1
        simp only [fwd, e₂, val_circlePoint_zero, val_circlePoint_one, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, ← hpq, ← hε_s]
        dsimp [s]
        linear_combination
          q.val 1 * hp_sq + (q.val 1 * p.val 0 ^ 2 - q.val 0 * p.val 0 * p.val 1) * hε_sq))⟩

/-- Equal-mass scaling $\mathbf{u} \oplus \mathbf{v} = f(d) (\mathbf{u} + \mathbf{v})$ on
$\mathbb{S}^1$. -/
theorem MassCenterSystem.op_eq_circleScaleFn_scaleNonneg_add (F : MassCenterSystem .spherical 1)
    {u v : MaterialVec .spherical 1} (hu : u ≠ 0) (hv : v ≠ 0) (hmass : u.mass = v.mass) :
    F.op u v = MaterialVec.scaleNonneg
      (circleScaleFn F (dist (u.toModelSpace hu) (v.toModelSpace hv)))
      (circleScaleFn_nonneg F _) (u + v) := by
  set p := u.toModelSpace hu; set q := v.toModelSpace hv; set d := dist p q
  have hd := ModelSpace.dist_spherical_mem_Icc p q
  have h0d : F.op (circleUnitVec 0) (circleUnitVec d) = MaterialVec.scaleNonneg (circleScaleFn F d)
      (circleScaleFn_nonneg F d) (circleUnitVec 0 + circleUnitVec d) := by
    rcases eq_or_lt_of_le hd.2 with hpi | hlt
    · have hd' : d = Real.pi := hpi
      rw [hd', (F.op_eq_zero_iff _ _).mpr circleUnitVec_zero_add_pi, circleUnitVec_zero_add_pi,
        MaterialVec.scaleNonneg_zero_right]
    · have hpos := mass_circleUnitVec_zero_add_pos_of_mem_Ico ⟨hd.1, hlt⟩
      have hab : circleUnitVec 0 + circleUnitVec d ≠ 0 := (MaterialVec.mass_pos_iff _).mp hpos
      apply MaterialVec.ext
      rw [MaterialVec.vec_scaleNonneg,
        (F.op (circleUnitVec 0) (circleUnitVec d)).vec_eq_mass_smul_pointVec,
        F.pointVec_op_eq_pointVec_add_of_eq_mass (by simp) hab,
        MaterialVec.pointVec_of_ne_zero hab, smul_smul, circleScaleFn_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne', div_eq_mul_inv]
  obtain ⟨g, hgp, hgq⟩ := exists_isometry_circlePoint_pair p q
  set m := u.mass; have hm := u.mass_nonneg
  have hu_eq : u = MaterialVec.scaleNonneg m hm (MaterialVec.mapIsometry g (circleUnitVec 0)) :=
    MaterialVec.ext (by
      rw [MaterialVec.vec_scaleNonneg, circleUnitVec_def, MaterialVec.mapIsometry_ofMassPoint,
        hgp, MaterialVec.vec_ofMassPoint, one_smul, MaterialVec.val_toModelSpace]
      exact u.vec_eq_mass_smul_pointVec)
  have hv_eq : v = MaterialVec.scaleNonneg m hm (MaterialVec.mapIsometry g (circleUnitVec d)) :=
    MaterialVec.ext (by
      rw [MaterialVec.vec_scaleNonneg, circleUnitVec_def, MaterialVec.mapIsometry_ofMassPoint,
        hgq, MaterialVec.vec_ofMassPoint, one_smul, hmass, MaterialVec.val_toModelSpace]
      exact v.vec_eq_mass_smul_pointVec)
  conv_lhs => rw [hu_eq, hv_eq]
  rw [F.op_scaleNonneg, F.mapIsometry_op, h0d, MaterialVec.mapIsometry_scaleNonneg,
    MaterialVec.mapIsometry_add, MaterialVec.scaleNonneg_scaleNonneg]
  apply MaterialVec.ext
  rw [MaterialVec.vec_scaleNonneg, MaterialVec.vec_scaleNonneg, MaterialVec.vec_add,
    MaterialVec.vec_add, smul_add, smul_add]
  conv_rhs => rw [hu_eq, hv_eq]
  simp only [MaterialVec.vec_scaleNonneg, smul_smul, mul_comm m]

private lemma op_circleUnitVec_pair (F : MassCenterSystem .spherical 1) (α β : ℝ) :
    F.op (circleUnitVec α) (circleUnitVec β) =
      MaterialVec.scaleNonneg (circleScaleFn F (dist (circlePoint α) (circlePoint β)))
        (circleScaleFn_nonneg F _) (circleUnitVec α + circleUnitVec β) := by
  simpa using F.op_eq_circleScaleFn_scaleNonneg_add
    (circleUnitVec_ne_zero α) (circleUnitVec_ne_zero β) (by simp)

/-- Mass and midpoint position for the sum of two unit-mass circle vectors within distance `< π`. -/
theorem circleUnitVec_add_pair {α β : ℝ} (hle : α ≤ β) (hsub : β - α < Real.pi) :
    ∃ hne : circleUnitVec α + circleUnitVec β ≠ 0,
      (circleUnitVec α + circleUnitVec β).mass = 2 * Real.cos ((β - α) / 2) ∧
      (circleUnitVec α + circleUnitVec β).toModelSpace hne = circlePoint ((α + β) / 2) := by
  have hc : 0 < Real.cos ((β - α) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsum := circleUnitVec_add_eq_scaleNonneg hc.le
  have hne : circleUnitVec α + circleUnitVec β ≠ 0 := by
    rw [← MaterialVec.mass_pos_iff, hsum, MaterialVec.mass_scaleNonneg, mass_circleUnitVec]
    linarith
  refine ⟨hne, by rw [hsum, MaterialVec.mass_scaleNonneg, mass_circleUnitVec, mul_one],
    ModelSpace.ext ?_⟩
  rw [MaterialVec.val_toModelSpace, hsum, MaterialVec.pointVec_scaleNonneg_of_pos (by positivity),
    ← MaterialVec.val_toModelSpace (circleUnitVec_ne_zero _), toModelSpace_circleUnitVec]

/-- Functional equation $f(\pi - d) = f(d / 2) f(\pi - d / 2)$ for $d \in [0, \pi]$. -/
theorem circleScaleFn_pi_sub (F : MassCenterSystem .spherical 1) {d : ℝ}
    (hd : d ∈ Icc 0 Real.pi) :
    circleScaleFn F (Real.pi - d) =
      circleScaleFn F (d / 2) * circleScaleFn F (Real.pi - d / 2) := by
  have hIoo : ∀ t ∈ Ioo 0 Real.pi, circleScaleFn F (Real.pi - t) =
      circleScaleFn F (t / 2) * circleScaleFn F (Real.pi - t / 2) := by
    rintro t ⟨ht0, htpi⟩
    let u₁ := circleUnitVec 0; let u₂ := circleUnitVec Real.pi
    let v₁ := circleUnitVec (t / 2); let v₂ := circleUnitVec (Real.pi - t / 2)
    have hop1 : F.op u₁ v₁ = MaterialVec.scaleNonneg (circleScaleFn F (t / 2))
        (circleScaleFn_nonneg F _) (u₁ + v₁) := by
      dsimp [u₁, v₁]
      rw [op_circleUnitVec_pair, dist_circlePoint_of_le (by linarith) (by linarith), sub_zero]
    have hop2 : F.op u₂ v₂ = MaterialVec.scaleNonneg (circleScaleFn F (t / 2))
        (circleScaleFn_nonneg F _) (u₂ + v₂) := by
      dsimp [u₂, v₂]
      rw [op_circleUnitVec_pair, dist_comm, dist_circlePoint_of_le (by linarith) (by linarith)]
      congr 2; ring
    obtain ⟨hne1, hm1, hpt1⟩ :=
      circleUnitVec_add_pair (α := 0) (β := t / 2) (by linarith) (by linarith)
    obtain ⟨hne2', hm2', hpt2'⟩ :=
      circleUnitVec_add_pair (α := Real.pi - t / 2) (β := Real.pi) (by linarith) (by linarith)
    have hne2 : u₂ + v₂ ≠ 0 := by dsimp [u₂, v₂]; rwa [add_comm]
    have hmass12 : (u₁ + v₁).mass = (u₂ + v₂).mass := by
      dsimp [u₁, v₁, u₂, v₂]; rw [hm1, add_comm (circleUnitVec Real.pi), hm2']; congr 2; ring
    have hd12 :
        dist ((u₁ + v₁).toModelSpace hne1) ((u₂ + v₂).toModelSpace hne2) = Real.pi - t / 2 := by
      have hpt2 : (u₂ + v₂).toModelSpace hne2 =
          circlePoint ((Real.pi - t / 2 + Real.pi) / 2) :=
        ModelSpace.ext (by
          rw [MaterialVec.val_toModelSpace, show u₂ + v₂ = v₂ + u₂ from add_comm _ _,
            ← MaterialVec.val_toModelSpace hne2', hpt2'])
      rw [hpt1, hpt2, dist_circlePoint_of_le (by linarith) (by linarith)]; ring
    have hw1 : F.op (F.op u₁ v₁) (F.op u₂ v₂) = MaterialVec.scaleNonneg
        (circleScaleFn F (t / 2) * circleScaleFn F (Real.pi - t / 2))
        (mul_nonneg (circleScaleFn_nonneg F _) (circleScaleFn_nonneg F _)) (v₁ + v₂) := by
      rw [hop1, hop2, F.op_scaleNonneg, F.op_eq_circleScaleFn_scaleNonneg_add hne1 hne2 hmass12,
        hd12, MaterialVec.scaleNonneg_scaleNonneg]
      congr 1; rw [show u₁ + v₁ + (u₂ + v₂) = u₁ + u₂ + (v₁ + v₂) by abel,
        circleUnitVec_zero_add_pi, zero_add]
    have hw2 : F.op (F.op u₁ v₁) (F.op u₂ v₂) = MaterialVec.scaleNonneg
        (circleScaleFn F (Real.pi - t)) (circleScaleFn_nonneg F _) (v₁ + v₂) := by
      rw [F.op_assoc, ← F.op_assoc v₁ u₂ v₂, F.op_comm v₁ u₂, F.op_assoc u₂ v₁ v₂, ← F.op_assoc,
        (F.op_eq_zero_iff u₁ u₂).mpr circleUnitVec_zero_add_pi, F.op_zero_left]
      dsimp [v₁, v₂]; rw [op_circleUnitVec_pair, dist_circlePoint_of_le (by linarith) (by linarith)]
      congr 2; ring
    have heq := congrArg (fun x : MaterialVec .spherical 1 ↦ x.vec 1) (hw2.symm.trans hw1)
    simp only [MaterialVec.vec_scaleNonneg, MaterialVec.vec_add, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, v₁, v₂, vec_circleUnitVec, val_circlePoint_one, Real.sin_pi_sub] at heq
    nlinarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < t / 2) (by linarith)]
  have hpi2 : circleScaleFn F (Real.pi / 2) = 1 := by
    let δ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
    have hδ : ∀ n, 0 < δ n ∧ δ n < Real.pi := fun n ↦ ⟨by positivity,
      lt_of_le_of_lt (pow_le_one₀ (by norm_num) (by norm_num)) (by linarith [Real.two_le_pi])⟩
    have hδ0 : Tendsto δ atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have htw : ∀ {c : ℝ} {s : ℕ → ℝ}, c ∈ Ico 0 Real.pi → Tendsto s atTop (𝓝 c) →
        (∀ n, s n ∈ Ico 0 Real.pi) →
        Tendsto (fun n ↦ circleScaleFn F (s n)) atTop (𝓝 (circleScaleFn F c)) := fun hc hs hm ↦
      ((continuousOn_circleScaleFn_Ico F).continuousWithinAt hc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs
          (Filter.Eventually.of_forall hm))
    have hlhs := htw ⟨le_rfl, Real.pi_pos⟩ hδ0 fun n ↦ ⟨(hδ n).1.le, (hδ n).2⟩
    have hpi2_mem : Real.pi / 2 ∈ Ico 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hrhs1 := htw hpi2_mem
      (by simpa [sub_zero] using ((tendsto_const_nhds (x := Real.pi)).sub hδ0).div_const 2)
      fun n ↦ ⟨by linarith [(hδ n).2], by linarith [(hδ n).1, Real.pi_pos]⟩
    have hrhs2 := htw hpi2_mem
      (by simpa [add_zero] using ((tendsto_const_nhds (x := Real.pi)).add hδ0).div_const 2)
      fun n ↦ ⟨by linarith [(hδ n).1, Real.pi_pos], by linarith [(hδ n).2]⟩
    have hfun : (fun n ↦ circleScaleFn F (δ n)) = fun n ↦
        circleScaleFn F ((Real.pi - δ n) / 2) * circleScaleFn F ((Real.pi + δ n) / 2) := by
      ext n
      simpa [show Real.pi - (Real.pi - δ n) = δ n by ring,
        show Real.pi - (Real.pi - δ n) / 2 = (Real.pi + δ n) / 2 by ring] using
        hIoo (Real.pi - δ n) ⟨by linarith [(hδ n).2], by linarith [(hδ n).1]⟩
    rw [hfun] at hlhs
    have hsq := tendsto_nhds_unique hlhs (hrhs1.mul hrhs2)
    rw [circleScaleFn_zero] at hsq; nlinarith [circleScaleFn_nonneg F (Real.pi / 2)]
  rcases eq_or_lt_of_le hd.1 with rfl | hd0; · simp [circleScaleFn_zero, circleScaleFn_pi]
  rcases eq_or_lt_of_le hd.2 with rfl | hdpi
  · simp [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, hpi2,
      circleScaleFn_zero]
  exact hIoo d ⟨hd0, hdpi⟩

theorem circleScaleFn_pi_div_two (F : MassCenterSystem .spherical 1) :
    circleScaleFn F (Real.pi / 2) = 1 := by
  have h := circleScaleFn_pi_sub F ⟨Real.pi_pos.le, le_rfl⟩
  rw [sub_self, circleScaleFn_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
  nlinarith [circleScaleFn_nonneg F (Real.pi / 2)]

/-- Equivalence $f(d / 2) = 1 \iff f(d) = 1$ for $d \in [0, \pi]$. -/
theorem circleScaleFn_half_eq_one_iff (F : MassCenterSystem .spherical 1) {d : ℝ}
    (hd : d ∈ Icc 0 Real.pi) : circleScaleFn F (d / 2) = 1 ↔ circleScaleFn F d = 1 := by
  rcases eq_or_lt_of_le hd.1 with rfl | hd0; · simp [circleScaleFn_zero]
  rcases eq_or_lt_of_le hd.2 with rfl | hdpi; · simp [circleScaleFn_pi_div_two, circleScaleFn_pi]
  set t : ℝ := Real.pi - d
  let v₁ := circleUnitVec (t / 2); let v₂ := circleUnitVec (Real.pi - t / 2)
  let w := circleUnitVec (Real.pi / 2)
  have hop1 : F.op v₁ w = MaterialVec.scaleNonneg (circleScaleFn F (d / 2))
      (circleScaleFn_nonneg F _) (v₁ + w) := by
    dsimp [v₁, w]
    rw [op_circleUnitVec_pair, dist_circlePoint_of_le (by dsimp [t]; linarith)
      (by dsimp [t]; linarith)]
    congr 2; dsimp [t]; ring
  have hop2 : F.op w v₂ = MaterialVec.scaleNonneg (circleScaleFn F (d / 2))
      (circleScaleFn_nonneg F _) (w + v₂) := by
    dsimp [w, v₂]
    rw [op_circleUnitVec_pair, dist_circlePoint_of_le (by dsimp [t]; linarith)
      (by dsimp [t]; linarith)]
    congr 2; dsimp [t]; ring
  obtain ⟨hne1, hm1, hpt1⟩ := circleUnitVec_add_pair (α := t / 2) (β := Real.pi / 2)
    (by dsimp [t]; linarith) (by dsimp [t]; linarith)
  obtain ⟨hne2, hm2, hpt2⟩ := circleUnitVec_add_pair (α := Real.pi / 2) (β := Real.pi - t / 2)
    (by dsimp [t]; linarith) (by dsimp [t]; linarith)
  have hmass_vw : (v₁ + w).mass = (w + v₂).mass := by
    dsimp [v₁, w, v₂]; rw [hm1, hm2]; congr 2; ring
  have hd_vw : dist ((v₁ + w).toModelSpace hne1) ((w + v₂).toModelSpace hne2) = d / 2 := by
    rw [hpt1, hpt2, dist_circlePoint_of_le (by dsimp [t]; linarith) (by dsimp [t]; linarith)]
    dsimp [t]; ring
  have hw1 : F.op (F.op v₁ w) (F.op w v₂) = MaterialVec.scaleNonneg (circleScaleFn F (d / 2) ^ 2)
      (sq_nonneg _) (v₁ + w + (w + v₂)) := by
    rw [hop1, hop2, F.op_scaleNonneg, F.op_eq_circleScaleFn_scaleNonneg_add hne1 hne2 hmass_vw,
      hd_vw, MaterialVec.scaleNonneg_scaleNonneg]
    exact scaleNonneg_congr (by ring) _ _ _
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [t]; linarith) (by dsimp [t]; linarith)
  have hv12_eq : v₁ + v₂ = MaterialVec.scaleNonneg (2 * Real.sin (t / 2)) (by positivity) w := by
    refine MaterialVec.ext (ambient_one_ext (by simp [v₁, v₂, w, Real.cos_pi_sub]) ?_)
    simp only [MaterialVec.vec_add, MaterialVec.vec_scaleNonneg, v₁, v₂, w, vec_circleUnitVec,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, val_circlePoint_one, Real.sin_pi_sub,
      Real.sin_pi_div_two]; ring
  have hop_v1_v2 : F.op v₁ v₂ = MaterialVec.scaleNonneg (2 * circleScaleFn F d * Real.sin (t / 2))
      (mul_nonneg (mul_nonneg zero_le_two (circleScaleFn_nonneg F d)) hsin_pos.le) w := by
    have h1 : F.op v₁ v₂ =
        MaterialVec.scaleNonneg (circleScaleFn F d) (circleScaleFn_nonneg F d) (v₁ + v₂) := by
      dsimp [v₁, v₂]
      rw [op_circleUnitVec_pair, dist_circlePoint_of_le (by dsimp [t]; linarith)
        (by dsimp [t]; linarith)]
      congr 2; dsimp [t]; ring
    rw [h1, hv12_eq, MaterialVec.scaleNonneg_scaleNonneg]
    exact scaleNonneg_congr (by ring) _ _ _
  have hop_ww : F.op w w = MaterialVec.scaleNonneg 2 zero_le_two w := by
    conv_lhs => rw [(MaterialVec.scaleNonneg_one_left w).symm]
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      F.op_overlapping 1 1 zero_le_one zero_le_one w
  have hw2 : F.op (F.op v₁ w) (F.op w v₂) =
      MaterialVec.scaleNonneg (2 * circleScaleFn F d * Real.sin (t / 2) + 2)
        (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (circleScaleFn_nonneg F d)) hsin_pos.le)
          zero_le_two) w := by
    rw [F.op_assoc, ← F.op_assoc w w v₂, F.op_comm (F.op w w) v₂, ← F.op_assoc,
      hop_v1_v2, hop_ww, F.op_overlapping]
  have heq_y := congrArg (fun x : MaterialVec .spherical 1 ↦ x.vec 1) (hw1.symm.trans hw2)
  have hvw_sum : (v₁ + w + (w + v₂)).vec 1 = 2 * Real.sin (t / 2) + 2 := by
    rw [show v₁ + w + (w + v₂) = (v₁ + v₂) + (w + w) by abel, hv12_eq]
    simp only [MaterialVec.vec_add, MaterialVec.vec_scaleNonneg, w, vec_circleUnitVec,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, val_circlePoint_one, Real.sin_pi_div_two]
    ring
  simp only [MaterialVec.vec_scaleNonneg, PiLp.smul_apply, smul_eq_mul, hvw_sum, w,
    vec_circleUnitVec, val_circlePoint_one, Real.sin_pi_div_two, mul_one] at heq_y
  have hnonneg_half := circleScaleFn_nonneg F (d / 2)
  exact ⟨fun h1 ↦ by rw [h1] at heq_y; nlinarith, fun h1 ↦ by
    rw [h1] at heq_y; nlinarith [show circleScaleFn F (d / 2) ^ 2 = 1 by nlinarith]⟩

end Papers.arxiv_2412_03080
